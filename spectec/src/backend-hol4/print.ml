open Il.Ast
open Util.Source

module Names = Map.Make (String)
module NameSet = Set.Make (String)

let error at = Util.Error.error at "HOL4 translation"

let parens s = "(" ^ s ^ ")"
let ascription term ty = term ^ " : " ^ ty
let typed term ty = parens (ascription term ty)

type term = {text : string; precedence : int}

let term precedence text = {text; precedence}
let atom_term = term max_int
let at_prec precedence t = if t.precedence < precedence then parens t.text else t.text

let app head = function
  | [] -> atom_term head
  | args -> term 2000 (String.concat " " (head :: List.map (at_prec 2001) args))

let infix op a b =
  let p, lhs, rhs = match op with
    | "<=>" -> 100, 101, 101
    | "==>" -> 200, 201, 200
    | "\\/" -> 300, 301, 300
    | "/\\" -> 400, 401, 400
    | "=" | "<>" | "<" | ">" | "<=" | ">=" -> 450, 451, 451
    | "++" -> 480, 480, 481
    | "::" -> 490, 491, 490
    | "+" | "-" -> 500, 500, 501
    | "*" | "/" | "DIV" | "MOD" -> 600, 600, 601
    | "**" -> 700, 701, 700
    | _ -> invalid_arg ("HOL4 infix: " ^ op)
  in
  term p (at_prec lhs a ^ " " ^ op ^ " " ^ at_prec rhs b)

let annotate t ty = atom_term (typed (at_prec 900 t) ty)
let select value field = term 2500 (at_prec 2500 value ^ "." ^ field)
let lambda vars body = term 0 ("\\" ^ String.concat " " vars ^ ". " ^ body.text)
let forall vars body = term 0 ("!" ^ String.concat " " vars ^ ". " ^ body.text)

let tuple sep empty = function
  | [] -> empty
  | [x] -> x
  | xs -> parens (String.concat sep xs)

let tuple_exps e = match e.it with TupE xs -> xs | _ -> [e]
let tuple_types t = match t.it with TupT ts -> List.map snd ts | _ -> [t]

let num_type = function
  | `NatT -> "num"
  | `IntT -> "int"
  | `RatT -> "rat"
  | `RealT -> "real"

let number n = atom_term (Z.to_string n)
let numeral at = function
  | `Nat n -> number n
  | `Int n -> annotate (number n) "int"
  | `Rat q when Q.is_real q ->
    let n, d = Q.(num q, den q) in
    annotate (infix "/" (number n) (number d)) "rat"
  | `Rat _ -> error at "nonfinite rational literal"
  | `Real _ -> error at "real literal"

type binding = {body : string; at : region}
type bindings = {types : binding Names.t; functions : binding Names.t}
type env = {
  il : Il.Env.t;
  names : Hol_names.t;
  wf_lemmas : NameSet.t;
  type_parameters : (int * string) list Names.t;
  datatype_group : NameSet.t;
  records : (string * string option Names.t) list list;
}

let typ_name env = Hol_names.type_name env.names
let fun_name env = Hol_names.function_name env.names
let rel_name env = Hol_names.relation_name env.names
let append_name env = Hol_names.append_name env.names
let var_name env = Hol_names.variable env.names
let constructor env = Hol_names.constructor env.names
let field env = Hol_names.field env.names
let record_fields = function
  | [{it = InstD (_, _, {it = StructT fields; _}); _}] -> Some fields
  | _ -> None

let reduced il ty =
  let Ok t | Error t = Il.Eval.reduce_typ il ty in t

let owner env ty =
  match (reduced env.il ty).it with
  | VarT (id, _) -> id.it
  | _ -> error ty.at ("expected a named type, got " ^ Il.Print.string_of_typ ty)

let postfix_type name args =
  let operand = match args with
    | [ty] -> at_prec 2 ty
    | tys -> parens (String.concat ", " (List.map (fun ty -> ty.text) tys))
  in
  term 2 (operand ^ " " ^ name)

let type_arguments orders id args =
  match Names.find_opt id.it orders with
  | Some parameters -> List.map (fun (i, _) -> List.nth args i) parameters
  | None -> args

let type_parameters script =
  let rec declarations types d =
    match d.it with
    | TypD (id, _, [{it = InstD (_, args, t); _}]) ->
      let parameters = List.mapi (fun i a -> match a.it with
        | TypA {it = VarT (p, []); _} -> i, p.it
        | _ -> error a.at "remaining type family"
      ) args in
      let fields = match t.it with
        | AliasT ty -> [ty]
        | StructT fs -> List.map (fun (_, (ty, _, _), _) -> ty) fs
        | VariantT cs -> List.map (fun (_, (ty, _, _), _) -> ty) cs
      in
      let parameters = List.sort (fun (_, p) (_, q) ->
        String.compare (Hol_names.type_variable p) (Hol_names.type_variable q)
      ) parameters in
      Names.add id.it (parameters, fields) types
    | RecD ds -> List.fold_left declarations types ds
    | _ -> types
  in
  let types = List.fold_left declarations Names.empty script in
  let rec free_parameters orders used t =
    match t.it with
    | VarT (id, []) -> NameSet.add id.it used
    | VarT (id, args) ->
      List.fold_left (fun used a -> match a.it with
        | TypA t -> free_parameters orders used t
        | _ -> error a.at "dependent type argument"
      ) used (type_arguments orders id args)
    | IterT (t, _) -> free_parameters orders used t
    | TupT ts -> List.fold_left (fun used (_, t) -> free_parameters orders used t) used ts
    | BoolT | NumT _ | TextT -> used
  in
  (* A type argument contributes its variables only if the called type keeps that slot. *)
  let rec close orders =
    let next = Names.map (fun (parameters, fields) ->
      let used = List.fold_left (free_parameters orders) NameSet.empty fields in
      List.filter (fun (_, p) -> NameSet.mem p used) parameters
    ) types in
    if Names.equal (=) orders next then next else close next
  in
  close (Names.map (fun _ -> []) types)

let rec type_term ?(expand_aliases = false) env t =
  let render = type_term ~expand_aliases env in
  let t = if expand_aliases then reduced env.il t else t in
  match t.it with
  | VarT (id, []) when not (Il.Env.mem_typ env.il id) -> atom_term (Hol_names.type_variable id.it)
  | VarT (id, args) when NameSet.mem id.it env.datatype_group ->
    let parameters = Names.find id.it env.type_parameters in
    List.iter (fun (i, p) -> match (List.nth args i).it with
      | TypA {it = VarT (actual, []); _} when actual.it = p -> ()
      | _ -> error t.at "non-uniform recursive datatype argument"
    ) parameters;
    atom_term (typ_name env id.it)
  | VarT (id, args) ->
    let args = List.map (fun a ->
      match a.it with TypA t -> render t | _ -> error a.at "dependent type argument"
    ) (type_arguments env.type_parameters id args) in
    let name = typ_name env id.it in
    if args = [] then atom_term name else postfix_type name args
  | BoolT -> atom_term "bool"
  | NumT n -> atom_term (num_type n)
  | TextT -> atom_term "string"
  | TupT [] -> atom_term "unit"
  | TupT [(_, t)] -> render t
  | TupT ts -> term 1 (String.concat " # " (List.map (fun (_, t) -> at_prec 2 (render t)) ts))
  | IterT (ty, iter) -> postfix_type (if iter = Opt then "option" else "list") [render ty]

let render_type env t = (type_term env t).text

let rec signature env params result =
  let args = List.filter_map (fun p ->
    match p.it with
    | ExpP (_, t) -> Some (render_type env t)
    | TypP _ -> None
    | DefP (_, params, t) -> Some (parens (signature env params (render_type env t)))
    | GramP _ -> error p.at "grammar parameter"
  ) params in
  String.concat " -> " (args @ [result])

let iter_element t =
  match t.it with
  | IterT (ty, _) -> ty
  | _ -> error t.at "expected an iteration type"

let binop at op ty a b =
  match op with
  | `AndOp -> infix "/\\" a b
  | `OrOp -> infix "\\/" a b
  | `ImplOp -> infix "==>" a b
  | `EquivOp -> infix "<=>" a b
  | `AddOp -> infix "+" a b
  | `SubOp -> infix "-" a b
  | `MulOp -> infix "*" a b
  | `DivOp when ty = `NatT -> infix "DIV" a b
  | `DivOp when ty = `IntT -> app "int_quot" [a; b]
  | `DivOp -> infix "/" a b
  | `ModOp when ty = `NatT -> infix "MOD" a b
  | `ModOp when ty = `IntT -> app "int_rem" [a; b]
  | `ModOp -> error at "nonintegral remainder"
  | `PowOp when ty = `IntT -> infix "**" a (app "Num" [b])
  | `PowOp when ty = `RatT -> app "rat$rat_exp" [a; app "st_trunc_rat" [b]]
  | `PowOp when ty = `NatT -> infix "**" a b
  | `PowOp -> error at "real exponent"

let comparison = function
  | `EqOp -> "=" | `NeOp -> "<>"
  | `LtOp -> "<" | `GtOp -> ">" | `LeOp -> "<=" | `GeOp -> ">="

let convert at src dst value =
  match src, dst with
  | x, y when x = y -> value
  | `NatT, `IntT -> app "integer$int_of_num" [value]
  | `NatT, `RatT -> app "rat$rat_of_num" [value]
  | `IntT, `NatT -> app "integer$Num" [value]
  | `IntT, `RatT -> app "rat$rat_of_int" [value]
  | `RatT, `IntT -> app "st_trunc_rat" [value]
  | `RatT, `NatT -> app "integer$Num" [app "st_trunc_rat" [value]]
  | `NatT, `RealT -> app "realax$real_of_num" [value]
  | _ -> error at "unsupported numeric conversion"

let record ?(separator = "; ") fields =
  atom_term ("<| " ^ String.concat separator (List.map (fun (f, v) -> f ^ " := " ^ v.text) fields) ^ " |>")

let render_iter_var env (id, values) =
  typed (var_name env id.it) (render_type env (iter_element values.note))

let substitute_indexed substitute index vars body =
  let i = VarE index $$ index.at % (NumT `NatT $ index.at) in
  let subst = List.fold_left (fun subst (id, values) ->
    let value = IdxE (values, i) $$ values.at % iter_element values.note in
    Il.Subst.add_varid subst id value
  ) Il.Subst.empty vars in
  if vars = [] then body else substitute subst body

let rec render_exp env e =
  let render = render_exp env in
  match e.it with
  | VarE id -> atom_term (var_name env id.it)
  | BoolE b -> atom_term (if b then "T" else "F")
  | NumE n -> numeral e.at n
  | TextE s -> atom_term ("\"" ^ String.escaped s ^ "\"")
  | UnE (`NotOp, _, x) -> term 900 ("~" ^ at_prec 901 (render x))
  | UnE (`PlusOp, _, x) -> render x
  | UnE (`MinusOp, _, x) -> term 900 ("-" ^ at_prec 901 (render x))
  | BinE (op, ty, x, y) -> binop e.at op ty (render x) (render y)
  | CmpE (op, _, x, y) -> infix (comparison op) (render x) (render y)
  | TupE es -> (match es with
    | [x] -> render x
    | _ -> atom_term (tuple ", " "()" (List.map (fun x -> (render x).text) es)))
  | ProjE (x, i) ->
    let rec project i n value =
      if n = 1 then value
      else if i = 0 then app "FST" [value]
      else project (i - 1) (n - 1) (app "SND" [value])
    in
    project i (List.length (tuple_types x.note)) (render x)
  | CaseE (m, x, _) ->
    app (constructor env (owner env e.note) m) (List.map render (tuple_exps x))
  | UncaseE _ -> error e.at "uncase must be removed before emission"
  | OptE None -> atom_term "NONE"
  | OptE (Some x) -> app "SOME" [render x]
  | TheE x -> app "THE" [render x]
  | StrE (fields, _) ->
    let id = owner env e.note in
    record (List.map (fun (a, x) -> field env id a, render x) fields)
  | DotE (x, a) -> select (render x) (field env (owner env x.note) a)
  | CompE (x, y) ->
    app (append_name env (owner env e.note)) [render x; render y]
  | ListE es -> atom_term ("[" ^ String.concat "; " (List.map (fun x -> (render x).text) es) ^ "]")
  | LiftE x -> app "st_option_list" [render x]
  | MemE (x, xs) -> app "MEM" [render x; render xs]
  | LenE x -> app "LENGTH" [render x]
  | CatE ({it = ListE [x]; _}, y) -> infix "::" (render x) (render y)
  | CatE (x, y) -> infix "++" (render x) (render y)
  | IdxE (xs, i) -> app "EL" [render i; render xs]
  | SliceE (xs, i, n) -> app "st_slice" [render xs; render i; render n]
  | UpdE (x, p, y) -> render_update env (render x) p (fun _ -> render y)
  | ExtE (x, p, y) -> render_update env (render x) p (fun old -> infix "++" old (render y))
  | IfE (c, x, y) -> term 0 ("if " ^ (render c).text ^ " then " ^ (render x).text ^ " else " ^ (render y).text)
  | CallE (id, args) ->
    let name = if Il.Env.mem_def env.il id then fun_name env id.it else var_name env id.it in
    app name (List.filter_map (render_arg env) args)
  | IterE (x, (ListN (n, Some i), vars)) ->
    let index = var_name env i.it in
    let body = render (substitute_indexed Il.Subst.subst_exp i vars x) in
    app "GENLIST" [lambda [index] body; render n]
  | IterE (x, (ListN (n, None), [])) -> app "REPLICATE" [render n; render x]
  | IterE (x, (_, [])) -> render x
  | IterE (x, (iter, vars)) ->
    let fn = lambda (List.map (render_iter_var env) vars) (render x) in
    let args = List.map (fun (_, xs) -> render xs) vars in
    let op = match iter, List.length vars with
      | Opt, 1 -> "OPTION_MAP"
      | Opt, 2 -> "OPTION_MAP2"
      | Opt, 3 -> "st_option_map3"
      | _, 1 -> "MAP"
      | _, 2 -> "MAP2"
      | _, 3 -> "st_map3"
      | _ -> error e.at "iteration with more than three operands"
    in
    app op (fn :: args)
  | CvtE (x, a, b) -> convert e.at a b (render x)
  | SubE _ -> error e.at "subtyping must be removed before emission"

and render_arg env a =
  match a.it with
  | ExpA e -> Some (render_exp env e)
  | TypA _ -> None
  | DefA id -> Some (atom_term (if Il.Env.mem_def env.il id then fun_name env id.it else var_name env id.it))
  | GramA _ -> error a.at "grammar argument"

and render_update env value path change =
  let rec steps p tail =
    match p.it with
    | RootP -> tail
    | DotP (base, _) | IdxP (base, _) | SliceP (base, _, _) ->
      steps base (p :: tail)
  in
  let rec update depth value = function
    | [] -> change value
    | p :: rest ->
      let render = render_exp env in
      let next = Hol_names.temporary env.names "old" depth in
      let body = update (depth + 1) (atom_term next) rest in
      match p.it with
      | DotP (base, a) ->
        term 460 (at_prec 461 value ^ " with " ^ field env (owner env base.note) a ^
          " updated_by " ^ at_prec 461 (lambda [next] body))
      | IdxP (_, i) -> app "st_update" [lambda [next] body; render i; value]
      | SliceP (_, i, n) -> app "st_update_slice" [lambda [next] body; render i; render n; value]
      | RootP -> assert false
  in
  update 0 value (steps path [])

let record_field_type env t =
  if Il.Free.Set.for_all (fun id -> Il.Env.Map.mem id env.il.typs) (Il.Free.free_typ t).typid
  then Some (type_term ~expand_aliases:true env t).text
  else None

let inferred_record env id fields =
  let matches (_, record) = List.for_all (fun (label, ty) ->
    match Names.find_opt label record with
    | None -> false
    | Some field_ty when Option.is_some field_ty && Option.is_some ty -> ty = field_ty
    | Some _ -> true
  ) fields in
  let candidates = List.filter_map (fun group ->
    match List.filter matches group with [] -> None | records -> Some records
  ) env.records in
  match candidates with
  | [[(name, _)]] -> name = id.it
  | [(name, record)] :: _ ->
    (* HOL4 tries record field overloads in reverse declaration order.
       Use that priority when the fields all have fixed types. *)
    name = id.it && List.for_all (fun (label, ty) ->
      Option.is_some ty && Names.find label record = ty
    ) fields
  | _ -> false

let rec fixes_type env e =
  let fixes = fixes_type env in
  match e.it with
  | VarE _ | BoolE _ | TextE _ | NumE (`Int _ | `Rat _) | CmpE _
  | LenE _ | MemE _ | UnE (`NotOp, _, _)
  | BinE ((`AndOp | `OrOp | `ImplOp | `EquivOp), _, _, _)
  | BinE ((`DivOp | `ModOp), (`NatT | `IntT), _, _)
  | BinE (`PowOp, `RatT, _, _) -> true
  | BinE (`PowOp, _, x, _) -> fixes x
  | BinE (_, _, x, y) -> fixes x || fixes y
  | CallE (_, args) ->
    List.for_all (fun a -> match a.it with TypA _ -> false | _ -> true) args
  | CaseE (mixop, args, _) ->
    (match (reduced env.il e.note).it with
    | VarT (_, []) -> true
    | VarT (id, _) ->
      (match Il.Env.find_opt_typ env.il id with
      | Some (_, [{it = InstD (params, _, {it = VariantT cases; _}); _}]) ->
        let _, (ty, _, _), _ = List.find (fun (m, _, _) -> Il.Eq.eq_mixop mixop m) cases in
        let fixed = List.fold_left2 (fun known arg t ->
          if fixes arg then Il.Free.Set.union known (Il.Free.free_typ t).typid else known
        ) Il.Free.Set.empty (tuple_exps args) (tuple_types ty) in
        List.for_all (fun p -> match p.it with
          | TypP id -> Il.Free.Set.mem id.it fixed
          | _ -> false
        ) params
      | _ -> false)
    | _ -> false)
  | StrE (fields, _) ->
    (match (reduced env.il e.note).it with
    | VarT (id, []) ->
      inferred_record env id (List.map (fun (label, x) ->
        field env id.it label, if fixes x then record_field_type env x.note else None
      ) fields)
    | _ -> false)
  | CompE (x, y) ->
    (match (reduced env.il e.note).it with
    | VarT (_, []) -> true
    | _ -> fixes x || fixes y)
  | OptE (Some x) | TheE x | LiftE x | ProjE (x, _) | DotE (x, _)
  | IdxE (x, _) | SliceE (x, _, _) | UpdE (x, _, _) | ExtE (x, _, _)
  | UnE ((`PlusOp | `MinusOp), _, x) -> fixes x
  | CatE (x, y) | IfE (_, x, y) -> fixes x || fixes y
  | CvtE (x, a, b) -> a <> b || fixes x
  | TupE xs -> List.for_all fixes xs
  | ListE xs -> List.exists fixes xs
  | _ -> false

let relation_call ?types env id args e =
  let values = tuple_exps e in
  let render = render_exp env in
  let values = match types with
    | None -> List.map render values
    | Some ts ->
      List.map2 (fun ty x ->
        let value = render x in
        match ty with None -> value | Some t -> annotate value (render_type env t)
      ) ts values
  in
  app (rel_name env id.it) (List.filter_map (render_arg env) args @ values)

let rec render_prem env p =
  let guards, body = premise_terms env p in
  List.fold_right (infix "/\\") guards body

and premise_terms env p =
  let render = render_exp env in
  match p.it with
  | IfPr e -> [], render e
  | RulePr (id, args, _, e) -> [], relation_call env id args e
  | NegPr p -> [], term 900 ("~" ^ at_prec 901 (render_prem env p))
  | IterPr (p, (ListN (n, None), [])) ->
    [], infix "\\/" (infix "=" (render n) (number Z.zero)) (render_prem env p)
  | IterPr (p, ((Opt | List | List1), [])) -> premise_terms env p
  | IterPr (p, (iter, vars)) ->
    let guards = match iter with
      | ListN (n, _) ->
        let bound = render n in
        List.map (fun (_, values) -> infix "=" bound (app "LENGTH" [render values])) vars
      | _ -> []
    in
    let body = match iter with
      | ListN (n, Some i) ->
        let index = var_name env i.it in
        let body = render_prem env (substitute_indexed Il.Subst.subst_prem i vars p) in
        forall [index] (infix "==>" (infix "<" (atom_term index) (render n)) body)
      | _ ->
        let fn = lambda (List.map (render_iter_var env) vars) (render_prem env p) in
        let args = List.map (fun (_, values) ->
          let xs = render values in
          if iter = Opt then app "st_option_list" [xs] else xs
        ) vars in
        let op = match List.length vars with
          | 1 -> "EVERY" | 2 -> "LIST_REL" | 3 -> "st_all3"
          | _ -> error p.at "iteration with more than three premises"
        in
        app op (fn :: args)
    in
    guards, body
  | LetPr _ -> error p.at "let premise"
  | ElsePr -> error p.at "otherwise must be expanded before relation emission"

let unique at what names =
  let _ = List.fold_left (fun seen name ->
    if NameSet.mem name seen then error at ("duplicate " ^ what ^ " " ^ name);
    NameSet.add name seen
  ) NameSet.empty names in ()

let datatype env id t =
  let render = render_type env in
  match t.it with
  | VariantT cases ->
    let cases = List.map (fun (m, (ty, _, _), _) ->
      constructor env id.it m, List.map (fun t -> at_prec 3 (type_term env t)) (tuple_types ty)
    ) cases in
    unique id.at "constructor" (List.map fst cases);
    typ_name env id.it ^ " =\n    " ^ String.concat "\n  | "
      (List.map (fun (name, args) -> String.concat " " (name :: args)) cases)
  | StructT fields ->
    let fields = List.map (fun (a, (ty, _, _), _) -> field env id.it a, render ty) fields in
    unique id.at "field" (List.map fst fields);
    typ_name env id.it ^ " = <|\n    " ^ String.concat ";\n    "
      (List.map (fun (name, ty) -> name ^ " : " ^ ty) fields) ^ "\n  |>"
  | AliasT _ -> error t.at "alias in a mutually recursive datatype group"

let inst at = function
  | [{it = InstD (params, _, t); _}] when
      List.for_all (fun p -> match p.it with TypP _ -> true | _ -> false) params -> t
  | _ -> error at "remaining type family"

type definition_clause = {
  patterns : term list;
  guards : term list;
  irrefutable : bool;
  result : term;
}

let definition_clause env c =
  let DefD (_, args, expr, premises) = c.it in
  let guards = ref [] in
  let seen = ref NameSet.empty in
  let replace (e : exp) =
    let id = Hol_names.temporary env.names "pat" (List.length !guards) $ e.at in
    guards := (id, e) :: !guards;
    {e with it = VarE id}
  in
  let transform_exp e = match e.it with
    | NumE (`Int _ | `Rat _ | `Real _) -> replace e
    | VarE id when NameSet.mem id.it !seen -> replace e
    | VarE id -> seen := NameSet.add id.it !seen; e
    | _ -> e
  in
  let transformer = {Il.Walk.base_transformer with transform_exp; transform_types_of_exp = false} in
  let args = List.map (Il.Walk.transform_arg transformer) args in
  let guards = List.map (fun (id, e) ->
    infix "=" (atom_term (var_name env id.it)) (render_exp env e)) (List.rev !guards)
  in
  let guards = guards @ List.filter_map (fun p -> match p.it with
    | IfPr e -> Some (render_exp env e)
    | ElsePr -> None
    | _ -> error p.at "non-boolean function premise"
  ) premises in
  let rec irrefutable e = match e.it with
    | VarE _ -> true
    | TupE es -> List.for_all irrefutable es
    | _ -> false
  in
  let irrefutable = List.for_all (fun a -> match a.it with
    | ExpA e -> irrefutable e
    | TypA _ | DefA _ -> true
    | GramA _ -> false
  ) args in
  {patterns = List.filter_map (render_arg env) args; guards; irrefutable;
   result = render_exp env expr}

let definition env id params ty clauses =
  let name = fun_name env id.it in
  let ty = signature env params (render_type env ty) in
  let clauses = List.map (definition_clause env) clauses in
  let equation head args rhs = (app head args).text ^ " =\n    " ^ rhs in
  let equations =
    if List.for_all (fun c -> c.guards = []) clauses then
      let last = List.length clauses - 1 in
      List.mapi (fun i {patterns = args; result = rhs; _} ->
        let head = match i, args with
          | 0, [] -> ascription name ty
          | 0, _ -> typed name ty
          | _ -> name
        in
        let rhs = if i = last && rhs.precedence = 0 then rhs.text else at_prec 451 rhs in
        equation head args rhs
      ) clauses
    else
      let count = List.length (List.hd clauses).patterns in
      let vars = List.init count (Hol_names.temporary env.names "arg") in
      let input = tuple ", " "()" vars in
      let rec dispatch i = function
        | [] -> atom_term "ARB"
        | {patterns; guards; irrefutable; result} :: rest ->
          let pat = tuple ", " "()" (List.map (fun t -> t.text) patterns) in
          let matching rhs otherwise =
            term 0 ("case " ^ input ^ " of " ^ pat ^ " => " ^ at_prec 1 rhs ^ otherwise)
          in
          let guarded next =
            term 0 ("if " ^ String.concat " /\\ " (List.map (at_prec 401) guards) ^
              " then " ^ at_prec 1 result ^ " else " ^ next)
          in
          match guards, irrefutable with
          | [], true -> matching result ""
          | [], false -> matching result (" | _ => " ^ (dispatch (i + 1) rest).text)
          | _, true -> matching (guarded (dispatch (i + 1) rest).text) ""
          | _, false ->
            let next = dispatch (i + 1) rest in
            let fallback = Hol_names.temporary env.names "fallback" i in
            let body = matching (guarded fallback) (" | _ => " ^ fallback) in
            term 0 ("let " ^ fallback ^ " = " ^ next.text ^ " in " ^ body.text)
      in
      [equation (typed name ty) (List.map atom_term vars) (dispatch 0 clauses).text]
  in
  name ^ "_def", equations

let direct ~guarded clauses =
  let guards c =
    let DefD (_, args, _, prems) = c.it in
    List.for_all (fun p -> match p.it with IfPr _ -> guarded | _ -> false) prems &&
    let bound = (Il.Free.free_args args).varid in
    Il.Free.Set.subset (Il.Free.free_prems prems).varid bound
  in
  match List.rev clauses with
  | [] -> false
  | last :: rest ->
    let DefD (_, _, _, prems) = last.it in
    (guards last || match prems with [{it = ElsePr; _}] -> true | _ -> false) &&
    List.for_all guards rest

let composed_records il ~omitted ~direct_definition script =
  let records = ref Names.empty in
  let collect_exp e =
    (match e.it with
    | CompE _ ->
      let id = match (reduced il e.note).it with
        | VarT (id, _) -> id
        | _ -> error e.at "composition requires a record"
      in
      if not (Names.mem id.it !records) then (
        let fields = match Option.bind (Il.Env.find_opt_typ il id) (fun (_, insts) -> record_fields insts) with
          | Some fields -> fields
          | None -> error e.at "composition requires a record"
        in
        let fields = List.map (fun (label, (ty, _, _), _) ->
          match (reduced il ty).it with
          | IterT (_, iter) -> label, iter
          | _ -> error e.at ("field " ^ Hol_names.atom label ^ " is not appendable")
        ) fields in
        records := Names.add id.it fields !records
      )
    | _ -> ());
    (), true
  in
  let collector = {Il.Walk.(base_collector () (fun () () -> ())) with collect_exp} in
  let rec collect_def d =
    match d.it with
    | DecD (id, _, _, clauses) when direct_definition id clauses ->
      List.iter (fun c ->
        let DefD (_, args, e, ps) = c.it in
        List.iter (Il.Walk.collect_arg collector) args;
        Il.Walk.collect_exp collector e;
        List.iter (Il.Walk.collect_prem collector) ps
      ) clauses
    | RelD (id, _, _, _, rules) when not (omitted id.it) ->
      List.iter (fun r ->
        let RuleD (_, _, _, e, ps) = r.it in
        Il.Walk.collect_exp collector e;
        List.iter (Il.Walk.collect_prem collector) ps
      ) rules
    | RecD ds -> List.iter collect_def ds
    | _ -> ()
  in
  List.iter collect_def script;
  !records

let append_definition env id args fields =
  let name = append_name env id.it in
  let ty = render_type env (VarT (id, args) $ id.at) in
  let left = atom_term (Hol_names.fresh_variable env.names "left") in
  let right = atom_term (Hol_names.fresh_variable env.names "right") in
  let fields = List.map (fun (label, iter) ->
    let f = field env id.it label in
    let lhs, rhs = select left f, select right f in
    f, if iter = Opt then app "st_option_append" [lhs; rhs] else infix "++" lhs rhs
  ) fields in
  let lhs = app (typed name (String.concat " -> " [ty; ty; ty])) [left; right] in
  "Definition " ^ name ^ "_def:\n  " ^ lhs.text ^ " =\n    " ^
  (record ~separator:";\n       " fields).text ^ "\nEnd\n\n"

let render_rule ?types env rel rule =
  let RuleD (id, quants, _, e, ps) = rule.it in
  let guards, premises = List.split (List.map (premise_terms env) ps) in
  let new_guards = List.concat guards |> Util.Lib.List.nub (=)
    |> List.filter (fun guard -> not (List.mem guard premises)) in
  let premise = String.concat " /\\\n      " (List.map (at_prec 401) (new_guards @ premises)) in
  let concl = (relation_call ?types env rel [] e).text in
  let body = if ps = [] then concl else premise ^ " ==>\n    " ^ concl in
  let vars = List.filter_map (fun q -> match q.it with
    | ExpP (id, t) -> Some (typed (var_name env id.it) (render_type env t))
    | TypP _ -> None
    | _ -> error q.at "non-value relation quantifier"
  ) quants in
  let body = if vars = [] then body else "!" ^ String.concat " " vars ^ ". " ^ body in
  Hol_names.rule env.names rel.it id.it, body

let read_bindings = function
  | None -> {types = Names.empty; functions = Names.empty}
  | Some file ->
    let add state = function
      | None -> state
      | Some (is_type, name, at, body) ->
        let map = if is_type then state.types else state.functions in
        if Names.mem name map then error at ("duplicate binding anchor " ^ name);
        let body = Buffer.contents body in
        if String.trim body = "" then error at ("empty binding at " ^ name);
        let map = Names.add name {body; at} map in
        if is_type then {state with types = map} else {state with functions = map}
    in
    let marker at line =
      match String.split_on_char ' ' (String.trim line) with
      | ["(*"; "after"; "type"; name; "*)"] -> Some (true, name, at, Buffer.create 256)
      | ["(*"; "bind"; "def"; name; "*)"] -> Some (false, name, at, Buffer.create 256)
      | _ -> None
    in
    let source = In_channel.with_open_text file In_channel.input_all in
    let initial = {types = Names.empty; functions = Names.empty}, None in
    let state, current = List.fold_left (fun (state, current) (n, line) ->
      let pos = {file; line = n + 1; column = 0} in
      let at = {left = pos; right = {pos with column = String.length line}} in
      match marker at line, current with
      | Some m, _ -> add state current, Some m
      | None, Some (_, _, _, body) -> Buffer.add_string body (line ^ "\n"); state, current
      | None, None when String.trim line = "" -> state, current
      | None, None -> error at "expected a HOL4 binding marker"
    ) initial (List.mapi (fun n line -> n, line) (String.split_on_char '\n' source)) in
    add state current

let string_of_script ~theory ~bindings il =
  if theory = "" || not (String.for_all (function
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) theory)
  then error no_region "invalid HOL4 theory name";
  let rec collect seen d =
    match d.it with
    | HintD {it = RelH (id, hints); _} when List.exists (fun h ->
        h.hintid.it = Middlend.Undep.wf_func_id || h.hintid.it = Middlend.Undep.wf_rel_id
      ) hints -> NameSet.add id.it seen
    | RecD ds -> List.fold_left collect seen ds
    | _ -> seen
  in
  let wf_lemmas = List.fold_left collect NameSet.empty il in
  let omitted id = NameSet.mem id wf_lemmas in
  let il_env = Il.Env.env_of_script il in
  let bindings = read_bindings bindings in
  let direct_definition id = direct ~guarded:(not (Names.mem id.it bindings.functions)) in
  let composed = composed_records il_env ~omitted ~direct_definition il in
  let fragments bindings = List.map (fun (id, binding) -> id, binding.body) (Names.bindings bindings) in
  let names = Hol_names.create ~omitted ~composed:(List.map fst (Names.bindings composed))
    ~type_fragments:(fragments bindings.types) ~function_fragments:(fragments bindings.functions) il in
  let env = {il = il_env; names; wf_lemmas; type_parameters = type_parameters il;
             datatype_group = NameSet.empty; records = []} in
  let rec records_of_def d =
    match d.it with
    | TypD (id, _, insts) ->
      (match record_fields insts with
      | Some fields ->
        [id.it, Names.of_list (List.concat_map (fun (label, (t, _, _), _) ->
          let ty = record_field_type env t in
          let spellings = field env id.it label :: Option.to_list (Hol_names.field_alias names id.it label) in
          List.map (fun name -> name, ty) spellings
        ) fields)]
      | None -> [])
    | RecD ds -> List.concat_map records_of_def ds
    | _ -> []
  in
  let records = List.rev_map records_of_def il in
  let env = {env with records} in
  let seen_types = ref NameSet.empty and seen_functions = ref NameSet.empty in
  let type_fragment id =
    seen_types := NameSet.add id.it !seen_types;
    match Names.find_opt id.it bindings.types with
    | None -> ""
    | Some b -> b.body ^ "\n"
  in
  let field_aliases id insts =
    match record_fields insts with
    | None -> ""
    | Some fields ->
      String.concat "" (List.filter_map (fun (label, _, _) ->
        Option.map (fun alias ->
          let member = typ_name env id.it ^ "_" ^ field env id.it label in
          "val _ = (Parse.add_record_field (\"" ^ alias ^ "\", “" ^ member ^ "”);\n" ^
          "         Parse.overload_on (\"" ^ alias ^ "_fupd\", “" ^ member ^ "_fupd”);\n" ^
          "         Parse.add_record_fupdate (\"" ^ alias ^ "\", “" ^ member ^ "_fupd”))\n\n"
        ) (Hol_names.field_alias env.names id.it label)
      ) fields)
  in
  let append_fragment id insts =
    match Names.find_opt id.it composed, insts with
    | Some fields, [{it = InstD (_, args, _); _}] -> append_definition env id args fields
    | _ -> ""
  in
  let emit_binding id params ty =
    match Names.find_opt id.it bindings.functions with
    | None -> error id.at ("no external definition for $" ^ id.it)
    | Some b ->
      seen_functions := NameSet.add id.it !seen_functions;
      let name = fun_name env id.it in
      let ty = signature env params (render_type env ty) in
      b.body ^ "\nval _ = if Term.is_const “" ^ ascription name ty ^
      "” then () else raise Fail \"Missing binding for " ^ name ^ "\"\n\n"
  in
  let rec emit d =
    match d.it with
    | HintD _ | GramD _ -> ""
    | RelD (id, _, _, _, _) when NameSet.mem id.it env.wf_lemmas -> ""
    | TypD (id, _, insts) ->
      (match inst d.at insts with
      | {it = AliasT t; _} -> "Type " ^ typ_name env id.it ^ " = “:" ^ render_type env t ^ "”\n\n"
      | t ->
        let datatype_env = {env with datatype_group = NameSet.singleton id.it} in
        "Datatype:\n  " ^ datatype datatype_env id t ^ "\nEnd\n\n" ^ field_aliases id insts ^ append_fragment id insts) ^
      type_fragment id
    | DecD (id, params, t, clauses) when direct_definition id clauses ->
      let name, equations = definition env id params t clauses in
      "Definition " ^ name ^ ":\n  " ^ String.concat " /\\\n  " equations ^ "\nEnd\n\n"
    | DecD (id, params, ty, _) -> emit_binding id params ty
    | RelD _ -> emit_relations [d]
    | RecD ds ->
      let ds = List.filter (fun d -> match d.it with
        | GramD _ | HintD _ -> false
        | RelD (id, _, _, _, _) -> not (NameSet.mem id.it env.wf_lemmas)
        | _ -> true
      ) ds in
      match ds with
      | [] -> ""
      | [x] -> emit x
      | {it = RelD _; _} :: _ -> emit_relations ds
      | {it = TypD _; _} :: _ ->
        let types = List.map (fun d -> match d.it with
          | TypD (id, _, insts) -> id, insts
          | _ -> error d.at "mixed recursive datatype group"
        ) ds in
        let parameters id = List.map snd (Names.find id.it env.type_parameters) in
        let expected = parameters (fst (List.hd types)) in
        let datatype_group = List.fold_left (fun group (id, _) ->
          if parameters id <> expected then
            error id.at "mutually recursive datatypes must share their represented type parameters";
          NameSet.add id.it group
        ) NameSet.empty types in
        let datatype_env = {env with datatype_group} in
        "Datatype:\n  " ^ String.concat ";\n  " (List.map (fun (id, insts) ->
          datatype datatype_env id (inst id.at insts)
        ) types) ^ "\nEnd\n\n" ^
        String.concat "" (List.map (fun (id, insts) -> field_aliases id insts) types) ^
        String.concat "" (List.map (fun (id, insts) -> append_fragment id insts) types) ^
        String.concat "" (List.map (fun (id, _) -> type_fragment id) types)
      | _ -> error d.at "unsupported mutual definition group"

  and emit_relations ds =
    let rules = List.concat_map (fun d ->
      match d.it with
      | RelD (id, [], _, t, first :: rest) ->
        (* HOL4 infers the signature from the whole inductive declaration.
           Annotate a position only if none of its conclusions fixes its type. *)
        let types = List.map Option.some (tuple_types t) in
        let types = List.fold_left (fun types rule ->
          let RuleD (_, _, _, conclusion, _) = rule.it in
          List.map2 (fun ty e -> if fixes_type env e then None else ty)
            types (tuple_exps conclusion)
        ) types (first :: rest) in
        render_rule ~types env id first :: List.map (render_rule env id) rest
      | _ -> error d.at "expected a relation with rules and no extra parameters"
    ) ds in
    unique (List.hd ds).at "rule" (List.map fst rules);
    let name = match (List.hd ds).it with RelD (id, _, _, _, _) -> rel_name env id.it | _ -> assert false in
    "Inductive " ^ name ^ ":\n" ^ String.concat "\n"
      (List.map (fun (label, body) -> "[" ^ label ^ ":]\n  " ^ body) rules) ^ "\nEnd\n\n"
  in
  let body = String.concat "" (List.map emit il) in
  Names.iter (fun name b -> if not (NameSet.mem name !seen_types) then
    error b.at ("unknown type anchor " ^ name)) bindings.types;
  Names.iter (fun name b -> if not (NameSet.mem name !seen_functions) then
    error b.at ("unknown or directly emittable definition " ^ name)) bindings.functions;
  "Theory " ^ theory ^ "\nAncestors\n  specTecPrelude\n\n" ^ body
