open Il.Ast
open Util.Source

module Names = Map.Make (String)
module NameSet = Set.Make (String)

let error at = Util.Error.error at "HOL4 translation"

let escape name =
  String.to_seq name |> Seq.map (function
    | ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9') as c -> String.make 1 c
    | '_' -> "_u"
    | c -> Printf.sprintf "_%02x" (Char.code c)
  ) |> List.of_seq |> String.concat ""

let typ_name id = "st_t_" ^ escape id
let fun_name id = "st_f_" ^ escape id
let rel_name id = "st_r_" ^ escape id
let var_name id = "v_" ^ escape id
let type_var id = "'a_" ^ escape id

let member_name kind owner name = "st_" ^ kind ^ "_" ^ escape owner ^ "__" ^ escape name

let parens s = "(" ^ s ^ ")"
let app head = function
  | [] -> head
  | args -> parens (String.concat " " (head :: args))

let typed term ty = parens (term ^ " : " ^ ty)
let infix op a b = parens (a ^ " " ^ op ^ " " ^ b)
let lambda vars body = parens ("\\" ^ String.concat " " vars ^ ". " ^ body)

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

let number n ty = typed (Z.to_string n) ty
let numeral at = function
  | `Nat n -> number n "num"
  | `Int n -> if Z.sign n < 0 then parens ("-" ^ number (Z.neg n) "int") else number n "int"
  | `Rat q when Q.is_real q ->
    let n, d = Q.(num q, den q) in
    let t = infix "/" (number (Z.abs n) "rat") (number d "rat") in
    if Z.sign n < 0 then parens ("-" ^ t) else t
  | `Rat _ -> error at "nonfinite rational literal"
  | `Real _ -> error at "real literal"

type binding = {body : string; at : region}
type bindings = {types : binding Names.t; functions : binding Names.t}
type env = {il : Il.Env.t; wf_lemmas : NameSet.t}

let reduced env ty =
  let Ok t | Error t = Il.Eval.reduce_typ env.il ty in t

let owner env ty =
  match (reduced env ty).it with
  | VarT (id, _) -> id.it
  | _ -> error ty.at ("expected a named type, got " ^ Il.Print.string_of_typ ty)

let atom a =
  match a.it with
  | Xl.Atom.Atom s -> s
  | _ -> Xl.Atom.to_string a

let constructor owner mixop =
  let name = Xl.Mixop.flatten mixop |> List.concat |> List.map atom |> String.concat "" in
  member_name "c" owner name

let field owner a = member_name "p" owner (atom a)
let accessor owner a = typ_name owner ^ "_" ^ field owner a

let rec render_type env t =
  let render = render_type env in
  match t.it with
  | VarT (id, []) when not (Il.Env.mem_typ env.il id) -> type_var id.it
  | VarT (id, []) -> typ_name id.it
  | VarT (id, args) ->
    let args = List.map (fun a ->
      match a.it with TypA t -> render t | _ -> error a.at "dependent type argument"
    ) args in
    parens (String.concat " " [tuple ", " "" args; typ_name id.it])
  | BoolT -> "bool"
  | NumT n -> num_type n
  | TextT -> "string"
  | TupT ts -> tuple " # " "unit" (List.map (fun (_, t) -> render t) ts)
  | IterT (ty, iter) -> parens (render ty ^ if iter = Opt then " option" else " list")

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

let record fields =
  "<| " ^ String.concat "; " (List.map (fun (f, v) -> f ^ " := " ^ v) fields) ^ " |>"

let render_iter_var env (id, values) =
  typed (var_name id.it) (render_type env (iter_element values.note))

let substitute_indexed substitute index vars body =
  let i = VarE index $$ index.at % (NumT `NatT $ index.at) in
  let subst = List.fold_left (fun subst (id, values) ->
    let value = IdxE (values, i) $$ values.at % iter_element values.note in
    Il.Subst.add_varid subst id value
  ) Il.Subst.empty vars in
  if vars = [] then body else substitute subst body

let rec render_exp env e =
  let render = render_exp env in
  let result_type = render_type env e.note in
  match e.it with
  | VarE id -> typed (var_name id.it) result_type
  | BoolE b -> if b then "T" else "F"
  | NumE n -> numeral e.at n
  | TextE s -> "\"" ^ String.escaped s ^ "\""
  | UnE (`NotOp, _, x) -> parens ("~" ^ render x)
  | UnE (`PlusOp, _, x) -> render x
  | UnE (`MinusOp, _, x) -> parens ("-" ^ render x)
  | BinE (op, ty, x, y) -> binop e.at op ty (render x) (render y)
  | CmpE (op, _, x, y) -> infix (comparison op) (render x) (render y)
  | TupE es -> tuple ", " "()" (List.map render es)
  | ProjE (x, i) ->
    let rec project i n value =
      if n = 1 then value
      else if i = 0 then app "FST" [value]
      else project (i - 1) (n - 1) (app "SND" [value])
    in
    project i (List.length (tuple_types x.note)) (render x)
  | CaseE (m, x, _) ->
    app (constructor (owner env e.note) m) (List.map render (tuple_exps x))
  | UncaseE _ -> error e.at "uncase must be removed before emission"
  | OptE None -> typed "NONE" result_type
  | OptE (Some x) -> app "SOME" [render x]
  | TheE x -> app "THE" [render x]
  | StrE (fields, _) ->
    let name = owner env e.note in
    parens (record (List.map (fun (a, x) -> field name a, render x) fields))
  | DotE (x, a) -> app (accessor (owner env x.note) a) [render x]
  | CompE (x, y) ->
    let name = owner env e.note in
    let fields = match Il.Env.find_opt_typ env.il (name $ e.at) with
      | Some (_, [{it = InstD (_, _, {it = StructT fields; _}); _}]) -> fields
      | _ -> error e.at "composition requires a record"
    in
    let left, right = render x, render y in
    let fields = List.map (fun (a, (ty, _, _), _) ->
      let f = field name a in
      let get = accessor name a in
      let lhs, rhs = app get [left], app get [right] in
      let value =
        match (reduced env ty).it with
        | IterT (_, Opt) -> app "st_option_append" [lhs; rhs]
        | IterT _ -> infix "++" lhs rhs
        | _ -> error e.at ("field " ^ atom a ^ " is not appendable")
      in f, value
    ) fields in
    parens (record fields)
  | ListE es -> "[" ^ String.concat "; " (List.map render es) ^ "]"
  | LiftE x -> app "st_option_list" [render x]
  | MemE (x, xs) -> app "MEM" [render x; render xs]
  | LenE x -> app "LENGTH" [render x]
  | CatE ({it = ListE [x]; _}, y) -> infix "::" (render x) (render y)
  | CatE (x, y) -> infix "++" (render x) (render y)
  | IdxE (xs, i) -> app "EL" [render i; render xs]
  | SliceE (xs, i, n) -> app "st_slice" [render xs; render i; render n]
  | UpdE (x, p, y) -> render_update env (render x) p (fun _ -> render y)
  | ExtE (x, p, y) -> render_update env (render x) p (fun old -> infix "++" old (render y))
  | IfE (c, x, y) -> parens ("if " ^ render c ^ " then " ^ render x ^ " else " ^ render y)
  | CallE (id, args) ->
    let name = if Il.Env.mem_def env.il id then fun_name id.it else var_name id.it in
    typed (app name (List.filter_map (render_arg env) args)) result_type
  | IterE (x, (ListN (n, Some i), vars)) ->
    let index = var_name i.it in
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
  | DefA id -> Some (if Il.Env.mem_def env.il id then fun_name id.it else var_name id.it)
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
      let next = "st_old_" ^ string_of_int depth in
      let body = update (depth + 1) next rest in
      match p.it with
      | DotP (base, a) ->
        let get = accessor (owner env base.note) a in
        app (get ^ "_fupd") [lambda [next] body; value]
      | IdxP (_, i) -> app "st_update" [lambda [next] body; render i; value]
      | SliceP (_, i, n) -> app "st_update_slice" [lambda [next] body; render i; render n; value]
      | RootP -> assert false
  in
  update 0 value (steps path [])

let relation_call env id args e =
  app (rel_name id.it) (List.filter_map (render_arg env) args @ List.map (render_exp env) (tuple_exps e))

let rec render_prem env p =
  let render = render_exp env in
  match p.it with
  | IfPr e -> render e
  | RulePr (id, args, _, e) -> relation_call env id args e
  | NegPr p -> parens ("~" ^ render_prem env p)
  | IterPr (p, (ListN (n, Some i), vars)) ->
    let index = var_name i.it in
    let body = render_prem env (substitute_indexed Il.Subst.subst_prem i vars p) in
    parens ("!" ^ index ^ ". " ^ infix "==>" (infix "<" index (render n)) body)
  | IterPr (p, (_, [])) -> render_prem env p
  | IterPr (p, (iter, vars)) ->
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
      constructor id.it m, List.map render (tuple_types ty)
    ) cases in
    unique id.at "constructor" (List.map fst cases);
    typ_name id.it ^ " =\n    " ^ String.concat "\n  | "
      (List.map (fun (name, args) -> String.concat " " (name :: List.map parens args)) cases)
  | StructT fields ->
    let fields = List.map (fun (a, (ty, _, _), _) -> field id.it a, render ty) fields in
    unique id.at "field" (List.map fst fields);
    typ_name id.it ^ " = <|\n    " ^ String.concat ";\n    "
      (List.map (fun (name, ty) -> name ^ " : " ^ ty) fields) ^ "\n  |>"
  | AliasT _ -> error t.at "alias in a mutually recursive datatype group"

let inst at = function
  | [{it = InstD (params, _, t); _}] when
      List.for_all (fun p -> match p.it with TypP _ -> true | _ -> false) params -> t
  | _ -> error at "remaining type family"

let pattern env args =
  let guards = ref [] in
  let seen = ref NameSet.empty in
  let replace (e : exp) =
    let id = ("%pattern:" ^ string_of_int (List.length !guards)) $ e.at in
    guards := (id, e) :: !guards;
    {e with it = VarE id}
  in
  let transform_exp e = match e.it with
    | NumE _ | TextE _ -> replace e
    | VarE id when NameSet.mem id.it !seen -> replace e
    | VarE id -> seen := NameSet.add id.it !seen; e
    | _ -> e
  in
  let transformer = {Il.Walk.base_transformer with transform_exp; transform_types_of_exp = false} in
  let args = List.map (Il.Walk.transform_arg transformer) args in
  let guards = List.map (fun (id, e) ->
    infix "=" (var_name id.it) (render_exp env e)) (List.rev !guards)
  in
  List.filter_map (render_arg env) args, guards

let definition env id params ty clauses =
  let name = fun_name id.it in
  let ty = signature env params (render_type env ty) in
  let clauses = List.map (fun c ->
    let DefD (_, args, expr, _) = c.it in
    let args, guards = pattern env args in
    args, guards, render_exp env expr
  ) clauses in
  let equations =
    if List.for_all (fun (_, guards, _) -> guards = []) clauses then
      List.map (fun (args, _, rhs) -> parens (app (typed name ty) args ^ " =\n    " ^ rhs)) clauses
    else
      let count = List.length (let args, _, _ = List.hd clauses in args) in
      let vars = List.init count (fun i -> "st_arg_" ^ string_of_int i) in
      let input = tuple ", " "()" vars in
      let rhs = List.fold_right (fun (args, guards, rhs) next ->
        let pat = tuple ", " "()" args in
        let rhs = app "SOME" [rhs] in
        let branch = if guards = [] then rhs else
          "if " ^ String.concat " /\\ " guards ^ " then " ^ rhs ^ " else NONE" in
        let matching = parens ("case " ^ input ^ " of " ^ pat ^ " => " ^ branch ^
          " | _ => NONE") in
        "case " ^ matching ^ " of SOME st_result => st_result | NONE => (" ^ next ^ ")"
      ) clauses "ARB" in
      [parens (app (typed name ty) vars ^ " =\n    " ^ rhs)]
  in
  name ^ "_def", equations

let direct clauses =
  match List.rev clauses with
  | {it = DefD (_, _, _, ([] | [{it = ElsePr; _}])); _} :: rest ->
    List.for_all (fun c -> let DefD (_, _, _, prems) = c.it in prems = []) rest
  | _ -> false

let render_rule env rel rule =
  let RuleD (id, quants, _, e, ps) = rule.it in
  let premise = String.concat " /\\\n    " (List.map (render_prem env) ps) in
  let concl = relation_call env rel [] e in
  let body = if ps = [] then concl else "(" ^ premise ^ ") ==>\n    " ^ concl in
  let vars = List.filter_map (fun q -> match q.it with
    | ExpP (id, t) -> Some (typed (var_name id.it) (render_type env t))
    | TypP _ -> None
    | _ -> error q.at "non-value relation quantifier"
  ) quants in
  let body = if vars = [] then body else parens ("!" ^ String.concat " " vars ^ ". " ^ body) in
  member_name "rule" rel.it id.it, body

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
  let env = {il = Il.Env.env_of_script il; wf_lemmas = List.fold_left collect NameSet.empty il} in
  let bindings = read_bindings bindings in
  let seen_types = ref NameSet.empty and seen_functions = ref NameSet.empty in
  let type_fragment id =
    seen_types := NameSet.add id.it !seen_types;
    match Names.find_opt id.it bindings.types with
    | None -> ""
    | Some b -> b.body ^ "\n"
  in
  let emit_binding id params ty =
    match Names.find_opt id.it bindings.functions with
    | None -> error id.at ("no external definition for $" ^ id.it)
    | Some b ->
      seen_functions := NameSet.add id.it !seen_functions;
      let name = fun_name id.it in
      let ty = signature env params (render_type env ty) in
      b.body ^ "\nval _ = if Term.is_const “" ^ typed name ty ^
      "” then () else raise Fail \"Missing binding for " ^ name ^ "\"\n\n"
  in
  let rec emit d =
    match d.it with
    | HintD _ | GramD _ -> ""
    | RelD (id, _, _, _, _) when NameSet.mem id.it env.wf_lemmas -> ""
    | TypD (id, _, insts) ->
      (match inst d.at insts with
      | {it = AliasT t; _} -> "Type " ^ typ_name id.it ^ " = “:" ^ render_type env t ^ "”\n\n"
      | t -> "Datatype:\n  " ^ datatype env id t ^ "\nEnd\n\n") ^
      type_fragment id
    | DecD (id, params, t, clauses) when direct clauses ->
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
          | TypD (id, _, insts) -> id, datatype env id (inst d.at insts)
          | _ -> error d.at "mixed recursive datatype group"
        ) ds in
        "Datatype:\n  " ^ String.concat ";\n  " (List.map snd types) ^ "\nEnd\n\n" ^
        String.concat "" (List.map (fun (id, _) -> type_fragment id) types)
      | _ -> error d.at "unsupported mutual definition group"

  and emit_relations ds =
    let rules = List.concat_map (fun d ->
      match d.it with
      | RelD (id, [], _, _, rules) when rules <> [] -> List.map (render_rule env id) rules
      | _ -> error d.at "expected a relation with rules and no extra parameters"
    ) ds in
    unique (List.hd ds).at "rule" (List.map fst rules);
    let name = match (List.hd ds).it with RelD (id, _, _, _, _) -> rel_name id.it | _ -> assert false in
    "Inductive " ^ name ^ ":\n" ^ String.concat "\n"
      (List.map (fun (label, body) -> "[" ^ label ^ ":]\n  " ^ body) rules) ^ "\nEnd\n\n"
  in
  let body = String.concat "" (List.map emit il) in
  Names.iter (fun name b -> if not (NameSet.mem name !seen_types) then
    error b.at ("unknown type anchor " ^ name)) bindings.types;
  Names.iter (fun name b -> if not (NameSet.mem name !seen_functions) then
    error b.at ("unknown or directly emittable definition " ^ name)) bindings.functions;
  "Theory " ^ theory ^ "\nAncestors\n  specTecPrelude\n\n" ^ body
