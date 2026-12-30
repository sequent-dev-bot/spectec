open Il.Ast
open Util.Source

module Strings = Map.Make (String)
module Set = Set.Make (String)

type key =
  | Type of string
  | Function of string
  | Relation of string
  | Constructor of string * string
  | Append of string
  | Field of string * string
  | Rule of string * string
  | Variable of string

module Keys = Map.Make (struct type t = key let compare = compare end)

type t = {
  names : string Keys.t;
  original_fields : string Keys.t;
  used_variables : Set.t;
}

let set words = Set.of_list (String.split_on_char ' ' words)

let keywords = set
  "_ abstype and andalso as case datatype do else end eqtype exception fn fun functor handle if in include infix infixr let local nonfix of op open orelse raise rec sharing sig signature struct structure then type val where while with withtype    updated_by forall exists"

let library_names = set
  "T F I K S C W o ARB NONE SOME HD TL MEM MAP MAP2 EVERY EXISTS LENGTH EL TAKE DROP    NULL FILTER ALL_DISTINCT LIST_REL APPEND FOLDL FOLDR GENLIST REPLICATE ZIP UNZIP    OPTION_MAP OPTION_MAP2 THE IS_SOME IS_NONE FST SND SUC PRE NUMERAL BIT BITWISE DIV MOD    ABS MIN MAX EXP LEAST Num int_quot int_rem int_of_num real_of_num rat_of_int rat_of_num    st_slice st_update st_update_slice st_option_append st_option_list st_map3 st_option_map3    st_all3 st_trunc_rat"

let builtin_types = set "num int rat real bool list option string unit prod fun sum char itself word"

let is_letter = function 'A' .. 'Z' | 'a' .. 'z' -> true | _ -> false

let identifier_char = function
  | '0' .. '9' | '_' | '\'' | 'A' .. 'Z' | 'a' .. 'z' -> true
  | _ -> false

let identifier name =
  let part c = if identifier_char c then String.make 1 c else Printf.sprintf "_%02x" (Char.code c) in
  let s = String.to_seq name |> Seq.map part |> List.of_seq |> String.concat "" in
  if s <> "" && is_letter s.[0] then s else "name_" ^ s

let atom a =
  match a.it with Xl.Atom.Atom s -> s | _ -> Xl.Atom.to_string a

let mixop_name m = Xl.Mixop.flatten m |> List.concat |> List.map atom |> String.concat ""

let spelling = function
  | Append s -> "append_" ^ identifier s
  | Type s | Function s | Relation s | Constructor (_, s) | Field (_, s) | Rule (_, s) | Variable s ->
    identifier s

let qualified = function
  | Constructor (owner, name) | Rule (owner, name) -> identifier owner ^ "_" ^ identifier name
  | Append s -> "append_" ^ identifier s ^ "_record"
  | Type s -> identifier s ^ "_type"
  | Function s -> identifier s ^ "_fn"
  | Relation s -> identifier s ^ "_rel"
  | Field (_, s) -> identifier s ^ "_field"
  | Variable s -> identifier s ^ "_var"

let rec available taken base n =
  let name = if n = 1 then base else base ^ "_" ^ string_of_int n in
  if taken name then available taken base (n + 1) else name

let allocate ?(generated = fun _ _ -> []) reserved keys names =
  let spellings key name = name :: generated key name in
  let taken used key name = List.exists (fun s -> Set.mem s used) (spellings key name) in
  let reserve used key name = List.fold_left (fun used s -> Set.add s used) used (spellings key name) in
  let groups = List.fold_left (fun groups k ->
    Strings.update (spelling k) (function None -> Some [k] | Some ks -> Some (k :: ks)) groups
  ) Strings.empty keys in
  let names, used, collisions =
    Strings.fold (fun s keys (names, used, collisions) ->
      (* Allocate unambiguous names before choosing any qualified names. *)
      match keys with
      | [key] when not (taken used key s) -> Keys.add key s names, reserve used key s, collisions
      | _ -> names, used, List.rev_append keys collisions
    ) groups (names, reserved, [])
  in
  List.fold_left (fun (names, used) key ->
    let name = available (taken used key) (qualified key) 1 in
    Keys.add key name names, reserve used key name
  ) (names, used) (List.sort compare collisions)

let identifiers text =
  String.map (fun c -> if identifier_char c then c else ' ') text
  |> String.split_on_char ' ' |> List.filter ((<>) "")

let fragment_definitions body =
  let rec first_identifier = function
    | [] -> None
    | line :: rest ->
      match identifiers line with
      | name :: _ -> Some name
      | [] -> first_identifier rest
  in
  let rec collect terms labels = function
    | [] -> terms, labels
    | line :: rest ->
      match identifiers line with
      | "Definition" :: label :: _ ->
        let quotation = match String.index_opt line ':' with
          | Some i -> String.sub line (i + 1) (String.length line - i - 1)
          | None -> ""
        in
        let terms = match first_identifier (quotation :: rest) with
          | Some name -> Set.add name terms
          | None -> terms
        in
        collect terms (Set.add label labels) rest
      | ("Theorem" | "Triviality") :: label :: _ -> collect terms (Set.add label labels) rest
      | ("val" | "fun") :: name :: _ -> collect (Set.add name terms) labels rest
      | _ -> collect terms labels rest
  in
  collect Set.empty Set.empty (String.split_on_char '\n' body)

let datatype_members name suffixes =
  List.concat_map (fun suffix ->
    let member = name ^ "_" ^ suffix in
    [member; member ^ "_def"]
  ) suffixes

let field_members name field = datatype_members name [field; field ^ "_fupd"]

let create ~omitted ~composed ~type_fragments ~function_fragments script =
  let rec declarations acc d =
    match d.it with
    | TypD (id, _, insts) ->
      let members = List.concat_map (fun i ->
        let InstD (_, _, t) = i.it in
        match t.it with
        | VariantT cases -> List.map (fun (m, _, _) -> Constructor (id.it, mixop_name m)) cases
        | StructT _ -> []
        | AliasT _ -> []
      ) insts in
      Type id.it :: List.rev_append members acc
    | DecD (id, _, _, _) -> Function id.it :: acc
    | RelD (id, _, _, _, rules) when not (omitted id.it) ->
      List.fold_left (fun acc r ->
        let RuleD (name, _, _, _, _) = r.it in
        Rule (id.it, name.it) :: acc
      ) (Relation id.it :: acc) rules
    | RecD ds -> List.fold_left declarations acc ds
    | _ -> acc
  in
  let vars cb = cb, true in
  let collect_exp e = vars (match e.it with VarE id | CallE (id, _) -> Set.singleton id.it | _ -> Set.empty) in
  let collect_quant q = vars (match q.it with ExpP (id, _) | DefP (id, _, _) -> Set.singleton id.it | _ -> Set.empty) in
  let collect_arg a = vars (match a.it with DefA id -> Set.singleton id.it | _ -> Set.empty) in
  let collect_iterexp (iter, bindings) =
    let result = Set.of_list (List.map (fun (id, _) -> id.it) bindings) in
    vars (match iter with ListN (_, Some i) -> Set.add i.it result | _ -> result)
  in
  let collector = {Il.Walk.(base_collector Set.empty Set.union) with
    collect_exp; collect_quant; collect_arg; collect_iterexp} in
  let var_names quants e ps =
    Set.union (Il.Walk.collect_exp collector e)
      (Set.union (Il.Walk.compose_list collector (Il.Walk.collect_quant collector) quants)
        (Il.Walk.compose_list collector (Il.Walk.collect_prem collector) ps))
  in
  let rec variables acc d =
    match d.it with
    | DecD (_, _, _, clauses) -> List.fold_left (fun acc c ->
        let DefD (quants, args, e, ps) = c.it in
        Set.union (Set.union acc (var_names quants e ps))
          (Il.Walk.compose_list collector (Il.Walk.collect_arg collector) args)
      ) acc clauses
    | RelD (id, _, _, _, rules) when not (omitted id.it) -> List.fold_left (fun acc r ->
        let RuleD (_, quants, _, e, ps) = r.it in
        Set.union acc (var_names quants e ps)
      ) acc rules
    | RecD ds -> List.fold_left variables acc ds
    | _ -> acc
  in
  let keys = List.fold_left declarations [] script |> List.sort_uniq compare in
  let select predicate = List.filter predicate keys in
  let type_keys = select (function Type _ -> true | _ -> false) in
  let type_reserved = Set.union keywords builtin_types in
  let names, _ = allocate type_reserved type_keys Keys.empty in
  let rec collect_datatypes types d =
    match d.it with
    | TypD (id, _, [{it = InstD (_, _, t); _}]) ->
      let key = Type id.it in
      (match t.it with
      | StructT fs -> Keys.add key (List.map (fun (a, _, _) -> Field (id.it, atom a)) fs) types
      | VariantT _ -> Keys.add key [] types
      | AliasT _ -> types)
    | RecD ds -> List.fold_left collect_datatypes types ds
    | _ -> types
  in
  let datatypes = List.fold_left collect_datatypes Keys.empty script in
  let original_fields = Keys.fold (fun _ fields names ->
    fst (allocate keywords fields names)
  ) datatypes Keys.empty in
  let names = Keys.union (fun _ name _ -> Some name) names original_fields in
  let members names key name =
    match Keys.find_opt key datatypes with
    | None -> []
    | Some fields ->
      datatype_members name ["case"; "size"] @
        List.concat_map (fun field -> field_members name (Keys.find field names)) fields
  in
  let term_keys = select (function Function _ | Relation _ | Constructor _ -> true | _ -> false) in
  let library = Set.union keywords library_names in
  let original, _ = allocate library term_keys names in
  let type_fragments = Strings.of_list type_fragments in
  let function_fragments = Strings.of_list function_fragments in
  let fragments = List.map snd (Strings.bindings type_fragments @ Strings.bindings function_fragments) in
  let fragment_words = List.concat_map identifiers fragments |> Set.of_list in
  let defined = List.fold_left (fun names body ->
    let terms, labels = fragment_definitions body in
    Set.union names (Set.union terms labels)
  ) Set.empty fragments in
  let fragment_references = Set.diff fragment_words defined in
  let constructors seen insts id =
    List.fold_left (fun seen i -> match i.it with
      | InstD (_, _, {it = VariantT cases; _}) ->
        List.fold_left (fun seen (m, _, _) ->
          let key = Constructor (id.it, mixop_name m) in
          Strings.add (Keys.find key original) key seen
        ) seen cases
      | _ -> seen
    ) seen insts
  in
  let rec referenced (seen, fixed) d =
    let protect fragment (seen, fixed) =
      match fragment with
      | None -> seen, fixed
      | Some body ->
        let used = Set.inter fragment_references (Set.of_list (identifiers body)) in
        seen, Strings.fold (fun name key fixed ->
          if Set.mem name used then Keys.add key name fixed else fixed
        ) seen fixed
    in
    match d.it with
    | TypD (id, _, insts) ->
      protect (Strings.find_opt id.it type_fragments) (constructors seen insts id, fixed)
    | DecD (id, _, _, _) ->
      let key = Function id.it in
      let name = Keys.find key original in
      let fragment = Strings.find_opt id.it function_fragments in
      let seen, fixed = protect fragment (seen, fixed) in
      let name, fixed = match fragment with
        | None -> name, fixed
        | Some body ->
          let plain = spelling key in
          let definitions, _ = fragment_definitions body in
          let name = if Set.mem plain definitions && not (Set.mem name definitions) then plain else name in
          name, Keys.add key name fixed
      in
      Strings.add name key seen, fixed
    | RecD ds ->
      let seen = List.fold_left (fun seen d -> match d.it with
        | TypD (id, _, insts) -> constructors seen insts id
        | _ -> seen
      ) seen ds in
      List.fold_left referenced (seen, fixed) ds
    | _ -> seen, fixed
  in
  let _, fixed = List.fold_left referenced (Strings.empty, Keys.empty) script in
  let generated key name =
    let suffixes = match key with
      | Function _ | Constructor _ -> ["_def"]
      | Relation _ -> ["_def"; "_rules"; "_ind"; "_cases"; "_strongind"]
      | _ -> []
    in
    List.map ((^) name) suffixes
  in
  let reserve name used =
    if Set.mem name used then
      Util.Error.error no_region "HOL4 translation" ("binding name clashes with " ^ name);
    Set.add name used
  in
  let names, reserved = Keys.fold (fun key name (names, used) ->
    let used = reserve name used in
    Keys.add key name names, List.fold_left (fun used s -> Set.add s used) used (generated key name)
  ) fixed (names, library) in
  let occupied = Set.union reserved defined in
  (* Opaque fragments may fix both datatype names and record selectors. *)
  let mentions names = List.exists (fun name -> Set.mem name fragment_references) names in
  let pinned_type key =
    let name = Keys.find key names in
    Set.mem name fragment_words || mentions (members names key name)
  in
  (* Keep type and field spellings separate from the constants they generate. *)
  let mark names = List.map ((^) ":") names in
  let occupied = Set.map ((^) ":") occupied in
  let allocate_datatypes keys reserved pinned generated names =
    let keep, rename = List.partition (fun key -> pinned key (Keys.find key names)) keys in
    let reserved = List.fold_left (fun used key ->
      let name = Keys.find key names in
      List.fold_left (fun used s -> Set.add s used) used (name :: mark (generated key name))
    ) reserved keep in
    allocate ~generated:(fun key name -> mark (generated key name)) reserved rename names |> fst
  in
  let names = Keys.fold (fun key fields names ->
    if pinned_type key then
      let owner = Keys.find key names in
      let generated _ name = field_members owner name in
      let reserved = Set.union keywords occupied in
      allocate_datatypes fields reserved
        (fun key name -> mentions (generated key name)) generated names
    else names
  ) datatypes names in
  let names = allocate_datatypes type_keys (Set.union type_reserved occupied)
    (fun key _ -> pinned_type key) (members names) names in
  let reserved = Keys.fold (fun key _ used ->
    List.fold_left (fun used s ->
      if Set.mem (":" ^ s) occupied then
        Util.Error.error no_region "HOL4 translation" ("binding name clashes with generated datatype member " ^ s);
      Set.add s used
    ) used (members names key (Keys.find key names))
  ) datatypes reserved in
  let names, terms = allocate ~generated (Set.union reserved fragment_words)
    (List.filter (fun k -> not (Keys.mem k fixed)) term_keys) names in
  let names, theorems = allocate (Set.union terms (set "ref nil true false"))
    (select (function Rule _ -> true | _ -> false)) names in
  let variables = List.fold_left variables Set.empty script |> Set.elements |> List.map (fun s -> Variable s) in
  let names, used_variables = allocate terms variables names in
  let reserved = Set.union theorems used_variables in
  let names, used_variables = allocate ~generated:(fun _ name -> [name ^ "_def"]) reserved (List.map (fun s -> Append s) composed) names in
  {names; original_fields; used_variables}

let type_name names s = Keys.find (Type s) names.names
let function_name names s = Keys.find (Function s) names.names
let relation_name names s = Keys.find (Relation s) names.names
let append_name names s = Keys.find (Append s) names.names
let constructor names owner m = Keys.find (Constructor (owner, mixop_name m)) names.names
let field names owner a = Keys.find (Field (owner, atom a)) names.names

let field_alias names owner a =
  let key = Field (owner, atom a) in
  let original = Keys.find key names.original_fields in
  if original = Keys.find key names.names then None else Some original
let rule names owner s = Keys.find (Rule (owner, s)) names.names
let type_variable s = "'" ^ identifier s

let variable names s =
  match Keys.find_opt (Variable s) names.names with
  | Some name -> name
  | None -> available (fun name -> Set.mem name names.used_variables) (identifier s) 1

let fresh_variable names base =
  available (fun name -> Set.mem name names.used_variables || Keys.mem (Variable name) names.names) base 1

let temporary names base n =
  fresh_variable names (base ^ string_of_int n)
