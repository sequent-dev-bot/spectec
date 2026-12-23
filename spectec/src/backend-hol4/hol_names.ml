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
  | Field of string
  | Rule of string * string
  | Variable of string

module Keys = Map.Make (struct type t = key let compare = compare end)

type t = {names : string Keys.t; used_variables : Set.t}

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
  | Type s | Function s | Relation s | Constructor (_, s) | Field s | Rule (_, s) | Variable s ->
    identifier s

let qualified = function
  | Constructor (owner, name) | Rule (owner, name) -> identifier owner ^ "_" ^ identifier name
  | Append s -> "append_" ^ identifier s ^ "_record"
  | Type s -> identifier s ^ "_type"
  | Function s -> identifier s ^ "_fn"
  | Relation s -> identifier s ^ "_rel"
  | Field s -> identifier s ^ "_field"
  | Variable s -> identifier s ^ "_var"

let rec available taken base n =
  let name = if n = 1 then base else base ^ "_" ^ string_of_int n in
  if taken name then available taken base (n + 1) else name

let allocate ?(suffixes = []) reserved keys names =
  let spellings name = name :: List.map ((^) name) suffixes in
  let taken used name = List.exists (fun s -> Set.mem s used) (spellings name) in
  let reserve used name = List.fold_left (fun used s -> Set.add s used) used (spellings name) in
  let groups = List.fold_left (fun groups k ->
    Strings.update (spelling k) (function None -> Some [k] | Some ks -> Some (k :: ks)) groups
  ) Strings.empty keys in
  let names, used, collisions =
    Strings.fold (fun s keys (names, used, collisions) ->
      (* Allocate unambiguous names before choosing any qualified names. *)
      match keys with
      | [key] when not (taken used s) -> Keys.add key s names, reserve used s, collisions
      | _ -> names, used, List.rev_append keys collisions
    ) groups (names, reserved, [])
  in
  List.fold_left (fun (names, used) key ->
    let name = available (taken used) (qualified key) 1 in
    Keys.add key name names, reserve used name
  ) (names, used) (List.sort compare collisions)

let create ~omitted ~composed ~fragments script =
  let rec declarations acc d =
    match d.it with
    | TypD (id, _, insts) ->
      let members = List.concat_map (fun i ->
        let InstD (_, _, t) = i.it in
        match t.it with
        | VariantT cases -> List.map (fun (m, _, _) -> Constructor (id.it, mixop_name m)) cases
        | StructT fields -> List.map (fun (a, _, _) -> Field (atom a)) fields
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
  let names, _ = allocate (Set.union keywords builtin_types) (select (function Type _ -> true | _ -> false)) Keys.empty in
  let reserved = Set.union keywords library_names in
  let names, terms = allocate reserved (select (function Function _ | Relation _ | Constructor _ -> true | _ -> false)) names in
  let names, _ = allocate keywords (select (function Field _ -> true | _ -> false)) names in
  let theorem_names = Set.fold (fun name acc ->
    List.fold_left (fun acc suffix -> Set.add (name ^ suffix) acc) acc
      ["_def"; "_rules"; "_ind"; "_cases"; "_strongind"]
  ) terms (Set.union reserved (set "ref nil true false")) in
  let names, theorems = allocate theorem_names (select (function Rule _ -> true | _ -> false)) names in
  let variables = List.fold_left variables Set.empty script |> Set.elements |> List.map (fun s -> Variable s) in
  let names, used_variables = allocate terms variables names in
  let rec datatype_names used d =
    match d.it with
    | TypD (id, _, [{it = InstD (_, _, t); _}]) ->
      let name = Keys.find (Type id.it) names in
      let fields = match t.it with
        | StructT fs -> List.concat_map (fun (a, _, _) ->
            let field = name ^ "_" ^ Keys.find (Field (atom a)) names in
            [field; field ^ "_fupd"]
          ) fs
        | _ -> []
      in
      let generated = (name ^ "_case") :: (name ^ "_size") :: fields in
      List.fold_left (fun used s -> Set.add (s ^ "_def") (Set.add s used)) used generated
    | RecD ds -> List.fold_left datatype_names used ds
    | _ -> used
  in
  let reserved = List.fold_left datatype_names (Set.union theorems used_variables) script in
  (* Bindings embed SML and HOL quotations, so reserve identifier spellings in both. *)
  let reserved = List.fold_left (fun used body ->
    let words = String.map (fun c -> if identifier_char c then c else ' ') body in
    List.fold_left (fun used word -> if word = "" then used else Set.add word used)
      used (String.split_on_char ' ' words)
  ) reserved fragments in
  let names, used_variables = allocate ~suffixes:["_def"] reserved (List.map (fun s -> Append s) composed) names in
  {names; used_variables}

let type_name names s = Keys.find (Type s) names.names
let function_name names s = Keys.find (Function s) names.names
let relation_name names s = Keys.find (Relation s) names.names
let append_name names s = Keys.find (Append s) names.names
let constructor names owner m = Keys.find (Constructor (owner, mixop_name m)) names.names
let field names a = Keys.find (Field (atom a)) names.names
let rule names owner s = Keys.find (Rule (owner, s)) names.names
let type_variable s = "'" ^ identifier s

let variable names s =
  match Keys.find_opt (Variable s) names.names with
  | Some name -> name
  | None -> available (fun name -> Set.mem name names.used_variables) (identifier s) 1

let fresh_variable names base =
  available (fun name -> Set.mem name names.used_variables) base 1

let temporary names base n =
  fresh_variable names (base ^ string_of_int n)
