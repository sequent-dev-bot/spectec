type t

val create :
  omitted:(string -> bool) -> composed:string list ->
  type_fragments:(string * string) list -> function_fragments:(string * string) list ->
  Il.Ast.script -> t
val atom : Xl.Atom.atom -> string
val type_name : t -> string -> string
val type_variable : string -> string
val function_name : t -> string -> string
val relation_name : t -> string -> string
val append_name : t -> string -> string
val constructor : t -> string -> Il.Ast.mixop -> string
val field : t -> string -> Xl.Atom.atom -> string
val field_alias : t -> string -> Xl.Atom.atom -> string option
val rule : t -> string -> string -> string
val variable : t -> string -> string
val fresh_variable : t -> string -> string
val temporary : t -> string -> int -> string
