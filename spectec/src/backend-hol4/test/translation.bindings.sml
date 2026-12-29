(* after type input *)
Definition offset_def:
  (offset : num -> num) n = n + 10
End

(* bind def external *)
Definition external_def:
  (external : input -> num) STOP = offset 0 /\
  external (DUO n m) = offset (n + m)
End
