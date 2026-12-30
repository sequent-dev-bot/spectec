(* after type input *)
Definition offset_def:
  (offset : num -> num) n = n + 10
End

(* bind def external *)
Definition external_def:
  (external : input -> num) STOP = offset 0 /\
  external (DUO n m) = offset (n + m)
End

(* after type basket *)
Definition basket_empty_def:
  (basket_empty : basket -> bool) r = (r.ITEMS = [])
End

(* after type bucket *)
Definition bucket_empty_def:
  (bucket_empty : (bool, num) bucket -> bool) r =
    ((r.ITEMS = []) /\ ((r with ITEMS := [1]).ITEMS = [1]) /\ (r.FLAG = NONE))
End

(* bind def bucket_ITEMS *)
Definition bucket_ITEMS_def:
  (bucket_ITEMS : num -> num) n = n + 1
End

(* bind def tree_case *)
Definition tree_case_def:
  (tree_case : num -> num) n = n + 2
End
