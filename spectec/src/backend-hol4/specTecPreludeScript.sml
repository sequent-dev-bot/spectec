Theory specTecPrelude
Ancestors
  rat machine_ieee string

Definition st_trunc_rat_def:
  st_trunc_rat r = int_quot (RATN r) (&RATD r)
End

Definition st_option_list_def[simp]:
  (st_option_list NONE = []) /\
  (st_option_list (SOME x) = [x])
End

Definition st_option_append_def:
  (st_option_append NONE y = y) /\
  (st_option_append (SOME x) y = SOME x)
End

Definition st_option_map3_def:
  st_option_map3 f x y z = OPTION_MAP2 I (OPTION_MAP2 f x y) z
End

Definition st_map3_def:
  st_map3 f xs ys zs = MAP2 I (MAP2 f xs ys) zs
End

Definition st_all3_def:
  st_all3 p xs ys zs <=>
    LENGTH xs = LENGTH ys /\ LIST_REL (\(x,y) z. p x y z) (MAP2 (\x y. (x,y)) xs ys) zs
End

Theorem st_all3_mono[mono]:
  (!x y z. p x y z ==> q x y z) ==> st_all3 p xs ys zs ==> st_all3 q xs ys zs
Proof
  rw[st_all3_def]
  >> irule listTheory.LIST_REL_mono
  >> qexists_tac ‘\(x,y) z. p x y z’
  >> simp[pairTheory.FORALL_PROD]
QED

Definition st_slice_def:
  st_slice xs i n = TAKE n (DROP i xs)
End

Definition st_update_def:
  st_update f i xs = LUPDATE (f (EL i xs)) i xs
End

Definition st_update_slice_def:
  st_update_slice f i n xs = TAKE i xs ++ f (st_slice xs i n) ++ DROP (i + n) xs
End
