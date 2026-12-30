Theory IterationChecks
Ancestors Translation
Libs numLib

val lt_one = numLib.DECIDE “!i:num. i < 1 <=> i = 0”

Theorem indexed_result:
  fun_build n xs <=> xs = GENLIST I n
Proof
  simp[fun_build_cases, fun_item_cases, Once listTheory.LIST_EQ_REWRITE] >>
  eq_tac >> strip_tac >> fs[]
QED

Theorem indexed_examples:
  fun_build 0 [] /\ ~fun_build 0 [7] /\
  fun_build 2 [0;1] /\ ~fun_build 2 [0] /\ ~fun_build 2 [0;1;7]
Proof
  simp[indexed_result] >> EVAL_TAC
QED

Theorem indexed_zip:
  fun_zip 0 [] [] [] /\ ~fun_zip 0 [] [] [7] /\
  fun_zip 1 [10] [20] [30] /\ ~fun_zip 1 [10] [20] [31] /\
  ~fun_zip 1 [10] [20] [] /\ ~fun_zip 1 [10] [20] [30;7] /\
  ~fun_zip 1 [] [20] [30] /\ ~fun_zip 1 [10] [20;7] [30]
Proof
  simp[fun_zip_cases, fun_add_cases, lt_one]
QED

Theorem indexed_input_prefix:
  fun_prefix 1 [10;20] [10] /\ ~fun_prefix 1 [] [10]
Proof
  simp[fun_prefix_cases, fun_item_cases, lt_one]
QED

Theorem unindexed_zip:
  fun_zip_count 0 [] [] [] /\
  fun_zip_count 1 [10] [20] [30] /\ ~fun_zip_count 1 [10] [20] []
Proof
  simp[fun_zip_count_cases, specTecPreludeTheory.st_all3_def, fun_add_cases]
QED

Theorem bounded_guard:
  Guard 0 /\ ~Guard 1 /\ Guard 2
Proof
  simp[Guard_cases]
QED
