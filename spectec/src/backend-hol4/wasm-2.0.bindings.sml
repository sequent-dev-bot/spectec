(* bind def inv_concat_ *)
Definition inv_concat__def:
  (inv_concat_ [] = []) /\
  (inv_concat_ [x] = [[x]]) /\
  (inv_concat_ (x::y::xs) = [x;y] :: inv_concat_ xs)
End

(* bind def disjoint_ *)
(* Preserve negated membership on the empty tail. *)
Definition disjoint__def:
  disjoint_ = ALL_DISTINCT
End

(* after type uN *)
(* Dynamic-width representations are natural numbers, with the width supplied
   by the enclosing IL signature or by a numeric argument. *)
Definition wasm_unsigned_def:
  wasm_unsigned (mk_uN x) = x
End

Definition wasm_wrap_int_def:
  wasm_wrap_int n x = mk_uN (Num (x % &(2 EXP n)))
End

Definition wasm_signed_def:
  (wasm_signed : num -> num -> int) n x = if 2 EXP (n - 1) <= x then &x - &(2 EXP n) else &x
End

(* after type fN *)
Definition wasm_float_format_def:
  wasm_float_format n =
    if n = (32:num) then (23:num,8:num) else if n = 64 then (52,11) else ARB
End

Definition wasm_float_sign_def:
  (wasm_float_sign (POS m) = F) /\
  (wasm_float_sign (fN_NEG m) = T)
End

Definition wasm_float_mag_def:
  (wasm_float_mag (POS m) = m) /\
  (wasm_float_mag (fN_NEG m) = m)
End

Definition wasm_float_make_def:
  wasm_float_make s m = if s then fN_NEG m else POS m
End

Definition wasm_float_encode_def:
  wasm_float_encode n x =
    let (m,e) = wasm_float_format n in
    let bias = 2 EXP (e - 1) - 1 in
    let hi = 2 EXP e - 1 in
    (if wasm_float_sign x then 2 EXP (n - 1) else 0) +
    (case wasm_float_mag x of
       NORM p exp => Num (exp + &bias) * 2 EXP m + p
     | SUBNORM p => p
     | INF => hi * 2 EXP m
     | NAN p => hi * 2 EXP m + p)
End

Definition wasm_float_decode_def:
  wasm_float_decode n bits =
    let (m,e) = wasm_float_format n in
    let p = bits MOD (2 EXP m) in
    let exp = (bits DIV (2 EXP m)) MOD (2 EXP e) in
    wasm_float_make (BIT (n - 1) bits)
      (if exp = 0 then SUBNORM p
       else if exp = 2 EXP e - 1 then if p = 0 then INF else NAN p
       else NORM p (&exp - &(2 EXP (e - 1) - 1)))
End

Definition wasm_float_nan_def:
  wasm_float_nan x <=> ?p. wasm_float_mag x = NAN p
End

Definition wasm_nan_bit_def:
  wasm_nan_bit n = 2 EXP (FST (wasm_float_format n) - 1)
End

Definition wasm_noncanonical_nan_def:
  wasm_noncanonical_nan n x <=>
    ?p. wasm_float_mag x = NAN p /\ p <> wasm_nan_bit n
End

Definition wasm_canonical_nans_def:
  wasm_canonical_nans h = [POS (NAN h); fN_NEG (NAN h)]
End

Definition wasm_arithmetic_nans_def:
  wasm_arithmetic_nans h =
    GENLIST (\k. POS (NAN (h + k))) h ++
    GENLIST (\k. fN_NEG (NAN (h + k))) h
End

Theorem wasm_canonical_nans_mem[simp]:
  MEM x (wasm_canonical_nans h) <=>
    x = POS (NAN h) \/ x = fN_NEG (NAN h)
Proof
  simp[wasm_canonical_nans_def]
QED

Theorem wasm_arithmetic_nans_mem:
  MEM x (wasm_arithmetic_nans h) <=>
    ?p. h <= p /\ p < h + h /\ (x = POS (NAN p) \/ x = fN_NEG (NAN p))
Proof
  Cases_on ‘x’ >> rename1 ‘MEM (_ m) _’ >> Cases_on ‘m’
  >> simp[wasm_arithmetic_nans_def, listTheory.MEM_GENLIST]
  >> eq_tac >> rw[]
  >> qexists_tac ‘n - h’ >> decide_tac
QED

(* Preserve both signs and every permitted payload for computational NaNs. *)
Definition wasm_float_results_def:
  wasm_float_results m n inputs result =
    if wasm_float_nan result then
      if EXISTS (wasm_noncanonical_nan m) inputs then
        wasm_arithmetic_nans (wasm_nan_bit n)
      else wasm_canonical_nans (wasm_nan_bit n)
    else [result]
End

Definition wasm_fp32_def:
  wasm_fp32 x = fp32_to_float (n2w (wasm_float_encode 32 x))
End

Definition wasm_fp64_def:
  wasm_fp64 x = fp64_to_float (n2w (wasm_float_encode 64 x))
End

Definition wasm_from_fp32_def:
  wasm_from_fp32 x = wasm_float_decode 32 (w2n (float_to_fp32 x))
End

Definition wasm_from_fp64_def:
  wasm_from_fp64 x = wasm_float_decode 64 (w2n (float_to_fp64 x))
End

Definition wasm_float_unary_def:
  wasm_float_unary f g n x =
    if n = (32:num) then wasm_float_results 32 32 [x] (wasm_from_fp32 (f (wasm_fp32 x)))
    else if n = 64 then wasm_float_results 64 64 [x] (wasm_from_fp64 (g (wasm_fp64 x)))
    else ARB
End

Definition wasm_float_binary_def:
  wasm_float_binary f g n x y =
    if n = (32:num) then wasm_float_results 32 32 [x;y] (wasm_from_fp32 (f (wasm_fp32 x) (wasm_fp32 y)))
    else if n = 64 then wasm_float_results 64 64 [x;y] (wasm_from_fp64 (g (wasm_fp64 x) (wasm_fp64 y)))
    else ARB
End

Definition wasm_float_pred_def:
  wasm_float_pred f g n x y <=>
    if n = (32:num) then f (wasm_fp32 x) (wasm_fp32 y)
    else if n = 64 then g (wasm_fp64 x) (wasm_fp64 y)
    else ARB
End

Definition wasm_float_lt_def:
  wasm_float_lt = wasm_float_pred float_less_than float_less_than
End

Definition wasm_float_extremum_def:
  wasm_float_extremum min n x y =
    if wasm_float_nan x then wasm_float_results n n [x;y] x
    else if wasm_float_nan y then wasm_float_results n n [x;y] y
    else if wasm_float_lt n x y then [if min then x else y]
    else if wasm_float_lt n y x then [if min then y else x]
    else [if wasm_float_sign x = min then x else y]
End

Definition wasm_float_trunc_def:
  wasm_float_trunc n x =
    if n = (32:num) then float_to_int roundTowardZero (wasm_fp32 x)
    else if n = 64 then float_to_int roundTowardZero (wasm_fp64 x)
    else ARB
End

Definition wasm_float_from_int_def:
  wasm_float_from_int n i =
    if n = (32:num) then wasm_from_fp32 (real_to_float roundTiesToEven (real_of_int i))
    else if n = 64 then wasm_from_fp64 (real_to_float roundTiesToEven (real_of_int i))
    else ARB
End

(* after type byte *)
(* Bytes are least significant first. Bit sequences use the opposite order. *)
Definition wasm_bytes_def:
  wasm_bytes n x = GENLIST (\i. mk_byte ((x DIV 2 EXP (8 * i)) MOD 256)) (n DIV 8)
End

Definition wasm_unbytes_def:
  (wasm_unbytes [] = 0) /\
  (wasm_unbytes (mk_byte b :: bs) = b + 256 * wasm_unbytes bs)
End

(* after type bit *)
Definition wasm_bits_def:
  wasm_bits n x = GENLIST (\i. mk_bit (if BIT (n - 1 - i) x then 1 else 0)) n
End

Definition wasm_unbits_def:
  wasm_unbits bs = FOLDL (\x b. case b of mk_bit d => 2 * x + d) 0 bs
End

(* after type sx *)
Definition wasm_int_value_def:
  ((wasm_int_value : num -> sx -> num -> int) n U x = &x) /\
  (wasm_int_value n sx_S x = wasm_signed n x)
End

Definition wasm_int_bounds_def:
  ((wasm_int_bounds : num -> sx -> int # int) n U = (0, &(2 EXP n) - 1)) /\
  (wasm_int_bounds n sx_S = (-&(2 EXP (n - 1)), &(2 EXP (n - 1)) - 1))
End

Definition wasm_saturate_def:
  wasm_saturate n sx x =
    let (lo,hi) = wasm_int_bounds n sx in
    wasm_wrap_int n (if x < lo then lo else if hi < x then hi else x)
End

(* after type num_ *)
Definition wasm_num_bits_def:
  (wasm_num_bits (mk_num__0 i x) = wasm_unsigned x) /\
  (wasm_num_bits (mk_num__1 Fnn_F32 x) = wasm_float_encode 32 x) /\
  (wasm_num_bits (mk_num__1 Fnn_F64 x) = wasm_float_encode 64 x)
End

Definition wasm_num_of_bits_def:
  (wasm_num_of_bits numtype_I32 x = mk_num__0 Inn_I32 (mk_uN x)) /\
  (wasm_num_of_bits numtype_I64 x = mk_num__0 Inn_I64 (mk_uN x)) /\
  (wasm_num_of_bits numtype_F32 x = mk_num__1 Fnn_F32 (wasm_float_decode 32 x)) /\
  (wasm_num_of_bits numtype_F64 x = mk_num__1 Fnn_F64 (wasm_float_decode 64 x))
End

Definition wasm_num_width_def:
  (wasm_num_width numtype_I32 = (32:num)) /\
  (wasm_num_width numtype_I64 = (64:num)) /\
  (wasm_num_width numtype_F32 = (32:num)) /\
  (wasm_num_width numtype_F64 = (64:num))
End

(* after type lane_ *)
Definition wasm_lane_bits_def:
  (wasm_lane_bits (mk_lane__0 i x) = wasm_unsigned x) /\
  (wasm_lane_bits (mk_lane__1 Fnn_F32 x) = wasm_float_encode 32 x) /\
  (wasm_lane_bits (mk_lane__1 Fnn_F64 x) = wasm_float_encode 64 x)
End

Definition wasm_lane_of_bits_def:
  (wasm_lane_of_bits lanetype_I8 x = mk_lane__0 Jnn_I8 (mk_uN x)) /\
  (wasm_lane_of_bits lanetype_I16 x = mk_lane__0 Jnn_I16 (mk_uN x)) /\
  (wasm_lane_of_bits lanetype_I32 x = mk_lane__0 Jnn_I32 (mk_uN x)) /\
  (wasm_lane_of_bits lanetype_I64 x = mk_lane__0 Jnn_I64 (mk_uN x)) /\
  (wasm_lane_of_bits lanetype_F32 x = mk_lane__1 Fnn_F32 (wasm_float_decode 32 x)) /\
  (wasm_lane_of_bits lanetype_F64 x = mk_lane__1 Fnn_F64 (wasm_float_decode 64 x))
End

(* bind def s33_to_u32 *)
Definition s33_to_u32_def:
  s33_to_u32 (mk_sN x) = wasm_wrap_int 32 x
End

(* bind def truncz *)
Definition truncz_def:
  truncz = st_trunc_rat
End

(* bind def wrap__ *)
Definition wrap___def:
  wrap__ m n x = mk_uN (wasm_unsigned x MOD (2 EXP n))
End

(* bind def extend__ *)
Definition extend___def:
  extend__ m n sx x = wasm_wrap_int n (wasm_int_value m sx (wasm_unsigned x))
End

(* bind def narrow__ *)
Definition narrow___def:
  narrow__ m n sx x = wasm_saturate n sx (wasm_signed m (wasm_unsigned x))
End

(* bind def iand_ *)
Definition iand__def:
  iand_ n (mk_uN x) (mk_uN y) =
    mk_uN (BITWISE n ($/\) x y)
End

(* bind def iandnot_ *)
Definition iandnot__def:
  iandnot_ n (mk_uN x) (mk_uN y) =
    mk_uN (BITWISE n (\a b. a /\ ~b) x y)
End

(* bind def ior_ *)
Definition ior__def:
  ior_ n (mk_uN x) (mk_uN y) =
    mk_uN (BITWISE n ($\/) x y)
End

(* bind def ixor_ *)
Definition ixor__def:
  ixor_ n (mk_uN x) (mk_uN y) =
    mk_uN (BITWISE n ($<>) x y)
End

(* bind def ishl_ *)
Definition ishl__def:
  ishl_ n (mk_uN x) (mk_uN y) =
    mk_uN (x * 2 EXP (y MOD n) MOD (2 EXP n))
End

(* bind def irotl_ *)
Definition irotl__def:
  irotl_ n (mk_uN x) (mk_uN y) =
    mk_uN (let k = y MOD n in
      (x * 2 EXP k) MOD (2 EXP n) + x DIV (2 EXP (n - k)))
End

(* bind def irotr_ *)
Definition irotr__def:
  irotr_ n (mk_uN x) (mk_uN y) =
    mk_uN (let k = y MOD n in
      x DIV (2 EXP k) + (x MOD (2 EXP k)) * 2 EXP (n - k))
End

(* bind def ishr_ *)
Definition ishr__def:
  ishr_ n sx (mk_uN x) (mk_uN y) =
    wasm_wrap_int n (wasm_int_value n sx x / &(2 EXP (y MOD n)))
End

(* bind def inot_ *)
Definition inot__def:
  inot_ n (mk_uN x) = mk_uN (2 EXP n - 1 - x)
End

(* bind def irev_ *)
Definition irev__def:
  irev_ n (mk_uN x) = mk_uN (BIT_REVERSE n x)
End

(* bind def iclz_ *)
Definition iclz__def:
  iclz_ n (mk_uN x) = mk_uN (LEAST i. i = n \/ BIT (n - 1 - i) x)
End

(* bind def ictz_ *)
Definition ictz__def:
  ictz_ n (mk_uN x) = mk_uN (LEAST i. i = n \/ BIT i x)
End

(* bind def ipopcnt_ *)
Definition ipopcnt__def:
  ipopcnt_ n (mk_uN x) = mk_uN (LENGTH (FILTER (\i. BIT i x) (GENLIST I n)))
End

(* bind def ibitselect_ *)
Definition ibitselect__def:
  ibitselect_ n (mk_uN x) (mk_uN y) (mk_uN mask) =
    mk_uN (BITWISE n ($/\) x mask + BITWISE n (\a b. a /\ ~b) y mask)
End

(* bind def iavgr_ *)
Definition iavgr__def:
  iavgr_ n sx (mk_uN x) (mk_uN y) =
    wasm_wrap_int n ((wasm_int_value n sx x + wasm_int_value n sx y + 1) / 2)
End

(* bind def iq15mulr_sat_ *)
Definition iq15mulr_sat__def:
  iq15mulr_sat_ n sx (mk_uN x) (mk_uN y) =
    wasm_saturate n sx ((wasm_signed n x * wasm_signed n y + 16384) / 32768)
End

(* bind def ibits_ *)
Definition ibits__def:
  ibits_ n x = wasm_bits n (wasm_unsigned x)
End

(* bind def fbits_ *)
Definition fbits__def:
  fbits_ n x = wasm_bits n (wasm_float_encode n x)
End

(* bind def ibytes_ *)
Definition ibytes__def:
  ibytes_ n x = wasm_bytes n (wasm_unsigned x)
End

(* bind def fbytes_ *)
Definition fbytes__def:
  fbytes_ n x = wasm_bytes n (wasm_float_encode n x)
End

(* bind def nbytes_ *)
Definition nbytes__def:
  nbytes_ t x = wasm_bytes (wasm_num_width t) (wasm_num_bits x)
End

(* bind def vbytes_ *)
Definition vbytes__def:
  vbytes_ vectype_V128 x = wasm_bytes 128 (wasm_unsigned x)
End

(* bind def inv_ibits_ *)
Definition inv_ibits__def:
  inv_ibits_ n bs = mk_uN (wasm_unbits bs MOD (2 EXP n))
End

(* bind def inv_fbits_ *)
Definition inv_fbits__def:
  inv_fbits_ n bs = wasm_float_decode n (wasm_unbits bs)
End

(* bind def inv_ibytes_ *)
Definition inv_ibytes__def:
  inv_ibytes_ n bs = mk_uN (wasm_unbytes bs MOD (2 EXP n))
End

(* bind def inv_fbytes_ *)
Definition inv_fbytes__def:
  inv_fbytes_ n bs = wasm_float_decode n (wasm_unbytes bs)
End

(* bind def inv_nbytes_ *)
Definition inv_nbytes__def:
  inv_nbytes_ t bs = wasm_num_of_bits t (wasm_unbytes bs)
End

(* bind def inv_vbytes_ *)
Definition inv_vbytes__def:
  inv_vbytes_ vectype_V128 bs = mk_uN (wasm_unbytes bs MOD (2 EXP 128))
End

(* bind def reinterpret__ *)
Definition reinterpret___def:
  reinterpret__ src dst x = wasm_num_of_bits dst (wasm_num_bits x)
End

(* bind def fadd_ *)
Definition fadd__def:
  fadd_ =
    wasm_float_binary (\x y. SND (float_add roundTiesToEven x y))
                      (\x y. SND (float_add roundTiesToEven x y))
End

(* bind def fsub_ *)
Definition fsub__def:
  fsub_ =
    wasm_float_binary (\x y. SND (float_sub roundTiesToEven x y))
                      (\x y. SND (float_sub roundTiesToEven x y))
End

(* bind def fmul_ *)
Definition fmul__def:
  fmul_ =
    wasm_float_binary (\x y. SND (float_mul roundTiesToEven x y))
                      (\x y. SND (float_mul roundTiesToEven x y))
End

(* bind def fdiv_ *)
Definition fdiv__def:
  fdiv_ =
    wasm_float_binary (\x y. SND (float_div roundTiesToEven x y))
                      (\x y. SND (float_div roundTiesToEven x y))
End

(* bind def fabs_ *)
Definition fabs__def:
  fabs_ n x = [POS (wasm_float_mag x)]
End

(* bind def fneg_ *)
Definition fneg__def:
  fneg_ n x = [wasm_float_make (~wasm_float_sign x) (wasm_float_mag x)]
End

(* bind def fcopysign_ *)
Definition fcopysign__def:
  fcopysign_ n x y = [wasm_float_make (wasm_float_sign y) (wasm_float_mag x)]
End

(* bind def fmin_ *)
Definition fmin__def:
  fmin_ = wasm_float_extremum T
End

(* bind def fmax_ *)
Definition fmax__def:
  fmax_ = wasm_float_extremum F
End

(* bind def fpmin_ *)
Definition fpmin__def:
  fpmin_ n x y = [if wasm_float_lt n y x then y else x]
End

(* bind def fpmax_ *)
Definition fpmax__def:
  fpmax_ n x y = [if wasm_float_lt n x y then y else x]
End

(* bind def fsqrt_ *)
Definition fsqrt__def:
  fsqrt_ =
    wasm_float_unary (\x. SND (float_sqrt roundTiesToEven x))
                     (\x. SND (float_sqrt roundTiesToEven x))
End

(* bind def fceil_ *)
Definition fceil__def:
  fceil_ =
    wasm_float_unary (float_round_to_integral roundTowardPositive) (float_round_to_integral roundTowardPositive)
End

(* bind def ffloor_ *)
Definition ffloor__def:
  ffloor_ =
    wasm_float_unary (float_round_to_integral roundTowardNegative) (float_round_to_integral roundTowardNegative)
End

(* bind def fnearest_ *)
Definition fnearest__def:
  fnearest_ =
    wasm_float_unary (float_round_to_integral roundTiesToEven) (float_round_to_integral roundTiesToEven)
End

(* bind def ftrunc_ *)
Definition ftrunc__def:
  ftrunc_ =
    wasm_float_unary (float_round_to_integral roundTowardZero) (float_round_to_integral roundTowardZero)
End

(* bind def feq_ *)
Definition feq__def:
  feq_ n x y = mk_uN (if wasm_float_pred float_equal float_equal n x y then 1 else 0)
End

(* bind def fne_ *)
Definition fne__def:
  fne_ n x y = mk_uN (if wasm_float_pred (\a b. ~float_equal a b) (\a b. ~float_equal a b) n x y then 1 else 0)
End

(* bind def flt_ *)
Definition flt__def:
  flt_ n x y = mk_uN (if wasm_float_pred float_less_than float_less_than n x y then 1 else 0)
End

(* bind def fle_ *)
Definition fle__def:
  fle_ n x y = mk_uN (if wasm_float_pred float_less_equal float_less_equal n x y then 1 else 0)
End

(* bind def fgt_ *)
Definition fgt__def:
  fgt_ n x y = mk_uN (if wasm_float_pred float_greater_than float_greater_than n x y then 1 else 0)
End

(* bind def fge_ *)
Definition fge__def:
  fge_ n x y = mk_uN (if wasm_float_pred float_greater_equal float_greater_equal n x y then 1 else 0)
End

(* bind def trunc__ *)
Definition trunc___def:
  trunc__ m n sx x =
    let (lo,hi) = wasm_int_bounds n sx in
    case wasm_float_trunc m x of
      NONE => NONE
    | SOME i => if lo <= i /\ i <= hi then SOME (wasm_wrap_int n i) else NONE
End

(* bind def trunc_sat__ *)
Definition trunc_sat___def:
  trunc_sat__ m n sx x =
    SOME (case wasm_float_trunc m x of
      SOME i => wasm_saturate n sx i
    | NONE =>
        let (lo,hi) = wasm_int_bounds n sx in
        wasm_wrap_int n (if wasm_float_nan x then 0 else if wasm_float_sign x then lo else hi))
End

(* bind def convert__ *)
Definition convert___def:
  convert__ m n sx x = wasm_float_from_int n (wasm_int_value m sx (wasm_unsigned x))
End

(* bind def demote__ *)
Definition demote___def:
  demote__ m n x =
    if m <> (64:num) \/ n <> (32:num) then ARB else
    wasm_float_results 64 32 [x]
      (wasm_float_decode 32 (w2n (fp64_to_fp32 roundTiesToEven (n2w (wasm_float_encode 64 x)))))
End

(* bind def promote__ *)
Definition promote___def:
  promote__ m n x =
    if m <> (32:num) \/ n <> (64:num) then ARB else
    wasm_float_results 32 64 [x]
      (wasm_float_decode 64 (w2n (fp32_to_fp64 (n2w (wasm_float_encode 32 x)))))
End

(* bind def lanes_ *)
Definition lanes__def:
  lanes_ (X t (mk_dim count)) x =
    let w = lsize t in
    GENLIST (\i. wasm_lane_of_bits t ((wasm_unsigned x DIV (2 EXP (w * i))) MOD (2 EXP w))) count
End

(* bind def inv_lanes_ *)
Definition inv_lanes__def:
  inv_lanes_ (X t (mk_dim count)) xs =
    let w = lsize t in
    mk_uN (FOLDR (\x bits. wasm_lane_bits x + 2 EXP w * bits) 0 xs MOD (2 EXP (w * count)))
End
