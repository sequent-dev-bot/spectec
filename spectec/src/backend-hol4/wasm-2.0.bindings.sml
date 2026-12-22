(* bind def inv_concat_ *)
Definition st_f_inv_uconcat_u_def:
  (st_f_inv_uconcat_u [] = []) /\
  (st_f_inv_uconcat_u (x::y::xs) = [x;y] :: st_f_inv_uconcat_u xs)
End

(* bind def disjoint_ *)
(* Preserve negated membership on the empty tail. *)
Definition st_f_disjoint_u_def:
  st_f_disjoint_u = ALL_DISTINCT
End

(* after type uN *)
(* Dynamic-width representations are natural numbers, with the width supplied
   by the enclosing IL signature or by a numeric argument. *)
Definition wasm_unsigned_def:
  wasm_unsigned (st_c_uN__mk_uuN x) = x
End

Definition wasm_wrap_int_def:
  wasm_wrap_int n x = st_c_uN__mk_uuN (Num (x % &(2 EXP n)))
End

Definition wasm_signed_def:
  wasm_signed n x = if 2 EXP (n - 1) <= x then &x - &(2 EXP n) else (&x : int)
End

(* after type fN *)
Definition wasm_float_format_def:
  wasm_float_format n =
    if n = (32:num) then (23:num,8:num) else if n = 64 then (52,11) else ARB
End

Definition wasm_float_sign_def:
  (wasm_float_sign (st_c_fN__POS m) = F) /\
  (wasm_float_sign (st_c_fN__NEG m) = T)
End

Definition wasm_float_mag_def:
  (wasm_float_mag (st_c_fN__POS m) = m) /\
  (wasm_float_mag (st_c_fN__NEG m) = m)
End

Definition wasm_float_make_def:
  wasm_float_make s m = if s then st_c_fN__NEG m else st_c_fN__POS m
End

Definition wasm_float_encode_def:
  wasm_float_encode n x =
    let (m,e) = wasm_float_format n in
    let bias = 2 EXP (e - 1) - 1 in
    let hi = 2 EXP e - 1 in
    (if wasm_float_sign x then 2 EXP (n - 1) else 0) +
    (case wasm_float_mag x of
       st_c_fNmag__NORM p exp => Num (exp + &bias) * 2 EXP m + p
     | st_c_fNmag__SUBNORM p => p
     | st_c_fNmag__INF => hi * 2 EXP m
     | st_c_fNmag__NAN p => hi * 2 EXP m + p)
End

Definition wasm_float_decode_def:
  wasm_float_decode n bits =
    let (m,e) = wasm_float_format n in
    let p = bits MOD (2 EXP m) in
    let exp = (bits DIV (2 EXP m)) MOD (2 EXP e) in
    wasm_float_make (BIT (n - 1) bits)
      (if exp = 0 then st_c_fNmag__SUBNORM p
       else if exp = 2 EXP e - 1 then if p = 0 then st_c_fNmag__INF else st_c_fNmag__NAN p
       else st_c_fNmag__NORM p (&exp - &(2 EXP (e - 1) - 1)))
End

Definition wasm_float_nan_def:
  wasm_float_nan x <=> ?p. wasm_float_mag x = st_c_fNmag__NAN p
End

Definition wasm_nan_bit_def:
  wasm_nan_bit n = 2 EXP (FST (wasm_float_format n) - 1)
End

Definition wasm_noncanonical_nan_def:
  wasm_noncanonical_nan n x <=>
    ?p. wasm_float_mag x = st_c_fNmag__NAN p /\ p <> wasm_nan_bit n
End

Definition wasm_canonical_nans_def:
  wasm_canonical_nans h = [st_c_fN__POS (st_c_fNmag__NAN h); st_c_fN__NEG (st_c_fNmag__NAN h)]
End

Definition wasm_arithmetic_nans_def:
  wasm_arithmetic_nans h =
    GENLIST (\k. st_c_fN__POS (st_c_fNmag__NAN (h + k))) h ++
    GENLIST (\k. st_c_fN__NEG (st_c_fNmag__NAN (h + k))) h
End

Theorem wasm_canonical_nans_mem[simp]:
  MEM x (wasm_canonical_nans h) <=>
    x = st_c_fN__POS (st_c_fNmag__NAN h) \/ x = st_c_fN__NEG (st_c_fNmag__NAN h)
Proof
  simp[wasm_canonical_nans_def]
QED

Theorem wasm_arithmetic_nans_mem:
  MEM x (wasm_arithmetic_nans h) <=>
    ?p. h <= p /\ p < h + h /\ (x = st_c_fN__POS (st_c_fNmag__NAN p) \/ x = st_c_fN__NEG (st_c_fNmag__NAN p))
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
  wasm_bytes n x = GENLIST (\i. st_c_byte__mk_ubyte ((x DIV 2 EXP (8 * i)) MOD 256)) (n DIV 8)
End

Definition wasm_unbytes_def:
  (wasm_unbytes [] = 0) /\
  (wasm_unbytes (st_c_byte__mk_ubyte b :: bs) = b + 256 * wasm_unbytes bs)
End

(* after type bit *)
Definition wasm_bits_def:
  wasm_bits n x = GENLIST (\i. st_c_bit__mk_ubit (if BIT (n - 1 - i) x then 1 else 0)) n
End

Definition wasm_unbits_def:
  wasm_unbits bs = FOLDL (\x b. case b of st_c_bit__mk_ubit d => 2 * x + d) 0 bs
End

(* after type sx *)
Definition wasm_int_value_def:
  (wasm_int_value n st_c_sx__U x = (&x : int)) /\
  (wasm_int_value n st_c_sx__S x = wasm_signed n x)
End

Definition wasm_int_bounds_def:
  (wasm_int_bounds n st_c_sx__U = ((0, &(2 EXP n) - 1) : int # int)) /\
  (wasm_int_bounds n st_c_sx__S = ((-&(2 EXP (n - 1)), &(2 EXP (n - 1)) - 1) : int # int))
End

Definition wasm_saturate_def:
  wasm_saturate n sx x =
    let (lo,hi) = wasm_int_bounds n sx in
    wasm_wrap_int n (if x < lo then lo else if hi < x then hi else x)
End

(* after type num_ *)
Definition wasm_num_bits_def:
  (wasm_num_bits (st_c_num_u__mk_unum_u_u0 i x) = wasm_unsigned x) /\
  (wasm_num_bits (st_c_num_u__mk_unum_u_u1 st_c_Fnn__F32 x) = wasm_float_encode 32 x) /\
  (wasm_num_bits (st_c_num_u__mk_unum_u_u1 st_c_Fnn__F64 x) = wasm_float_encode 64 x)
End

Definition wasm_num_of_bits_def:
  (wasm_num_of_bits st_c_numtype__I32 x = st_c_num_u__mk_unum_u_u0 st_c_Inn__I32 (st_c_uN__mk_uuN x)) /\
  (wasm_num_of_bits st_c_numtype__I64 x = st_c_num_u__mk_unum_u_u0 st_c_Inn__I64 (st_c_uN__mk_uuN x)) /\
  (wasm_num_of_bits st_c_numtype__F32 x = st_c_num_u__mk_unum_u_u1 st_c_Fnn__F32 (wasm_float_decode 32 x)) /\
  (wasm_num_of_bits st_c_numtype__F64 x = st_c_num_u__mk_unum_u_u1 st_c_Fnn__F64 (wasm_float_decode 64 x))
End

Definition wasm_num_width_def:
  (wasm_num_width st_c_numtype__I32 = (32:num)) /\
  (wasm_num_width st_c_numtype__I64 = (64:num)) /\
  (wasm_num_width st_c_numtype__F32 = (32:num)) /\
  (wasm_num_width st_c_numtype__F64 = (64:num))
End

(* after type lane_ *)
Definition wasm_lane_bits_def:
  (wasm_lane_bits (st_c_lane_u__mk_ulane_u_u0 i x) = wasm_unsigned x) /\
  (wasm_lane_bits (st_c_lane_u__mk_ulane_u_u1 st_c_Fnn__F32 x) = wasm_float_encode 32 x) /\
  (wasm_lane_bits (st_c_lane_u__mk_ulane_u_u1 st_c_Fnn__F64 x) = wasm_float_encode 64 x)
End

Definition wasm_lane_of_bits_def:
  (wasm_lane_of_bits st_c_lanetype__I8 x = st_c_lane_u__mk_ulane_u_u0 st_c_Jnn__I8 (st_c_uN__mk_uuN x)) /\
  (wasm_lane_of_bits st_c_lanetype__I16 x = st_c_lane_u__mk_ulane_u_u0 st_c_Jnn__I16 (st_c_uN__mk_uuN x)) /\
  (wasm_lane_of_bits st_c_lanetype__I32 x = st_c_lane_u__mk_ulane_u_u0 st_c_Jnn__I32 (st_c_uN__mk_uuN x)) /\
  (wasm_lane_of_bits st_c_lanetype__I64 x = st_c_lane_u__mk_ulane_u_u0 st_c_Jnn__I64 (st_c_uN__mk_uuN x)) /\
  (wasm_lane_of_bits st_c_lanetype__F32 x = st_c_lane_u__mk_ulane_u_u1 st_c_Fnn__F32 (wasm_float_decode 32 x)) /\
  (wasm_lane_of_bits st_c_lanetype__F64 x = st_c_lane_u__mk_ulane_u_u1 st_c_Fnn__F64 (wasm_float_decode 64 x))
End

(* bind def s33_to_u32 *)
Definition st_f_s33_uto_uu32_def:
  st_f_s33_uto_uu32 (st_c_sN__mk_usN x) = wasm_wrap_int 32 x
End

(* bind def truncz *)
Definition st_f_truncz_def:
  st_f_truncz = st_trunc_rat
End

(* bind def wrap__ *)
Definition st_f_wrap_u_u_def:
  st_f_wrap_u_u m n x = st_c_uN__mk_uuN (wasm_unsigned x MOD (2 EXP n))
End

(* bind def extend__ *)
Definition st_f_extend_u_u_def:
  st_f_extend_u_u m n sx x = wasm_wrap_int n (wasm_int_value m sx (wasm_unsigned x))
End

(* bind def narrow__ *)
Definition st_f_narrow_u_u_def:
  st_f_narrow_u_u m n sx x = wasm_saturate n sx (wasm_signed m (wasm_unsigned x))
End

(* bind def iand_ *)
Definition st_f_iand_u_def:
  st_f_iand_u n (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    st_c_uN__mk_uuN (BITWISE n ($/\) x y)
End

(* bind def iandnot_ *)
Definition st_f_iandnot_u_def:
  st_f_iandnot_u n (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    st_c_uN__mk_uuN (BITWISE n (\a b. a /\ ~b) x y)
End

(* bind def ior_ *)
Definition st_f_ior_u_def:
  st_f_ior_u n (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    st_c_uN__mk_uuN (BITWISE n ($\/) x y)
End

(* bind def ixor_ *)
Definition st_f_ixor_u_def:
  st_f_ixor_u n (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    st_c_uN__mk_uuN (BITWISE n ($<>) x y)
End

(* bind def ishl_ *)
Definition st_f_ishl_u_def:
  st_f_ishl_u n (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    st_c_uN__mk_uuN (x * 2 EXP (y MOD n) MOD (2 EXP n))
End

(* bind def irotl_ *)
Definition st_f_irotl_u_def:
  st_f_irotl_u n (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    st_c_uN__mk_uuN (let k = y MOD n in
      (x * 2 EXP k) MOD (2 EXP n) + x DIV (2 EXP (n - k)))
End

(* bind def irotr_ *)
Definition st_f_irotr_u_def:
  st_f_irotr_u n (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    st_c_uN__mk_uuN (let k = y MOD n in
      x DIV (2 EXP k) + (x MOD (2 EXP k)) * 2 EXP (n - k))
End

(* bind def ishr_ *)
Definition st_f_ishr_u_def:
  st_f_ishr_u n sx (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    wasm_wrap_int n (wasm_int_value n sx x / &(2 EXP (y MOD n)))
End

(* bind def inot_ *)
Definition st_f_inot_u_def:
  st_f_inot_u n (st_c_uN__mk_uuN x) = st_c_uN__mk_uuN (2 EXP n - 1 - x)
End

(* bind def irev_ *)
Definition st_f_irev_u_def:
  st_f_irev_u n (st_c_uN__mk_uuN x) = st_c_uN__mk_uuN (BIT_REVERSE n x)
End

(* bind def iclz_ *)
Definition st_f_iclz_u_def:
  st_f_iclz_u n (st_c_uN__mk_uuN x) = st_c_uN__mk_uuN (LEAST i. i = n \/ BIT (n - 1 - i) x)
End

(* bind def ictz_ *)
Definition st_f_ictz_u_def:
  st_f_ictz_u n (st_c_uN__mk_uuN x) = st_c_uN__mk_uuN (LEAST i. i = n \/ BIT i x)
End

(* bind def ipopcnt_ *)
Definition st_f_ipopcnt_u_def:
  st_f_ipopcnt_u n (st_c_uN__mk_uuN x) = st_c_uN__mk_uuN (LENGTH (FILTER (\i. BIT i x) (GENLIST I n)))
End

(* bind def ibitselect_ *)
Definition st_f_ibitselect_u_def:
  st_f_ibitselect_u n (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) (st_c_uN__mk_uuN mask) =
    st_c_uN__mk_uuN (BITWISE n ($/\) x mask + BITWISE n (\a b. a /\ ~b) y mask)
End

(* bind def iavgr_ *)
Definition st_f_iavgr_u_def:
  st_f_iavgr_u n sx (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    wasm_wrap_int n ((wasm_int_value n sx x + wasm_int_value n sx y + 1) / 2)
End

(* bind def iq15mulr_sat_ *)
Definition st_f_iq15mulr_usat_u_def:
  st_f_iq15mulr_usat_u n sx (st_c_uN__mk_uuN x) (st_c_uN__mk_uuN y) =
    wasm_saturate n sx ((wasm_signed n x * wasm_signed n y + 16384) / 32768)
End

(* bind def ibits_ *)
Definition st_f_ibits_u_def:
  st_f_ibits_u n x = wasm_bits n (wasm_unsigned x)
End

(* bind def fbits_ *)
Definition st_f_fbits_u_def:
  st_f_fbits_u n x = wasm_bits n (wasm_float_encode n x)
End

(* bind def ibytes_ *)
Definition st_f_ibytes_u_def:
  st_f_ibytes_u n x = wasm_bytes n (wasm_unsigned x)
End

(* bind def fbytes_ *)
Definition st_f_fbytes_u_def:
  st_f_fbytes_u n x = wasm_bytes n (wasm_float_encode n x)
End

(* bind def nbytes_ *)
Definition st_f_nbytes_u_def:
  st_f_nbytes_u t x = wasm_bytes (wasm_num_width t) (wasm_num_bits x)
End

(* bind def vbytes_ *)
Definition st_f_vbytes_u_def:
  st_f_vbytes_u st_c_vectype__V128 x = wasm_bytes 128 (wasm_unsigned x)
End

(* bind def inv_ibits_ *)
Definition st_f_inv_uibits_u_def:
  st_f_inv_uibits_u n bs = st_c_uN__mk_uuN (wasm_unbits bs MOD (2 EXP n))
End

(* bind def inv_fbits_ *)
Definition st_f_inv_ufbits_u_def:
  st_f_inv_ufbits_u n bs = wasm_float_decode n (wasm_unbits bs)
End

(* bind def inv_ibytes_ *)
Definition st_f_inv_uibytes_u_def:
  st_f_inv_uibytes_u n bs = st_c_uN__mk_uuN (wasm_unbytes bs MOD (2 EXP n))
End

(* bind def inv_fbytes_ *)
Definition st_f_inv_ufbytes_u_def:
  st_f_inv_ufbytes_u n bs = wasm_float_decode n (wasm_unbytes bs)
End

(* bind def inv_nbytes_ *)
Definition st_f_inv_unbytes_u_def:
  st_f_inv_unbytes_u t bs = wasm_num_of_bits t (wasm_unbytes bs)
End

(* bind def inv_vbytes_ *)
Definition st_f_inv_uvbytes_u_def:
  st_f_inv_uvbytes_u st_c_vectype__V128 bs = st_c_uN__mk_uuN (wasm_unbytes bs MOD (2 EXP 128))
End

(* bind def reinterpret__ *)
Definition st_f_reinterpret_u_u_def:
  st_f_reinterpret_u_u src dst x = wasm_num_of_bits dst (wasm_num_bits x)
End

(* bind def fadd_ *)
Definition st_f_fadd_u_def:
  st_f_fadd_u =
    wasm_float_binary (\x y. SND (float_add roundTiesToEven x y))
                      (\x y. SND (float_add roundTiesToEven x y))
End

(* bind def fsub_ *)
Definition st_f_fsub_u_def:
  st_f_fsub_u =
    wasm_float_binary (\x y. SND (float_sub roundTiesToEven x y))
                      (\x y. SND (float_sub roundTiesToEven x y))
End

(* bind def fmul_ *)
Definition st_f_fmul_u_def:
  st_f_fmul_u =
    wasm_float_binary (\x y. SND (float_mul roundTiesToEven x y))
                      (\x y. SND (float_mul roundTiesToEven x y))
End

(* bind def fdiv_ *)
Definition st_f_fdiv_u_def:
  st_f_fdiv_u =
    wasm_float_binary (\x y. SND (float_div roundTiesToEven x y))
                      (\x y. SND (float_div roundTiesToEven x y))
End

(* bind def fabs_ *)
Definition st_f_fabs_u_def:
  st_f_fabs_u n x = [st_c_fN__POS (wasm_float_mag x)]
End

(* bind def fneg_ *)
Definition st_f_fneg_u_def:
  st_f_fneg_u n x = [wasm_float_make (~wasm_float_sign x) (wasm_float_mag x)]
End

(* bind def fcopysign_ *)
Definition st_f_fcopysign_u_def:
  st_f_fcopysign_u n x y = [wasm_float_make (wasm_float_sign y) (wasm_float_mag x)]
End

(* bind def fmin_ *)
Definition st_f_fmin_u_def:
  st_f_fmin_u = wasm_float_extremum T
End

(* bind def fmax_ *)
Definition st_f_fmax_u_def:
  st_f_fmax_u = wasm_float_extremum F
End

(* bind def fpmin_ *)
Definition st_f_fpmin_u_def:
  st_f_fpmin_u n x y = [if wasm_float_lt n y x then y else x]
End

(* bind def fpmax_ *)
Definition st_f_fpmax_u_def:
  st_f_fpmax_u n x y = [if wasm_float_lt n x y then y else x]
End

(* bind def fsqrt_ *)
Definition st_f_fsqrt_u_def:
  st_f_fsqrt_u =
    wasm_float_unary (\x. SND (float_sqrt roundTiesToEven x))
                     (\x. SND (float_sqrt roundTiesToEven x))
End

(* bind def fceil_ *)
Definition st_f_fceil_u_def:
  st_f_fceil_u =
    wasm_float_unary (float_round_to_integral roundTowardPositive) (float_round_to_integral roundTowardPositive)
End

(* bind def ffloor_ *)
Definition st_f_ffloor_u_def:
  st_f_ffloor_u =
    wasm_float_unary (float_round_to_integral roundTowardNegative) (float_round_to_integral roundTowardNegative)
End

(* bind def fnearest_ *)
Definition st_f_fnearest_u_def:
  st_f_fnearest_u =
    wasm_float_unary (float_round_to_integral roundTiesToEven) (float_round_to_integral roundTiesToEven)
End

(* bind def ftrunc_ *)
Definition st_f_ftrunc_u_def:
  st_f_ftrunc_u =
    wasm_float_unary (float_round_to_integral roundTowardZero) (float_round_to_integral roundTowardZero)
End

(* bind def feq_ *)
Definition st_f_feq_u_def:
  st_f_feq_u n x y = st_c_uN__mk_uuN (if wasm_float_pred float_equal float_equal n x y then 1 else 0)
End

(* bind def fne_ *)
Definition st_f_fne_u_def:
  st_f_fne_u n x y = st_c_uN__mk_uuN (if wasm_float_pred (\a b. ~float_equal a b) (\a b. ~float_equal a b) n x y then 1 else 0)
End

(* bind def flt_ *)
Definition st_f_flt_u_def:
  st_f_flt_u n x y = st_c_uN__mk_uuN (if wasm_float_pred float_less_than float_less_than n x y then 1 else 0)
End

(* bind def fle_ *)
Definition st_f_fle_u_def:
  st_f_fle_u n x y = st_c_uN__mk_uuN (if wasm_float_pred float_less_equal float_less_equal n x y then 1 else 0)
End

(* bind def fgt_ *)
Definition st_f_fgt_u_def:
  st_f_fgt_u n x y = st_c_uN__mk_uuN (if wasm_float_pred float_greater_than float_greater_than n x y then 1 else 0)
End

(* bind def fge_ *)
Definition st_f_fge_u_def:
  st_f_fge_u n x y = st_c_uN__mk_uuN (if wasm_float_pred float_greater_equal float_greater_equal n x y then 1 else 0)
End

(* bind def trunc__ *)
Definition st_f_trunc_u_u_def:
  st_f_trunc_u_u m n sx x =
    let (lo,hi) = wasm_int_bounds n sx in
    case wasm_float_trunc m x of
      NONE => NONE
    | SOME i => if lo <= i /\ i <= hi then SOME (wasm_wrap_int n i) else NONE
End

(* bind def trunc_sat__ *)
Definition st_f_trunc_usat_u_u_def:
  st_f_trunc_usat_u_u m n sx x =
    SOME (case wasm_float_trunc m x of
      SOME i => wasm_saturate n sx i
    | NONE =>
        let (lo,hi) = wasm_int_bounds n sx in
        wasm_wrap_int n (if wasm_float_nan x then 0 else if wasm_float_sign x then lo else hi))
End

(* bind def convert__ *)
Definition st_f_convert_u_u_def:
  st_f_convert_u_u m n sx x = wasm_float_from_int n (wasm_int_value m sx (wasm_unsigned x))
End

(* bind def demote__ *)
Definition st_f_demote_u_u_def:
  st_f_demote_u_u m n x =
    if m <> (64:num) \/ n <> (32:num) then ARB else
    wasm_float_results 64 32 [x]
      (wasm_float_decode 32 (w2n (fp64_to_fp32 roundTiesToEven (n2w (wasm_float_encode 64 x)))))
End

(* bind def promote__ *)
Definition st_f_promote_u_u_def:
  st_f_promote_u_u m n x =
    if m <> (32:num) \/ n <> (64:num) then ARB else
    wasm_float_results 32 64 [x]
      (wasm_float_decode 64 (w2n (fp32_to_fp64 (n2w (wasm_float_encode 32 x)))))
End

(* bind def lanes_ *)
Definition st_f_lanes_u_def:
  st_f_lanes_u (st_c_shape__X t (st_c_dim__mk_udim count)) x =
    let w = st_f_lsize t in
    GENLIST (\i. wasm_lane_of_bits t ((wasm_unsigned x DIV (2 EXP (w * i))) MOD (2 EXP w))) count
End

(* bind def inv_lanes_ *)
Definition st_f_inv_ulanes_u_def:
  st_f_inv_ulanes_u (st_c_shape__X t (st_c_dim__mk_udim count)) xs =
    let w = st_f_lsize t in
    st_c_uN__mk_uuN (FOLDR (\x bits. wasm_lane_bits x + 2 EXP w * bits) 0 xs MOD (2 EXP (w * count)))
End
