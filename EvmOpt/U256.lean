import EvmOpt.Instr

namespace EvmSemantics.UInt256

theorem ext_toNat {a b : UInt256} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; simp only [UInt256.toNat] at h; congr; exact Fin.ext h

theorem toNat_lt (a : UInt256) : a.toNat < size := a.val.isLt

theorem size_eq : size = 2 ^ 256 := rfl

@[simp] theorem toNat_mk0 : (⟨0⟩ : UInt256).toNat = 0 := rfl

theorem toNat_ofNat' (n : Nat) : (ofNat n).toNat = n % size := rfl

theorem toNat_ofNat_small {n : Nat} (h : n < size) : (ofNat n).toNat = n := by
  rw [toNat_ofNat']; exact Nat.mod_eq_of_lt h

@[simp] theorem toNat_ofNat_zero : (ofNat 0).toNat = 0 := rfl
@[simp] theorem toNat_ofNat_one : (ofNat 1).toNat = 1 := rfl

theorem toNat_add' (a b : UInt256) : (a + b).toNat = (a.toNat + b.toNat) % size := rfl
theorem toNat_sub' (a b : UInt256) : (a - b).toNat = (size - b.toNat + a.toNat) % size := rfl
theorem toNat_mul' (a b : UInt256) : (a * b).toNat = (a.toNat * b.toNat) % size := rfl
theorem toNat_land (a b : UInt256) : (land a b).toNat = (a.toNat &&& b.toNat) % size := rfl
theorem toNat_lor (a b : UInt256) : (lor a b).toNat = (a.toNat ||| b.toNat) % size := rfl
theorem toNat_xor (a b : UInt256) : (xor a b).toNat = (a.toNat ^^^ b.toNat) % size := rfl

theorem add_zero_of {a b : UInt256} (h : b.toNat = 0) : a + b = a := by
  apply ext_toNat; rw [toNat_add', h, Nat.add_zero, Nat.mod_eq_of_lt (toNat_lt a)]

theorem add_comm' (a b : UInt256) : a + b = b + a := by
  apply ext_toNat; rw [toNat_add', toNat_add', Nat.add_comm]

theorem sub_zero_of {a b : UInt256} (h : b.toNat = 0) : a - b = a := by
  apply ext_toNat
  rw [toNat_sub', h, Nat.sub_zero, Nat.add_comm, Nat.add_mod_right,
    Nat.mod_eq_of_lt (toNat_lt a)]

theorem sub_self' (a : UInt256) : a - a = ⟨0⟩ := by
  apply ext_toNat
  have := toNat_lt a
  rw [toNat_sub', toNat_mk0, Nat.sub_add_cancel (by omega), Nat.mod_self]

theorem mul_one_of {a b : UInt256} (h : b.toNat = 1) : a * b = a := by
  apply ext_toNat; rw [toNat_mul', h, Nat.mul_one, Nat.mod_eq_of_lt (toNat_lt a)]

theorem mul_zero_of {a b : UInt256} (h : b.toNat = 0) : a * b = ⟨0⟩ := by
  apply ext_toNat; rw [toNat_mul', h, Nat.mul_zero, Nat.zero_mod]; rfl

theorem mul_comm' (a b : UInt256) : a * b = b * a := by
  apply ext_toNat; rw [toNat_mul', toNat_mul', Nat.mul_comm]

theorem div_one_of {a b : UInt256} (h : b.toNat = 1) : a / b = a := by
  show div a b = a
  unfold div
  have h' : b.val.val = 1 := h
  rw [if_neg (by omega)]
  apply ext_toNat
  show (a.val / b.val).val = a.toNat
  rw [Fin.div_val, h']; exact Nat.div_one _

theorem mod_self' (a : UInt256) : a % a = ⟨0⟩ := by
  show mod a a = _
  unfold mod
  split
  · rfl
  · apply ext_toNat; show (a.val % a.val).val = 0; rw [Fin.mod_val, Nat.mod_self]

theorem mod_one_of {a b : UInt256} (h : b.toNat = 1) : a % b = ⟨0⟩ := by
  show mod a b = _
  unfold mod
  have h' : b.val.val = 1 := h
  rw [if_neg (by omega)]
  apply ext_toNat; show (a.val % b.val).val = 0; rw [Fin.mod_val, h', Nat.mod_one]

theorem mod_zero_of {a b : UInt256} (h : b.toNat = 0) : a % b = ⟨0⟩ := by
  show mod a b = _
  unfold mod
  have h' : b.val.val = 0 := h
  rw [if_pos h']

theorem land_self' (a : UInt256) : land a a = a := by
  apply ext_toNat; rw [toNat_land, Nat.and_self, Nat.mod_eq_of_lt (toNat_lt a)]

theorem land_zero_of {a b : UInt256} (h : b.toNat = 0) : land a b = ⟨0⟩ := by
  apply ext_toNat; rw [toNat_land, h, Nat.and_zero, Nat.zero_mod]; rfl

theorem land_max_of {a b : UInt256} (h : b.toNat = size - 1) : land a b = a := by
  apply ext_toNat
  rw [toNat_land, h, size_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (toNat_lt a)

theorem land_comm' (a b : UInt256) : land a b = land b a := by
  apply ext_toNat; rw [toNat_land, toNat_land, Nat.and_comm]

theorem lor_self' (a : UInt256) : lor a a = a := by
  apply ext_toNat; rw [toNat_lor, Nat.or_self, Nat.mod_eq_of_lt (toNat_lt a)]

theorem lor_zero_of {a b : UInt256} (h : b.toNat = 0) : lor a b = a := by
  apply ext_toNat; rw [toNat_lor, h, Nat.or_zero, Nat.mod_eq_of_lt (toNat_lt a)]

theorem lor_comm' (a b : UInt256) : lor a b = lor b a := by
  apply ext_toNat; rw [toNat_lor, toNat_lor, Nat.or_comm]

theorem xor_self' (a : UInt256) : xor a a = ⟨0⟩ := by
  apply ext_toNat; rw [toNat_xor, Nat.xor_self, Nat.zero_mod]; rfl

theorem xor_zero_of {a b : UInt256} (h : b.toNat = 0) : xor a b = a := by
  apply ext_toNat; rw [toNat_xor, h, Nat.xor_zero, Nat.mod_eq_of_lt (toNat_lt a)]

theorem xor_comm' (a b : UInt256) : xor a b = xor b a := by
  apply ext_toNat; rw [toNat_xor, toNat_xor, Nat.xor_comm]

theorem eq_self' (a : UInt256) : eq a a = ofNat 1 := by simp [eq]

theorem eq_comm' (a b : UInt256) : eq a b = eq b a := by
  unfold eq; by_cases h : a.toNat = b.toNat <;> simp [h, Eq.comm]

theorem lt_zero_of {a b : UInt256} (h : b.toNat = 0) : lt a b = ofNat 0 := by
  simp [lt, h]

theorem lt_self' (a : UInt256) : lt a a = ofNat 0 := by simp [lt]

theorem slt_self' (a : UInt256) : slt a a = ofNat 0 := by simp [slt]

theorem lnot_lnot (a : UInt256) : lnot (lnot a) = a := by
  apply ext_toNat
  have := toNat_lt a
  unfold lnot
  rw [toNat_ofNat_small (by omega), toNat_ofNat_small (by omega)]
  omega

theorem shiftLeft_zero_shift {v sh : UInt256} (h : sh.toNat = 0) : shiftLeft v sh = v := by
  unfold shiftLeft
  rw [h, if_neg (by omega), Nat.shiftLeft_zero, Nat.mod_eq_of_lt (toNat_lt v)]
  exact ext_toNat (toNat_ofNat_small (toNat_lt v))

theorem shiftLeft_zero_val {v sh : UInt256} (h : v.toNat = 0) : shiftLeft v sh = ⟨0⟩ := by
  unfold shiftLeft
  split
  · rfl
  · rw [h, Nat.zero_shiftLeft]; rfl

theorem shiftRight_zero_shift {v sh : UInt256} (h : sh.toNat = 0) : shiftRight v sh = v := by
  unfold shiftRight
  rw [h, if_neg (by omega)]
  apply ext_toNat
  show (v.val >>> sh.val).val = v.toNat
  rw [Fin.shiftRight_val]
  have h' : sh.val.val = 0 := h
  rw [h', Nat.shiftRight_zero]; rfl

theorem shiftRight_zero_val {v sh : UInt256} (h : v.toNat = 0) : shiftRight v sh = ⟨0⟩ := by
  unfold shiftRight
  split
  · rfl
  · apply ext_toNat
    show (v.val >>> sh.val).val = 0
    rw [Fin.shiftRight_val]
    have h' : v.val.val = 0 := h
    rw [h', Nat.zero_shiftRight]

theorem eq_zero_left {a b : UInt256} (h : a.toNat = 0) : eq a b = isZero b := by
  unfold eq isZero; rw [h]; by_cases hb : b.toNat = 0 <;> simp [hb] <;> omega

theorem lt_one_right {a b : UInt256} (h : b.toNat = 1) : lt a b = isZero a := by
  unfold lt isZero; rw [h]; by_cases ha : a.toNat = 0 <;> simp [ha] <;> omega

theorem toNat_lor_exact (a b : UInt256) : (lor a b).toNat = a.toNat ||| b.toNat := by
  rw [toNat_lor]; apply Nat.mod_eq_of_lt
  have ha := toNat_lt a; have hb := toNat_lt b; rw [size_eq] at ha hb ⊢
  exact Nat.or_lt_two_pow ha hb

theorem toNat_land_exact (a b : UInt256) : (land a b).toNat = a.toNat &&& b.toNat := by
  rw [toNat_land]; apply Nat.mod_eq_of_lt
  have hb := toNat_lt b; rw [size_eq] at hb ⊢
  exact Nat.and_lt_two_pow _ hb

theorem toNat_xor_exact (a b : UInt256) : (xor a b).toNat = a.toNat ^^^ b.toNat := by
  rw [toNat_xor]; apply Nat.mod_eq_of_lt
  have ha := toNat_lt a; have hb := toNat_lt b; rw [size_eq] at ha hb ⊢
  exact Nat.xor_lt_two_pow ha hb

local macro "bits" x:term:max y:term:max : tactic => `(tactic| (
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases ($x).testBit i <;> cases ($y).testBit i <;> rfl))

theorem lor_absorb_left (x y : UInt256) : lor (lor x y) x = lor x y := by
  apply ext_toNat; simp only [toNat_lor_exact]; bits x.toNat y.toNat
theorem lor_absorb_right (x y : UInt256) : lor (lor x y) y = lor x y := by
  apply ext_toNat; simp only [toNat_lor_exact]; bits x.toNat y.toNat
theorem land_absorb_left (x y : UInt256) : land (land x y) x = land x y := by
  apply ext_toNat; simp only [toNat_land_exact]; bits x.toNat y.toNat
theorem land_absorb_right (x y : UInt256) : land (land x y) y = land x y := by
  apply ext_toNat; simp only [toNat_land_exact]; bits x.toNat y.toNat
theorem xor_cancel_left (x y : UInt256) : xor (xor x y) x = y := by
  apply ext_toNat; simp only [toNat_xor_exact]; bits x.toNat y.toNat
theorem xor_cancel_right (x y : UInt256) : xor (xor x y) y = x := by
  apply ext_toNat; simp only [toNat_xor_exact]; bits x.toNat y.toNat
theorem lor_land_absorb_left (x y : UInt256) : lor x (land x y) = x := by
  apply ext_toNat; simp only [toNat_lor_exact, toNat_land_exact]; bits x.toNat y.toNat
theorem lor_land_absorb_right (x y : UInt256) : lor y (land x y) = y := by
  apply ext_toNat; simp only [toNat_lor_exact, toNat_land_exact]; bits x.toNat y.toNat
theorem land_lor_absorb_left (x y : UInt256) : land x (lor x y) = x := by
  apply ext_toNat; simp only [toNat_lor_exact, toNat_land_exact]; bits x.toNat y.toNat
theorem land_lor_absorb_right (x y : UInt256) : land y (lor x y) = y := by
  apply ext_toNat; simp only [toNat_lor_exact, toNat_land_exact]; bits x.toNat y.toNat

theorem land_absorb_in_left (x y : UInt256) : land x (land x y) = land x y := by
  apply ext_toNat; simp only [toNat_land_exact]; bits x.toNat y.toNat
theorem land_absorb_in_right (x y : UInt256) : land y (land x y) = land x y := by
  apply ext_toNat; simp only [toNat_land_exact]; bits x.toNat y.toNat
theorem land_lor_absorb_in_left (x y : UInt256) : land (lor x y) x = x := by
  apply ext_toNat; simp only [toNat_lor_exact, toNat_land_exact]; bits x.toNat y.toNat
theorem land_lor_absorb_in_right (x y : UInt256) : land (lor x y) y = y := by
  apply ext_toNat; simp only [toNat_lor_exact, toNat_land_exact]; bits x.toNat y.toNat
theorem lor_absorb_in_left (x y : UInt256) : lor x (lor x y) = lor x y := by
  apply ext_toNat; simp only [toNat_lor_exact]; bits x.toNat y.toNat
theorem lor_absorb_in_right (x y : UInt256) : lor y (lor x y) = lor x y := by
  apply ext_toNat; simp only [toNat_lor_exact]; bits x.toNat y.toNat
theorem lor_land_absorb_in_left (x y : UInt256) : lor (land x y) x = x := by
  apply ext_toNat; simp only [toNat_lor_exact, toNat_land_exact]; bits x.toNat y.toNat
theorem lor_land_absorb_in_right (x y : UInt256) : lor (land x y) y = y := by
  apply ext_toNat; simp only [toNat_lor_exact, toNat_land_exact]; bits x.toNat y.toNat

theorem toNat_addr_lt (a : AccountAddress) : (AccountAddress.toUInt256 a).toNat < 2 ^ 160 := by
  have := a.isLt
  unfold AccountAddress.toUInt256
  rw [toNat_ofNat_small (by unfold AccountAddress.size at this; rw [size_eq]; omega)]
  exact this

theorem land_mask_of_lt {a b : UInt256} (ha : a.toNat < 2 ^ 160) (hb : b.toNat = 2 ^ 160 - 1) :
    land a b = a := by
  apply ext_toNat
  rw [toNat_land_exact, hb, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

theorem nat_xor_eq_zero {x y : Nat} (h : x ^^^ y = 0) : x = y := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (Nat.testBit · i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

theorem isZero_xor (x y : UInt256) : isZero (xor x y) = eq x y := by
  unfold isZero eq
  rw [toNat_xor_exact]
  by_cases h : x.toNat = y.toNat
  · rw [h, Nat.xor_self]; simp
  · have : x.toNat ^^^ y.toNat ≠ 0 := fun h' => h (nat_xor_eq_zero h')
    simp [this, h]

theorem isZero_sub (x y : UInt256) : isZero (x - y) = eq x y := by
  unfold isZero eq
  rw [toNat_sub']
  have hx := toNat_lt x; have hy := toNat_lt y
  by_cases h : y.toNat ≤ x.toNat
  · rw [show size - y.toNat + x.toNat = (x.toNat - y.toNat) + size by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    by_cases h' : x.toNat = y.toNat <;> simp [h'] <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    have : x.toNat ≠ y.toNat := by omega
    simp [this]; omega

/-- Results of comparisons are 0 or 1. -/
def IsBool (a : UInt256) : Prop := a.toNat ≤ 1

theorem isBool_ofNat01 (c : Prop) [Decidable c] : IsBool (if c then ofNat 1 else ofNat 0) := by
  unfold IsBool; split <;> simp

theorem isZero_isZero_of_bool {a : UInt256} (h : IsBool a) : isZero (isZero a) = a := by
  unfold IsBool at h
  apply ext_toNat
  unfold isZero
  by_cases h0 : a.toNat = 0 <;> simp [h0] <;> omega

theorem eq_one_of_bool {a b : UInt256} (ha : a.toNat = 1) (hb : IsBool b) : eq a b = b := by
  unfold IsBool at hb
  apply ext_toNat
  unfold eq
  rw [ha]
  by_cases h1 : 1 = b.toNat
  · rw [if_pos h1]; exact (toNat_ofNat_one).trans h1
  · rw [if_neg h1, toNat_ofNat_zero]; omega

theorem isZero_lt_zero_left {z x : UInt256} (h : z.toNat = 0) : isZero (lt z x) = isZero x := by
  unfold isZero lt
  rw [h]
  by_cases hx : x.toNat = 0
  · simp [hx]
  · have : 0 < x.toNat := by omega
    simp [this, hx]

theorem mul_shl_one {x y one : UInt256} (h : one.toNat = 1) :
    x * shiftLeft one y = shiftLeft x y := by
  unfold shiftLeft
  rw [h]
  split
  · exact mul_zero_of rfl
  · next hy =>
    apply ext_toNat
    have hp : 2 ^ y.toNat < size := by
      rw [size_eq]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [toNat_mul', toNat_ofNat', toNat_ofNat', Nat.one_shiftLeft, Nat.mod_mod,
      Nat.mod_eq_of_lt hp, Nat.shiftLeft_eq, Nat.mod_mod]

theorem div_shl_one {x y one : UInt256} (h : one.toNat = 1) :
    x / shiftLeft one y = shiftRight x y := by
  have hdiv : ∀ a b : UInt256, a / b = div a b := fun _ _ => rfl
  rw [hdiv]
  unfold shiftLeft shiftRight
  rw [h]
  split
  · unfold div; simp
  · next hy =>
    have hp : 2 ^ y.toNat < size := by
      rw [size_eq]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    unfold div
    have hv : (ofNat ((1 <<< y.toNat) % size)).val.val = 2 ^ y.toNat := by
      show (ofNat ((1 <<< y.toNat) % size)).toNat = _
      rw [toNat_ofNat', Nat.one_shiftLeft, Nat.mod_mod, Nat.mod_eq_of_lt hp]
    rw [if_neg (by rw [hv]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))]
    apply ext_toNat
    show (x.val / (ofNat ((1 <<< y.toNat) % size)).val).val = (x.val >>> y.val).val
    rw [Fin.div_val, Fin.shiftRight_val, hv, ← Nat.shiftRight_eq_div_pow]
    rfl

theorem eq_shl_one_of_pow {c : UInt256} {k : Nat} (h : c.toNat = 2 ^ k) (hk : k < 256) :
    c = shiftLeft (ofNat 1) (ofNat k) := by
  have hk' : (ofNat k).toNat = k := toNat_ofNat_small (by rw [size_eq]; exact Nat.lt_trans hk (by
      decide))
  apply ext_toNat
  unfold shiftLeft
  rw [hk', if_neg (by omega), toNat_ofNat_one]
  have hp : 2 ^ k < size := by rw [size_eq]; exact Nat.pow_lt_pow_right (by decide) hk
  rw [toNat_ofNat', Nat.one_shiftLeft, Nat.mod_mod, Nat.mod_eq_of_lt hp, h]

theorem pow_log_lt {n : Nat} (h : 2 ^ Nat.log2 n = n) (hn : n < size) : Nat.log2 n < 256 := by
  rw [size_eq, ← h] at hn
  exact (Nat.pow_lt_pow_iff_right (by decide)).1 hn

end EvmSemantics.UInt256

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

theorem UInt256.toNat_add (a b : UInt256) : (a + b).toNat = (a.toNat + b.toNat) % UInt256.size := by
  rfl

theorem UInt256.toNat_ofNat (n : Nat) : (UInt256.ofNat n).toNat = n % UInt256.size := by
  rfl

theorem pc_add_add (p : UInt256) (a b : Nat) :
    p + UInt256.ofNat a + UInt256.ofNat b = p + UInt256.ofNat (a + b) := by
  apply UInt256.ext_toNat
  simp only [UInt256.toNat_add, UInt256.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod,
    Nat.add_assoc]

theorem pc_add_zero (p : UInt256) : p + UInt256.ofNat 0 = p := by
  apply UInt256.ext_toNat
  simp only [UInt256.toNat_add, UInt256.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt p.val.isLt

theorem toNat_pc_add {p : UInt256} {k : Nat} (h : p.toNat + k < UInt256.size) :
    (p + UInt256.ofNat k).toNat = p.toNat + k := by
  simp only [UInt256.toNat_add, UInt256.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < UInt256.size), Nat.mod_eq_of_lt h]

end EvmOpt
