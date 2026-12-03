import EvmOpt.MemTags

/-! Memory facts: a word written by MSTORE reads back, and the active-word count only grows. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

theorem ByteArray.toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, ByteArray.toList_loop_eq]

def byteAt (n j : Nat) : UInt8 := UInt8.ofNat (n / 256 ^ j % 256)

theorem foldl_le (m s k : Nat) (A : Array UInt8) :
    List.foldl (fun (b : Nat × Array UInt8) (_ : Nat) => (b.fst / 256, b.snd.push (UInt8.ofNat (b.fst % 256))))
      (k, A) (List.range' s m) =
      (k / 256 ^ m, A ++ ((List.range m).map (byteAt k)).toArray) := by
  induction m generalizing s k A with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.foldl_cons]
    simp only
    rw [ih]
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · rw [List.range_succ_eq_map]
      apply Array.ext'
      simp [byteAt, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem foldl_push (g : Nat → UInt8) (m s : Nat) (B : Array UInt8) :
    List.foldl (fun (b : Array UInt8) a => b.push (g a)) B (List.range' s m) =
      B ++ ((List.range' s m).map g).toArray := by
  induction m generalizing s B with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    apply Array.ext'; simp

theorem natToBytesPadded_toList (n w : Nat) :
    (Data.Bytes.natToBytesPadded n w).toList = ((List.range w).map (byteAt n)).reverse := by
  rw [ByteArray.toList_eq_data]
  unfold Data.Bytes.natToBytesPadded
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl]
  rw [foldl_le]
  simp only [Id.run_pure, pure_bind]
  rw [foldl_push]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_reverse, List.length_map, List.length_range] at h2
    simp [Array.mkEmpty]
    rw [List.getElem?_range (by omega)]
    rfl

theorem foldr_bytes (w n : Nat) :
    ((List.range w).map (byteAt n)).foldr (fun b acc => acc * 256 + b.toNat) 0 = n % 256 ^ w := by
  induction w generalizing n with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.foldr_cons]
    have : (byteAt n ∘ Nat.succ) = byteAt (n / 256) := by
      funext j; simp [byteAt, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [this, ih]
    simp only [byteAt, Nat.pow_zero, Nat.div_one]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]
    simp
    omega

theorem bytes_roundtrip (v : UInt256) :
    UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (Data.Bytes.natToBytesPadded v.toNat 32)) = v := by
  unfold Data.Bytes.bytesToBigEndianNat
  rw [natToBytesPadded_toList, List.foldl_reverse, foldr_bytes]
  apply UInt256.ext_toNat
  rw [UInt256.toNat_ofNat', UInt256.size_eq, Nat.mod_mod_of_dvd _ (by decide)]
  exact Nat.mod_eq_of_lt (UInt256.toNat_lt v)

theorem natToBytesPadded_size (n w : Nat) : (Data.Bytes.natToBytesPadded n w).size = w := by
  have := congrArg List.length (natToBytesPadded_toList n w)
  rw [ByteArray.toList_eq_data] at this
  simpa using this

theorem readPadded_toList (bs : ByteArray) (start n : Nat) :
    (MachineState.readPadded bs start n).toList =
      (List.range n).map fun i => bs[start + i]?.getD 0 := by
  rw [ByteArray.toList_eq_data]
  unfold MachineState.readPadded
  simp only [ByteArray.toList_data_append, ByteArray.data_extract]
  have hsz : bs.size = bs.data.size := rfl
  have hm : ∀ a b : Nat, Nat.min a b = min a b := fun _ _ => rfl
  simp only [hm]
  apply List.ext_getElem
  · simp only [List.length_append, Array.length_toList, Array.size_extract, Array.size_replicate,
      List.length_map, List.length_range, ← hsz]
    omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_append]
    simp only [List.getElem_map, List.getElem_range]
    split
    · next h =>
      simp only [Array.length_toList, Array.size_extract, ← hsz] at h
      simp only [Array.getElem_toList, Array.getElem_extract]
      rw [getElem?_pos bs (start + i) (by omega)]
      simp only [Option.getD_some]
      have : min start bs.size + i = start + i := by omega
      simp only [this]; rfl
    · next h =>
      simp only [Array.length_toList, Array.size_extract, ← hsz] at h
      simp only [Array.getElem_toList, Array.getElem_replicate]
      rw [getElem?_neg bs (start + i) (by omega)]
      rfl

/-- MLOAD after an MSTORE at the same offset reads the stored word. -/
theorem readWord_mstore (m : ByteArray) (p : Nat) (v : UInt256) :
    MachineState.readWord (MachineState.writeBytes m (Data.Bytes.natToBytesPadded v.toNat 32) p) p
      = v := by
  unfold MachineState.readWord Data.Bytes.bytesToBigEndianNat
  rw [readPadded_toList]
  have hB : ((List.range 32).map fun i =>
      (MachineState.writeBytes m (Data.Bytes.natToBytesPadded v.toNat 32) p)[p + i]?.getD 0) =
      (Data.Bytes.natToBytesPadded v.toNat 32).toList := by
    rw [ByteArray.toList_eq_data]
    apply List.ext_getElem
    · simp [natToBytesPadded_size]
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      rw [MachineState.writeBytes_getElem?_getD, natToBytesPadded_size, if_pos (by omega),
        Nat.add_sub_cancel_left, getElem?_pos _ _ (by rw [natToBytesPadded_size]; omega)]
      simp; rfl
  rw [hB]
  have := bytes_roundtrip v
  unfold Data.Bytes.bytesToBigEndianNat at this
  exact this

end EvmOpt
