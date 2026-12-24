import EvmOpt.Sim

/-! One call of the identity precompile that leaves `K` in `RETURNDATASIZE`. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

theorem steps_one {s t : State} (h : Step s t) : Steps s t := .trans h (.refl _)
theorem steps_append {a b c : State} (h1 : Steps a b) (h2 : Steps b c) : Steps a c := by
  induction h1 with
  | refl => exact h2
  | trans h _ ih => exact .trans h (ih h2)

theorem size_readPadded (bs : ByteArray) (a n : Nat) : (MachineState.readPadded bs a n).size = n := by
  unfold MachineState.readPadded
  simp only [ByteArray.size_append, ByteArray.size_extract]
  have h : (ByteArray.mk (Array.replicate (n - Nat.min (bs.size - Nat.min a bs.size) n) 0)).size =
      n - Nat.min (bs.size - Nat.min a bs.size) n := Array.size_replicate ..
  rw [h]
  simp only [Nat.min_def]
  repeat' split
  all_goals omega

theorem writeReturn_zero (m out : ByteArray) : State.writeReturn m out 0 0 = m := by
  unfold State.writeReturn
  simp

/-- What the call at `t` costs, the identity contract's own gas included. -/
def callGas (t : State) (K : UInt256) : Nat :=
  Gas.staticcallCommitted t ⟨0⟩ K ⟨0⟩ ⟨0⟩ (UInt256.ofNat 4) + (15 + 3 * ((K.toNat + 31) / 32))

theorem call_steps {t : State} {ga K : UInt256} {rest : List UInt256} (hr : Ready t)
    (hf : t.fork ≥ .Shanghai) (hdep : t.executionEnv.depth < 1024)
    (hid : t.executionEnv.precompileConfig.disables Precompile.identityAddress = false)
    (hop : t.decodedOp = some .STATICCALL)
    (hs : t.stack = ga :: UInt256.ofNat 4 :: ⟨0⟩ :: K :: ⟨0⟩ :: ⟨0⟩ :: rest)
    (hlen : rest.length < 1000) (hK : K.toNat ≤ 4096) (hga : t.gasAvailable ≤ ga.toNat)
    (hg : callGas t K + 13 ≤ t.gasAvailable) :
    ∃ out acc, out.size = K.toNat ∧ Steps t { t with
      gasAvailable := t.gasAvailable - callGas t K
      activeWords := t.activeWordsAfterUInt256_2 0 K.toNat 0 0
      returnData := out, hReturn := out
      substate := { t.substate with accessedAccounts := acc }
      pc := t.pc + UInt256.ofNat 1
      stack := UInt256.ofNat 1 :: rest } := by
  have h64 : t.executionEnv.fork ≥ .TangerineWhistle := by
    have : t.executionEnv.fork ≥ .Shanghai := hf
    revert this; generalize t.executionEnv.fork = f; cases f <;> decide
  unfold callGas at hg
  generalize hcm : Gas.staticcallCommitted t ⟨0⟩ K ⟨0⟩ ⟨0⟩ (UInt256.ofNat 4) = cm at hg
  generalize hfw : Gas.forwardGas t.executionEnv.fork (t.gasAvailable - cm) ga.toNat = fw
  have hfw1 : fw ≤ t.gasAvailable - cm ∧ 15 + 3 * ((K.toNat + 31) / 32) ≤ fw := by
    rw [← hfw]
    unfold Gas.forwardGas
    rw [if_pos h64]
    simp only [Nat.min_def]
    split <;> omega
  have s1 := StepRunning.staticcall t ga (UInt256.ofNat 4) ⟨0⟩ K ⟨0⟩ ⟨0⟩ rest fw hop hs
    (by rw [hcm]; omega) (by omega) (by rw [hcm, hfw]) (by rw [hcm]; exact hfw1.1)
    (by simp [hs, Operation.pushArity, Operation.popArity]; omega)
  rw [hcm] at s1
  have hz : (⟨0⟩ : UInt256).toNat = 0 := rfl
  have hsz := size_readPadded t.memory 0 K.toNat
  generalize hout : MachineState.readPadded t.memory 0 K.toNat = out at hsz
  refine ⟨out, (((t.substate.addAccessedAccount Precompile.identityAddress).addAccessedAccountOpt
    (t.delegateOf Precompile.identityAddress))).accessedAccounts, hsz, ?_⟩
  refine .trans (Step.running hr.1 hr.2 s1) ?_
  have hisp : Precompile.isPrecompile t.executionEnv.fork Precompile.identityAddress = true := by
    simp [Precompile.isPrecompile]
  refine .trans (Step.precompileSuccess _ out (15 + 3 * ((K.toNat + 31) / 32)) rfl ?_ ?_) ?_
  · show (!t.executionEnv.precompileConfig.disables Precompile.identityAddress &&
      Precompile.isPrecompile t.executionEnv.fork Precompile.identityAddress) = true
    rw [hid, hisp]; rfl
  · show Precompile.run t.executionEnv.fork Precompile.identityAddress
      (MachineState.readPadded t.memory 0 K.toNat) fw hisp = _
    rw [hout]
    unfold Precompile.run
    rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos rfl]
    unfold Precompile.runIdentity Precompile.identityGas
    rw [hsz]
    simp only [hfw1.2, if_true]
  · refine .trans (Step.returning (StepReturn.callReturnSuccess _ _ _ (.inr rfl) rfl rfl)) ?_
    have hgas : t.gasAvailable - cm - fw + (fw - (15 + 3 * ((K.toNat + 31) / 32))) =
        t.gasAvailable - callGas t K := by unfold callGas; rw [hcm]; omega
    have hsub : ∀ o : Option AccountAddress, (t.substate.addAccessedAccount
        Precompile.identityAddress).addAccessedAccountOpt o = { t.substate with accessedAccounts :=
          ((t.substate.addAccessedAccount Precompile.identityAddress).addAccessedAccountOpt
            o).accessedAccounts } := by intro o; cases o <;> rfl
    have hrun : HaltKind.Running = t.halt := hr.1.symm
    simp only [State.resumeSuccess, State.resumeWith, State.enterCallFor, writeReturn_zero, hz,
      show CallKind.StaticCall.transfersValue = false from rfl, Bool.false_eq_true, if_false]
    rw [← hgas, ← hsub, ← hrun]
    exact .refl _

end EvmOpt
