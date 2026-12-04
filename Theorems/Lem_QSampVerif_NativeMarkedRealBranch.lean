import Theorems.Lem_QSampVerif_NativeMarkedRealRound
import Theorems.Lem_QSampVerif_NativeSourceMarkedBranchPlacement

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped Matrix

/-- The idle marked module used by tests writes the unique blank sign
and label. It returns the unchanged original second-response branch
on the live prover register with its auxiliary chart initialized. -/
theorem nativeMarkedRoundBranch_of_real {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (selected : MarkedContinuationSetting) (hReal : selected.policy = .real)
    (msg : Str) (ψ : QState n) (b : Bool) (label : Qubits 9) (raw : Qubits B.outW.length) :
    nativeMarkedRoundBranch B anchor decoded false b selected msg label raw ψ =
      if b = false ∧ label = (fun _ => false) then
        Steane.onRegister (regularTagInputWire n) (response (some B) msg ψ raw) else 0 := by
  classical
  cases b with
  | true =>
    rw [if_neg (fun h => Bool.false_ne_true h.1.symm),nativeMarkedRoundBranch_eq_second]
    have hZero : MarkedKeepLayout.signedBranch B anchor decoded false true ψ = 0 := by
      funext y
      simp [MarkedKeepLayout.signedBranch]
    rw [hZero,show runLayered (selected.word n) (0 : QState (regularTagWidth n)) = 0 from Steane.runLayered_zero _]
    have hReset : resetMarkedReport label (0 : QState (regularTagWidth n)) = 0 := by
      funext y
      simp [resetMarkedReport,reportSlice]
    rw [hReset,map_zero]
  | false =>
    by_cases hLabel : label = (fun _ => false)
    · subst label
      simp only [true_and,if_true]
      funext y
      let x : Qubits (regularTagWidth n+B.outW.length) := Fin.addCases y raw
      have hRaw : x ∘ packetWire (regularTagWidth n) B.outW.length = raw := by
        funext j
        exact Fin.addCases_right (motive := fun _ => Bool) j
      have hCore : x ∘ coreWire (regularTagWidth n) B.outW.length = y := by
        funext j
        exact Fin.addCases_left (motive := fun _ => Bool) j
      have hBranch := nativeMarkedRoundBranch_fiber B anchor decoded false false selected msg (fun _ => false) ψ x
      have hRead := run_realMarkedRound_reply B anchor decoded selected hReal msg ψ x
      dsimp only at hBranch hRead
      rw [hRaw,hCore] at hBranch hRead
      exact hBranch.symm.trans hRead
    · rw [if_neg (fun h => hLabel h.2),nativeMarkedRoundBranch_eq_second,selected.word_eq_nil_of_real n hReal]
      rw [show ∀ φ : QState (regularTagWidth n), runLayered [] φ = φ from fun _ => rfl,
        signedBranch_inactive_blank]
      have hReset : resetMarkedReport label (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)) = 0 := by
        have hBit : ∃ j, label j = true := by
          by_contra h
          apply hLabel
          funext j
          cases hj : label j
          · rfl
          · exact (h ⟨j,hj⟩).elim
        obtain ⟨j,hj⟩ := hBit
        funext y
        change (if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
          retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)
            (Steane.replaceBits (retainedLabelLayout n).report y label) else 0) = 0
        have hSelected : Steane.replaceBits (retainedLabelLayout n).report y label ((retainedLabelLayout n).report j) = true :=
          (Steane.replaceBits_inside (retainedLabelLayout n).report y label j).trans hj
        have hClean := retainedSignedDataChart_clean (sourceSignedDilation B anchor *ᵥ ψ)
          (Steane.replaceBits (retainedLabelLayout n).report y label)
          (Fin.castLE (by decide : 10 ≤ regularTagCount) j.succ) hSelected
        simp only [hClean,ite_self]
      rw [hReset,map_zero]

end QSampVerif.HNTest.NativeLabel
