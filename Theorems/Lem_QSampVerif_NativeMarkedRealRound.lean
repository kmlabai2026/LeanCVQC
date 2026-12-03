import Theorems.Lem_QSampVerif_NativeMarkedContinuationDispatch
import Theorems.Lem_QSampVerif_NativeMarkedReentry
import Theorems.Lem_QSampVerif_NativePhysicalTranscript

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli NativeFixedTranscript
open NativePacket (coreWire packetWire withPacket withPacket_embed)
open scoped Matrix

private theorem clear_unused_report {m : ℕ} (L : LabelLayout m) (φ : QState m)
    (hZero : ∀ y j, y (L.report j) = true → φ y = 0) :
    (fun y => if y ∘ L.report = (fun _ => false) then reportSlice L (fun _ => false) φ y else 0) = φ := by
  funext y
  by_cases h : y ∘ L.report = (fun _ => false)
  · rw [if_pos h, reportSlice, ← h, Steane.replaceBits_restrict]
  · rw [if_neg h]
    have hBit : ∃ j, y (L.report j) = true := by
      by_contra hn
      apply h
      funext j
      cases hj : y (L.report j)
      · exact hj
      · exact (hn ⟨j, hj⟩).elim
    obtain ⟨j, hj⟩ := hBit
    exact (hZero y j hj).symm

private theorem report_clean_of_signed {n : ℕ} (u : MinusBasis 9 (Qubits n) → ℂ)
    (y : Qubits (regularTagWidth n)) (j : Fin 9) (h : y ((retainedLabelLayout n).report j) = true) :
    retainedSignedDataChart n u y = 0 := by
  let k : Fin regularTagCount := Fin.castLE (by decide : 10 ≤ regularTagCount) j.succ
  exact retainedSignedDataChart_clean u y k h

/-- The inactive physical measurement admits the blank recorded outcome
and leaves the full signed input chart on that fiber. -/
theorem signedBranch_inactive_blank {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (ψ : QState n) :
    MarkedKeepLayout.signedBranch B anchor decoded false false ψ =
      retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ) := by
  let u := sourceSignedDilation B anchor *ᵥ ψ
  funext y
  by_cases h : y (retainedDefectWire n) = true
  · have hZero : retainedSignedDataChart n u y = 0 := retainedSignedDataChart_clean u y 1 h
    simp only [MarkedKeepLayout.signedBranch, h, if_true]
    exact hZero.symm
  · simp only [MarkedKeepLayout.signedBranch, h, if_false, Bool.false_eq_true]

theorem MarkedContinuationSetting.word_eq_nil_of_real (n : ℕ) (R : MarkedContinuationSetting)
    (h : R.policy = .real) : R.word n = [] := by
  simp [MarkedContinuationSetting.word, nativeMarkedContinuationWord, nativeMarkedMemoryWord, markedReconstructsLabel, h]

/-- A real or test branch passes through the native chart, records its
blank private outcomes, and restores the original prover input before its
next native operation. -/
theorem run_realMarkedRound_reentry {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (R : MarkedContinuationSetting) (h : R.policy = .real)
    (next : Layered n) (ψ : QState n) :
    let L := retainedLabelLayout n
    let after := runLayered (R.word n) (MarkedKeepLayout.signedBranch B anchor decoded false false ψ)
    let projected := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L (fun _ => false) after y else 0
    runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor) ++
      Steane.embedCircuit (regularTagInputWire n) next) projected =
      Steane.onRegister (regularTagInputWire n) (runLayered next ψ) := by
  dsimp only
  rw [R.word_eq_nil_of_real n h, show ∀ φ : QState (regularTagWidth n), runLayered [] φ = φ from fun _ => rfl,
    signedBranch_inactive_blank]
  rw [clear_unused_report (retainedLabelLayout n) _ (report_clean_of_signed (sourceSignedDilation B anchor *ᵥ ψ))]
  rw [show ∀ (a c : Layered (regularTagWidth n)) φ, runLayered (a ++ c) φ = runLayered c (runLayered a φ) from
    fun _ _ _ => List.foldl_append .., run_nativeMarkedExtraction_reentry_real]
  exact Steane.run_onRegister ..

/-- The real/test branch of a literal two-round attempt returns to the
original prover and records the original second reply, including any
extra raw bits retained outside the verifier's clip. -/
theorem run_realMarkedRound_reply {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (R : MarkedContinuationSetting) (h : R.policy = .real)
    (msg : Str) (ψ : QState n) (x : Qubits (regularTagWidth n + B.outW.length)) :
    let L := retainedLabelLayout n
    let after := runLayered (R.word n) (MarkedKeepLayout.signedBranch B anchor decoded false false ψ)
    let projected := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L (fun _ => false) after y else 0
    let e := regularTagInputWire n
    let core := coreWire (regularTagWidth n) B.outW.length
    let raw := x ∘ packetWire (regularTagWidth n) B.outW.length
    let native := inverseNativeCircuit (nativeMarkedExtraction B anchor) ++ Steane.embedCircuit e (B.nativeResponse msg)
    runLayered (Steane.embedCircuit core native ++ copyReport e B.outW)
      (withPacket projected (fun _ => false)) x =
      Steane.onRegister e (response (some B) msg ψ raw) (x ∘ core) := by
  dsimp only
  rw [show ∀ (a b : Layered (regularTagWidth n + B.outW.length)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
    withPacket_embed, run_realMarkedRound_reentry B anchor decoded R h, Steane.withPacket_zero_onRegister,
    Steane.onRegister_comp, copyReport_fiber, B.nativeResponse_run, B.responseMatrix_mulVec]
  rfl

end QSampVerif.HNTest.NativeLabel
