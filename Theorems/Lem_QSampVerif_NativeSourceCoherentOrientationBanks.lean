import Theorems.Lem_QSampVerif_NativeSourceCoherentTagTape
import Theorems.Lem_QSampVerif_NativeSourceGroupedBellMinority

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Live (n k : ℕ) := Qubits (nativeSourceWidth n k)
private abbrev Bank (K k : ℕ) := NativeSourceUnreadBank K k → Qubits 9
private abbrev Ends (n K : ℕ) := Matrix (Live n K) (Live n K) ℂ

private theorem sourceCoherentTagBank_sumLeft {A B T I J : Type*} [Fintype A] [Fintype T] [Fintype I] [Fintype J]
    (K L : I → Matrix B (A × T) ℂ) (ρ : Matrix (A × T) (A × T) ℂ) :
    nativeSourceCrossLinear (Sum.elim K (fun _ : J => 0)) (Sum.elim L (fun _ : J => 0)) ρ =
      nativeSourceCrossLinear K L ρ := by
  simp only [nativeSourceCrossLinear_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Matrix.zero_mul,Finset.sum_const_zero,add_zero]

private theorem sourceCoherentTagBank_sumRight {A B T I J : Type*} [Fintype A] [Fintype T] [Fintype I] [Fintype J]
    (K L : J → Matrix B (A × T) ℂ) (ρ : Matrix (A × T) (A × T) ℂ) :
    nativeSourceCrossLinear (Sum.elim (fun _ : I => 0) K) (Sum.elim (fun _ : I => 0) L) ρ =
      nativeSourceCrossLinear K L ρ := by
  simp only [nativeSourceCrossLinear_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Matrix.zero_mul,Finset.sum_const_zero,zero_add]

/-- The exact fixed shared orientation term is a signed original
instrument on a single preloaded bank. Changing its private tags only
changes the supplied tensor factors, and both marked operator arms keep
the same original raw outcome index. -/
theorem nativeSourceSignedOrientation_suppliedBanks {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (left right : ∀ i : Fin K, I i → Matrix (Live n (i.val+1)) (Live n i.val) ℂ)
    (s : Fin K → Bool) (τ : Fin K → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hTrace : ∀ i ∈ D, (τ i).trace = 1)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let supplied (i : Fin K) := if i ∈ D then τ i else (J i).bank (s i)
    let stage (i : Fin K) := nativeSourceTagTapeCrossStage (nativeSourceTagTapeSplit (Qubits 9) i)
      (nativeSourceFixedTagHistoryKraus J D I left s i) (nativeSourceFixedTagHistoryKraus J D I right s i)
    dependentChronologicalApply (fun i => Matrix (Live n i) (Live n i) ℂ) ρ K
      (nativeSourceSignedOrientationStep J D I left right (some s)) ⊗ₖ nativeSourceUnreadBankInput supplied K =
      dependentChronologicalApply (fun i => Matrix (Live n i × Bank K i) (Live n i × Bank K i) ℂ)
        (ρ ⊗ₖ nativeSourceUnreadBankInput supplied 0) K stage := by
  intro supplied stage
  refine (nativeSourceTagTapeCross_chronological (A := Live n) (Q := Bank K) K (fun _ => Qubits 9)
    (fun i => Qubits 9 ⊕ (I i × Qubits 9)) (nativeSourceTagTapeSplit (Qubits 9))
    (nativeSourceFixedTagHistoryKraus J D I left s) (nativeSourceFixedTagHistoryKraus J D I right s)
    (nativeSourceUnreadBankInput supplied) supplied ρ (nativeSourceSignedOrientationStep J D I left right (some s))
    (nativeSourceUnreadBankInput_split supplied) ?_).symm
  intro i x
  by_cases hi : i ∈ D
  · simp only [supplied,nativeSourceSignedOrientationStep,nativeSourceFixedTagHistoryKraus,if_pos hi,
      sourceCoherentTagBank_sumRight,nativeTagTapeIgnoreBankKraus_cross,hTrace i hi,one_smul]
  · simp only [supplied,nativeSourceSignedOrientationStep,nativeSourceFixedTagHistoryKraus,if_neg hi,
      sourceCoherentTagBank_sumLeft]
    rfl

private def finalSourceBank {K : ℕ} (_ : NativeSourceUnreadBank K K) : Qubits 9 := fun _ => false

/-- At the original marked calls, one may supply any trace-one fresh
bank. The native marked operators discard it and the surrounding exact
original source chronology is unchanged. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_filledBanks
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Live n (i.val+1)) (Live n i.val) ℂ)
    (trailing : Ends n (r*r)) (bank : Fin (r*r) → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hTrace : ∀ i ∈ marks.map (rspTagVertexOrder r).toEmbedding, (bank i).trace = 1)
    (hPristine : ∀ i ∉ marks.map (rspTagVertexOrder r).toEmbedding, bank i = x.physicalBank marks a i) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let stage (i : Fin (r*r)) := nativeSourceTagTapeCrossStage (nativeSourceTagTapeSplit (Qubits 9) i)
      (nativeSourceFixedTagHistoryKraus x.calls D I x.defect x.copied i)
      (nativeSourceFixedTagHistoryKraus x.calls D I right x.copied i)
    let state := dependentChronologicalApply (fun i => Matrix (Live n i × Bank (r*r) i) (Live n i × Bank (r*r) i) ℂ)
      (x.input ⊗ₖ nativeSourceUnreadBankInput bank 0) (r*r) stage
    let pick (v : Live n (r*r)) := (v,finalSourceBank (K := r*r))
    x.signedCoreDensity marks a right trailing =
      referenceMarginal (nativeSourceLiveCore n (r*r)) (trailing * state.submatrix pick pick * trailingᴴ) := by
  intro D stage state pick
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
  have h := nativeSourceSignedOrientation_suppliedBanks J D I x.defect right x.copied bank hTrace x.input
  have hStage (i : Fin (r*r)) : nativeSourceTagTapeCrossStage (nativeSourceTagTapeSplit (Qubits 9) i)
      (nativeSourceFixedTagHistoryKraus J D I x.defect x.copied i)
      (nativeSourceFixedTagHistoryKraus J D I right x.copied i) = stage i := by
    exact rfl
  have hBank (i : Fin (r*r)) : (if i ∈ D then bank i else (J i).bank (x.copied i)) = bank i := by
    by_cases hi : i ∈ D
    · rw [if_pos hi]
    · rw [if_neg hi,hPristine i hi]
      change (J i).bank (x.copied i) = if i ∈ D then _ else _
      rw [if_neg hi]
  let output := dependentChronologicalApply (fun i => Matrix (Live n i) (Live n i) ℂ) x.input (r*r)
    (nativeSourceSignedOrientationStep J D I x.defect right (some x.copied))
  change output ⊗ₖ nativeSourceUnreadBankInput (fun i => if i ∈ D then bank i else (J i).bank (x.copied i)) (r*r) = _ at h
  simp only [hBank,hStage] at h
  change output ⊗ₖ nativeSourceUnreadBankInput bank (r*r) = state at h
  have hCore : state.submatrix pick pick = output := by
    rw [← h]
    ext u v
    simp only [pick,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,nativeSourceUnreadBankInput_done,mul_one]
  rw [hCore]
  rfl

/-- The literal signed density entering the original Bell and remaining
verifier effects is the physical signed supplied-bank chronology on the
exact retained order, followed by the trailing response and live core
selection. The paired stage operators are fixed across the actual
private label assignments. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_suppliedBanks
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Live n (i.val+1)) (Live n i.val) ℂ)
    (trailing : Ends n (r*r)) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let stage (i : Fin (r*r)) := nativeSourceTagTapeCrossStage (nativeSourceTagTapeSplit (Qubits 9) i)
      (nativeSourceFixedTagHistoryKraus x.calls D I x.defect x.copied i)
      (nativeSourceFixedTagHistoryKraus x.calls D I right x.copied i)
    let state := dependentChronologicalApply (fun i => Matrix (Live n i × Bank (r*r) i) (Live n i × Bank (r*r) i) ℂ)
      (x.input ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) 0) (r*r) stage
    let pick (v : Live n (r*r)) := (v,finalSourceBank (K := r*r))
    x.signedCoreDensity marks a right trailing =
      referenceMarginal (nativeSourceLiveCore n (r*r)) (trailing * state.submatrix pick pick * trailingᴴ) := by
  refine x.signedCoreDensity_filledBanks marks a right trailing (x.physicalBank marks a) ?_ (fun _ _ => rfl)
  intro i hi
  change Matrix.trace (if i ∈ marks.map (rspTagVertexOrder r).toEmbedding then _ else _ :
    Matrix (Qubits 9) (Qubits 9) ℂ) = 1
  rw [if_pos hi]
  exact sourceBankState_trace _ _

end

end QSampVerif.HNTest.NativeLabel
