import Theorems.Lem_QSampVerif_NativeSourceSignedOrientation
import Theorems.Lem_QSampVerif_NativeSourceOrientationHistory

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement
open scoped Matrix Kronecker Classical

private theorem signedDiagonalLeft {A B T I J : Type*} [Fintype A] [Fintype T] [Fintype I] [Fintype J]
    (K : I → Matrix B (A × T) ℂ) (ρ : Matrix (A × T) (A × T) ℂ) :
    krausApply (Sum.elim K (fun _ : J => 0)) ρ = krausApply K ρ := by
  simp only [krausApply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.zero_mul,Finset.sum_const_zero,add_zero]

private theorem signedDiagonalRight {A B T I J : Type*} [Fintype A] [Fintype T] [Fintype I] [Fintype J]
    (K : J → Matrix B (A × T) ℂ) (ρ : Matrix (A × T) (A × T) ℂ) :
    krausApply (Sum.elim (fun _ : I => 0) K) ρ = krausApply K ρ := by
  simp only [krausApply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.zero_mul,Finset.sum_const_zero,zero_add]

/-- The diagonal of a fixed shared orientation term is the original
physical response with that very same supply tape. -/
theorem nativeSourceSignedOrientation_diagonal {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (op : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (s : Fin K → Bool) (τ : Matrix (Qubits 9) (Qubits 9) ℂ) (hTrace : τ.trace = 1)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let A (i : ℕ) := Qubits (nativeSourceWidth n i)
    let B (i : ℕ) := NativeSourceUnreadBank K i → Qubits 9
    let F := nativeSourceSignedOrientationStep J D I op op (some s)
    let bank (i : Fin K) := if i ∈ D then τ else (J i).bank (s i)
    dependentChronologicalApply (fun i => Matrix (A i) (A i) ℂ) ρ K F ⊗ₖ nativeSourceUnreadBankInput bank K =
      dependentChronologicalApply (fun i => Matrix (A i × B i) (A i × B i) ℂ)
        (ρ ⊗ₖ nativeSourceUnreadBankInput bank 0) K
        (fun i => nativeSourceTagTapeStage (nativeSourceTagTapeSplit _ i) (nativeSourceFixedTagHistoryKraus J D I op s i)) := by
  intro A B F bank
  refine (nativeSourceScheduledTagTape_chronological (A := A) K (fun i => Qubits 9 ⊕ (I i × Qubits 9))
    bank ρ (nativeSourceFixedTagHistoryKraus J D I op s) F ?_).symm
  intro i x
  by_cases hi : i ∈ D
  · simp only [F,bank,nativeSourceSignedOrientationStep,nativeSourceFixedTagHistoryKraus,if_pos hi,
      nativeSourceCrossLinear_same,signedDiagonalRight,nativeTagTapeIgnoreBankKraus_apply,hTrace,one_smul]
  · simp only [F,bank,nativeSourceSignedOrientationStep,nativeSourceFixedTagHistoryKraus,if_neg hi,
      signedDiagonalLeft]
    rfl

variable {r : ℕ} [NeZero r] {n : ℕ}

/-- The physical native relative-tag history supplies exactly the
diagonal test used by the signed orientation expansion. -/
theorem NativeSourceOrientationHistory.physicalMass_signedDiagonal {S : QFHEScheme} {κ L : ℕ}
    {I : Fin (r*r) → Type*} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
    let F := nativeSourceSignedOrientationStep J D I x.defect x.defect (some x.copied)
    x.physicalMass marks a =
      x.finish (dependentChronologicalApply V x.input (r*r) F ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r)) := by
  intro V D J F
  let τ : Matrix (Qubits 9) (Qubits 9) ℂ := sourceBankState (fun _ => Z) (fun _ => false)
  have h := nativeSourceSignedOrientation_diagonal J D I x.defect x.copied τ (sourceBankState_trace _ _) x.input
  have hm := congrArg x.finish h
  rw [nativeSourceFixedTagHistoryKraus_withLabels] at hm
  exact hm.symm

end QSampVerif.HNTest.NativeLabel
