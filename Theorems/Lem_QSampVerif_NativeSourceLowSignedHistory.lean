import Theorems.Lem_QSampVerif_NativeSourceLowSignedBranch
import Theorems.Lem_QSampVerif_NativeSourceSignedMinorityBound
import Theorems.Lem_QSampVerif_NativeSourceOrientationFinish

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Matrix Kronecker Classical

private theorem sourceSignedIdealLabel_eq {S : QFHEScheme} {κ L n : ℕ}
    (J : NativeSourceFixedIdealCall S κ L n) (label : Fin 9 → Axis × Bool)
    (h : ∀ j, label j = (J.choice.axes j,J.label j)) : J.withLabels label = J := by
  rw [show label = (fun j => (J.choice.axes j,J.label j)) from funext h]
  cases J
  rfl

/-- A retained raw window has its original signed map when the
pristine input reads the same private label and the marked sides use
the original paired Kraus refinements. -/
theorem nativeSourceLowSignedBranch_matches {S : QFHEScheme} {κ L n N : ℕ}
    (first : ∀ i : Fin N, RoundStep (nativeSourceWidth n i.val))
    (left right : ∀ i : Fin N, NativeSourceLowKeptBranch S κ L (first i))
    (family : Fin N → Option SourceDefectFamily) (D : Finset (Fin N))
    (label : Fin N → Fin 9 → Axis × Bool)
    (hD : ∀ i, i ∈ D ↔ (family i).isSome = true)
    (hLabel : ∀ i, i ∉ D → ∀ j, label i j = ((left i).ideal.choice.axes j,(left i).ideal.label j)) (i : Fin N) :
    nativeSourceLowSignedBranchLinear (left i) (right i) (family i) =
      nativeSourceSignedOrientationStep (fun k => (left k).ideal.withLabels (label k)) D
        (fun k => NativeSourceMarkedSideKrausIndex S κ L (first k))
        (fun k => (left k).marked) (fun k => (right k).marked) none i := by
  cases h : family i with
  | none =>
    have hi : i ∉ D := fun hi => by simpa only [h,Option.isSome_none,Bool.false_eq_true] using (hD i).mp hi
    have hJ := sourceSignedIdealLabel_eq (left i).ideal (label i) (hLabel i hi)
    simp only [nativeSourceLowSignedBranchLinear,nativeSourceSignedOrientationStep,if_neg hi,hJ]
  | some f =>
    have hi : i ∈ D := (hD i).mpr (by rw [h]; rfl)
    simp only [nativeSourceLowSignedBranchLinear,nativeSourceSignedOrientationStep,if_pos hi]

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

/-- An original signed source branch can expose its shared orientation
tape at the exact final physical observation. The supplied chronology
is related to the actual operator one retained window at a time. -/
theorem NativeSourceOrientationHistory.signedOriginalMass_read {V : ℕ → Type}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (read : V (r*r) → ℝ) (input : V 0) (steps : ∀ i : Fin (r*r), V i.val →ₗ[ℝ] V (i.val+1))
    (hRead : read (dependentChronologicalApply V input (r*r) steps) = x.signedOriginalMass marks a right) :
    read (dependentChronologicalApply V input (r*r) steps) =
      ∑ s : Fin (r*r) → Bool, nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding) *
        ({x with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedPhysicalMass marks a right :=
  hRead.trans (x.signedOriginalMass_copied marks a right)

/-- The observation of the original raw signed history includes the
same trailing response and given physical effect as the orientation
history. The marked and pristine maps are matched locally. -/
theorem NativeSourceOrientationHistory.signedOriginalMass_native
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (steps : ∀ i : Fin (r*r), Matrix (Qubits (nativeSourceWidth n i.val)) (Qubits (nativeSourceWidth n i.val)) ℂ
      →ₗ[ℝ] Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n (i.val+1))) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (history : List NativeSourcePublicRecord) (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hFinish : ∀ Y, x.finish (Y ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r)) =
        nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * Y * trailingᴴ)))
    (hStep : ∀ i, steps i =
      nativeSourceSignedOrientationStep (fun j => (x.calls j).withLabels (x.labels marks a ((rspTagVertexOrder r).symm j)))
        (marks.map (rspTagVertexOrder r).toEmbedding) I x.defect right none i) :
    let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
    let Y := dependentChronologicalApply V x.input (r*r) steps
    nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * Y * trailingᴴ)) =
      x.signedOriginalMass marks a right := by
  intro V Y
  refine (hFinish Y).symm.trans ?_
  have hY := congrArg (dependentChronologicalApply V x.input (r*r)) (funext hStep)
  let read (Y : V (r*r)) := x.finish (Y ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r))
  exact congrArg read hY

end QSampVerif.HNTest.NativeLabel
