import Theorems.Lem_QSampVerif_NativeSourceLowPhysicalOrientation
import Theorems.Lem_QSampVerif_NativeSourceLowSignedHistory

set_option autoImplicit false
set_option maxRecDepth 9400
set_option maxHeartbeats 3400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker

/-- The physical orientation history uses the actual paired marked
operators and the same original retained labels and trailing reply
on the two signed endpoints. -/
theorem nativeSourceLowPhysicalOrientationHistory_signed {r n : ℕ} [NeZero r] {S : QFHEScheme} {κ L : ℕ}
    (first : ∀ i : Fin (r*r), RoundStep (nativeSourceWidth n i.val))
    (left right : ∀ i : Fin (r*r), NativeSourceLowKeptBranch S κ L (first i))
    (family : Fin (r*r) → Option SourceDefectFamily) (marks : Finset (RSPTagVertex r))
    (hMarks : ∀ i, (family i).isSome = true ↔ (rspTagVertexOrder r).symm i ∈ marks)
    (orientation : Fin (r*r) → Bool) (log : RSPAttemptLog) (report : Str) (kept : r*r ≤ log.retained.length)
    (input : Matrix (Qubits n) (Qubits n) ℂ) (hInput : 0 ≤ input)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (history : List NativeSourcePublicRecord) (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : (effect history).PosSemidef) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let x := nativeSourceLowPhysicalOrientationHistory S κ L first left orientation log report kept
      input hInput trailing history effect hEffect
    let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
    let ρ := dependentChronologicalApply V input (r*r)
      (fun i => nativeSourceLowSignedBranchLinear (left i) (right i) (family i))
    (∀ i : Fin (r*r), (family i).isSome = false → ∀ j,
      x.labels marks a ((rspTagVertexOrder r).symm i) j = ((left i).ideal.choice.axes j,(left i).ideal.label j)) →
    nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * ρ * trailingᴴ)) =
      ∑ s : Fin (r*r) → Bool, nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding) *
        ({x with copied := s} : NativeSourceOrientationHistory S κ L n r
          (fun i => NativeSourceMarkedSideKrausIndex S κ L (first i))).signedPhysicalMass marks a (fun i => (right i).marked) := by
  intro x V ρ hLabels
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let reads (i : Fin (r*r)) := x.labels marks a ((rspTagVertexOrder r).symm i)
  have hD (i : Fin (r*r)) : i ∈ D ↔ (family i).isSome = true := by
    rw [hMarks]
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
      change rspTagVertexOrder r j = i at he
      rw [← he,Equiv.symm_apply_apply]
      exact hj
    · intro hi
      exact Finset.mem_map.mpr ⟨_,hi,(rspTagVertexOrder r).apply_symm_apply i⟩
  have hLabel (i : Fin (r*r)) (hi : i ∉ D) (j : Fin 9) :
      reads i j = ((left i).ideal.choice.axes j,(left i).ideal.label j) :=
    hLabels i (Bool.eq_false_of_not_eq_true (fun he => hi ((hD i).mpr he))) j
  let step i := nativeSourceLowSignedBranchLinear (left i) (right i) (family i)
  have hStep (i : Fin (r*r)) : step i =
      nativeSourceSignedOrientationStep (fun j => (x.calls j).withLabels (reads j)) D
        (fun i => NativeSourceMarkedSideKrausIndex S κ L (first i)) x.defect (fun i => (right i).marked) none i :=
    nativeSourceLowSignedBranch_matches first left right family D reads hD hLabel i
  have hFinish (Y : V (r*r)) :
      x.finish (Y ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r)) =
        nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * Y * trailingᴴ)) :=
    nativeSourceOrientationFinish_eval n (r*r) effect history trailing Y _
  exact (x.signedOriginalMass_native marks a (fun i => (right i).marked) step trailing history effect hFinish hStep).trans
    (x.signedOriginalMass_copied marks a (fun i => (right i).marked))

end QSampVerif.HNTest.NativeLabel
