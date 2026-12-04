import Theorems.Lem_QSampVerif_NativeSourceCoherentMajorityOperators

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceOrientationHistory

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Kronecker Classical

noncomputable section

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}

private abbrev RawMarks (r : ℕ) [NeZero r] (marks : Finset (RSPTagVertex r)) :=
  Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel

/-- The graph input always uses the actual first retained source label.
At a marked slot its supplied input is discarded by both original
operators, and its tag ports keep the inert dummy labels. -/
def graphLabels (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : RawMarks r marks) (v : RSPTagVertex r) : Fin 9 → Axis × Bool :=
  let record := keptAtTagVertex r x.log x.kept v
  Fin.cons (record.axes 0,record.label 0) (fun j => x.labels marks a v j.succ)

private theorem graphLabels_pristine (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : RawMarks r marks) (v : RSPTagVertex r) (hv : v ∉ marks) :
    x.graphLabels marks a v = x.labels marks a v := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [graphLabels,labels,if_neg hv,Fin.cons_zero]
  · rfl

private def graphBank (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : RawMarks r marks) (i : Fin (r*r)) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  let v := (rspTagVertexOrder r).symm i
  if v ∈ marks then sourceBankState (fun j => (x.graphLabels marks a v j).1)
    (fun j => (x.graphLabels marks a v j).2)
  else x.physicalBank marks a i

private theorem graphBank_marked_trace (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : RawMarks r marks) (i : Fin (r*r))
    (hi : i ∈ marks.map (rspTagVertexOrder r).toEmbedding) : (x.graphBank marks a i).trace = 1 := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hi
  simp only [graphBank,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,if_pos hv,sourceBankState_trace]

private theorem graphBank_pristine (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : RawMarks r marks) (i : Fin (r*r))
    (hi : i ∉ marks.map (rspTagVertexOrder r).toEmbedding) : x.graphBank marks a i = x.physicalBank marks a i := by
  have hv : (rspTagVertexOrder r).symm i ∉ marks := fun h =>
    hi (Finset.mem_map.mpr ⟨_,h,(rspTagVertexOrder r).apply_symm_apply i⟩)
  simp only [graphBank,if_neg hv]

private theorem graphBank_apply (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : RawMarks r marks) (v : RSPTagVertex r) (p q : Qubits 9) :
    x.graphBank marks a (rspTagVertexOrder r v) p q =
      ∏ j, orientedSourceTagState (x.orientation marks v) (x.graphLabels marks a v j) (p j) (q j) := by
  by_cases hv : v ∈ marks
  · simp only [graphBank,Equiv.symm_apply_apply,if_pos hv,sourceBankState,Matrix.of_apply,orientation,
      orientedSourceTagState,Bool.false_eq_true,if_false,Prod.eta]
  · simp only [graphBank,Equiv.symm_apply_apply,if_neg hv,graphLabels_pristine x marks a v hv,physicalBank_apply]

/-- The original signed core admits graph input at every retained
position, including the exact original computation description at a
marked slot. Its two original paired operators and all used tag states
stay fixed through this substitution. -/
theorem signedCoreDensity_graphComputation [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (a : RawMarks r marks)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis n r
    let left := fun p => (nativeSourceOrientationPathOperator x.calls D I x.defect x.copied trailing p).submatrix id E
    let adj := fun p => (nativeSourceOrientationPathOperator x.calls D I right x.copied trailing p).submatrix id E
    let state (v : RSPTagVertex r) (j : Fin 9) := orientedSourceTagState (x.orientation marks v) (x.graphLabels marks a v j)
    let tags := orientationProduct (fun p : RSPTagVertex r × Fin 8 => state p.1 p.2.succ)
    let comp := orientationProduct (fun v => state v 0)
    x.signedCoreDensity marks a right trailing = nativeSourceCrossLinear left adj (comp ⊗ₖ (x.input ⊗ₖ tags)) := by
  exact x.signedCoreDensity_filledComputation marks a right trailing (x.graphBank marks a)
    (x.graphBank_marked_trace marks a) (x.graphBank_pristine marks a)
    (fun v j => orientedSourceTagState (x.orientation marks v) (x.graphLabels marks a v j))
    (x.graphBank_apply marks a)

end

end QSampVerif.HNTest.NativeLabel.NativeSourceOrientationHistory
