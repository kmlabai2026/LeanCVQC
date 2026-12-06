import Theorems.Lem_QSampVerif_NativeSourceCoherentMajorityTape
import Theorems.Lem_QSampVerif_NativeSourceCoherentGraphBank

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private theorem orientedSourceTagState_trace (s : Bool) (l : Axis × Bool) : (orientedSourceTagState s l).trace = 1 := by
  obtain ⟨a,b⟩ := l
  cases s
  · exact sourceTagState_trace a b
  · change (∑ x : Bool, (starRingEnd ℂ) (sourceTagState (a,b) x x)) = 1
    rw [← map_sum,show ∑ x : Bool, sourceTagState (a,b) x x = (sourceTagState (a,b)).trace from rfl,
      sourceTagState_trace,map_one]

/-- A marked source call may be supplied any computation label in the
reference calculation. Its physical operator still discards that
input. The exact original tag states and pristine computation answers
remain on the original raw path. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_computationAnswers
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (axis : RSPTagVertex r → Axis) (answer : RSPTagVertex r → Bool)
    (hLabels : ∀ v ∉ marks, X.labels marks a v 0 = (axis v,answer v)) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis n r
    let left := fun p => (nativeSourceOrientationPathOperator X.calls D I X.defect X.copied trailing p).submatrix id E
    let adj := fun p => (nativeSourceOrientationPathOperator X.calls D I right X.copied trailing p).submatrix id E
    let s := X.orientation marks
    let tags := orientationProduct (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (X.labels marks a p.1 p.2.succ))
    let comp := orientationProduct (fun v => orientedSourceTagState (s v) (axis v,answer v))
    X.signedCoreDensity marks a right trailing = nativeSourceCrossLinear left adj (comp ⊗ₖ (X.input ⊗ₖ tags)) := by
  intro D E left adj s tags comp
  let label (v : RSPTagVertex r) : Fin 9 → Axis × Bool :=
    Fin.cons (axis v,answer v) (fun j : Fin 8 => X.labels marks a v j.succ)
  let state (v : RSPTagVertex r) (j : Fin 9) := orientedSourceTagState (s v) (label v j)
  let bank (i : Fin (r*r)) : Matrix (Qubits 9) (Qubits 9) ℂ :=
    orientationProduct (state ((rspTagVertexOrder r).symm i))
  have hTrace (i : Fin (r*r)) : (bank i).trace = 1 := by
    let v := (rspTagVertexOrder r).symm i
    change (∑ x : Qubits 9, ∏ j : Fin 9, state v j (x j) (x j)) = 1
    rw [← Fintype.prod_sum (fun (j : Fin 9) (b : Bool) => state v j b b)]
    have hOne (j : Fin 9) : (∑ b : Bool, state v j b b) = 1 :=
      orientedSourceTagState_trace (s v) (label v j)
    simp only [hOne,Finset.prod_const_one]
  have hPristine (i : Fin (r*r)) (hi : i ∉ D) : bank i = X.physicalBank marks a i := by
    let v := (rspTagVertexOrder r).symm i
    have hv : v ∉ marks := fun h => hi (Finset.mem_map.mpr ⟨v,h,(rspTagVertexOrder r).apply_symm_apply i⟩)
    have he : rspTagVertexOrder r v = i := (rspTagVertexOrder r).apply_symm_apply i
    have hLab : label v = X.labels marks a v := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [label,Fin.cons_zero] using (hLabels v hv).symm
      · simp only [label,Fin.cons_succ]
    have hEntry (p q : Qubits 9) := X.physicalBank_apply a v p q
    rw [he] at hEntry
    ext p q
    change (∏ j, orientedSourceTagState (s v) (label v j) (p j) (q j)) = _
    rw [hLab]
    exact (hEntry p q).symm
  have hBank (v : RSPTagVertex r) (p q : Qubits 9) : bank (rspTagVertexOrder r v) p q = ∏ j, state v j (p j) (q j) := by
    simp only [bank,Equiv.symm_apply_apply,orientationProduct,Matrix.of_apply]
  have h := X.signedCoreDensity_filledComputation marks a right trailing bank (fun i _ => hTrace i) hPristine state hBank
  simpa only [state,label,Fin.cons_zero,Fin.cons_succ] using h

end

end QSampVerif.HNTest.NativeLabel
