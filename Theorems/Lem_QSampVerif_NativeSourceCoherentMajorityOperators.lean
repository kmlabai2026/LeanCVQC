import Theorems.Lem_QSampVerif_NativeSourceCoherentOrientationOperators
import Theorems.Lem_QSampVerif_NativeSourceMajorityInput

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Comp (r : ℕ) := RSPTagVertex r → Bool
private abbrev Tags (r : ℕ) := RSPTagVertex r × Fin 8 → Bool

/-- Preserve the full original source tag and workspace reference
when addressing the supplied computation qubits in native graph order. -/
def nativeSourceMajorityOperatorBasis (n r : ℕ) [NeZero r] :
    Comp r × (Qubits n × Tags r) ≃ Qubits n × (NativeSourceUnreadBank (r*r) 0 → Qubits 9) :=
  (Equiv.prodComm _ _).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.refl _).prodCongr (nativeSourceGraphTagBasis r).symm))

theorem nativeSourceCrossLinear_reindex {A B C I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (e : B ≃ A) (K L : I → Matrix C A ℂ) (ρ : Matrix A A ℂ) :
    nativeSourceCrossLinear K L ρ =
      nativeSourceCrossLinear (fun i => (K i).submatrix id e)
        (fun i => (L i).submatrix id e) (ρ.submatrix e e) := by
  simp only [nativeSourceCrossLinear_apply,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

/-- The actual signed source is a paired Kraus map on the original
supplied computation tensor and the original tag/workspace reference. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_filledComputation
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (bank : Fin (r*r) → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hTrace : ∀ i ∈ marks.map (rspTagVertexOrder r).toEmbedding, (bank i).trace = 1)
    (hPristine : ∀ i ∉ marks.map (rspTagVertexOrder r).toEmbedding, bank i = x.physicalBank marks a i)
    (state : RSPTagVertex r → Fin 9 → Matrix Bool Bool ℂ)
    (hBankProduct : ∀ v x y, bank (rspTagVertexOrder r v) x y = ∏ j, state v j (x j) (y j)) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis n r
    let left := fun p => (nativeSourceOrientationPathOperator x.calls D I x.defect x.copied trailing p).submatrix id E
    let adj := fun p => (nativeSourceOrientationPathOperator x.calls D I right x.copied trailing p).submatrix id E
    let tags := orientationProduct (fun p : RSPTagVertex r × Fin 8 => state p.1 p.2.succ)
    let comp := orientationProduct (fun v => state v 0)
    x.signedCoreDensity marks a right trailing = nativeSourceCrossLinear left adj (comp ⊗ₖ (x.input ⊗ₖ tags)) := by
  intro D E left adj tags comp
  rw [x.signedCoreDensity_filledPathOperators marks a right trailing bank hTrace hPristine, nativeSourceCrossLinear_reindex E]
  have hBank := nativeSourceGraphTagBasis_product r bank state hBankProduct
  change (nativeSourceUnreadBankInput bank 0).submatrix (nativeSourceGraphTagBasis r).symm
    (nativeSourceGraphTagBasis r).symm = tags ⊗ₖ comp at hBank
  have hInput : (x.input ⊗ₖ nativeSourceUnreadBankInput bank 0).submatrix E E =
      comp ⊗ₖ (x.input ⊗ₖ tags) := by
    ext ⟨u,m,f⟩ ⟨v,p,g⟩
    let e := (nativeSourceGraphTagBasis r).symm
    let source := nativeSourceUnreadBankInput bank 0
    have h : source (e (f,u)) (e (g,v)) = tags f g * comp u v := congrFun (congrFun hBank (f,u)) (g,v)
    change x.input m p * source (e (f,u)) (e (g,v)) = comp u v * (x.input m p * tags f g)
    rw [h]
    ring
  rw [hInput]

/-- The actual signed source is a paired Kraus map on the original
supplied computation tensor and the original tag/workspace reference. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_sharedComputation
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis n r
    let left := fun p => (nativeSourceOrientationPathOperator x.calls D I x.defect x.copied trailing p).submatrix id E
    let adj := fun p => (nativeSourceOrientationPathOperator x.calls D I right x.copied trailing p).submatrix id E
    let state (v : RSPTagVertex r) (j : Fin 9) := orientedSourceTagState (x.orientation marks v) (x.labels marks a v j)
    let tags := orientationProduct (fun p : RSPTagVertex r × Fin 8 => state p.1 p.2.succ)
    let comp := orientationProduct (fun v => state v 0)
    x.signedCoreDensity marks a right trailing = nativeSourceCrossLinear left adj (comp ⊗ₖ (x.input ⊗ₖ tags)) := by
  refine x.signedCoreDensity_filledComputation marks a right trailing (x.physicalBank marks a) ?_
    (fun _ _ => rfl) (fun v j => orientedSourceTagState (x.orientation marks v) (x.labels marks a v j))
    (x.physicalBank_apply a)
  intro i hi
  change Matrix.trace (if i ∈ marks.map (rspTagVertexOrder r).toEmbedding then _ else _ :
    Matrix (Qubits 9) (Qubits 9) ℂ) = 1
  rw [if_pos hi]
  exact sourceBankState_trace _ _

end

end QSampVerif.HNTest.NativeLabel
