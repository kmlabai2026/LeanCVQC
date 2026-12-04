import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceMajorityPlacement

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

/-- The original retained square supplies the graph from its literal
prefix. Every unused source position has its original address in the
unchanged reference. -/
def nativeSourceGraphPrefixAddresses {r m : ℕ} [NeZero r] (hSize : m ≤ r*r) :
    Fin m ⊕ Fin (r*r-m) ≃ RSPTagVertex r :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hSize))).trans (rspTagVertexOrder r).symm

@[simp] theorem nativeSourceGraphPrefixAddresses_active {r m : ℕ} [NeZero r] (hSize : m ≤ r*r)
    (i : Fin m) : rspTagVertexOrder r (nativeSourceGraphPrefixAddresses hSize (.inl i)) = i.castLE hSize := by
  change rspTagVertexOrder r ((rspTagVertexOrder r).symm _) = _
  rw [Equiv.apply_symm_apply]
  exact Fin.ext rfl

/-- Place the actual retained square on the original graph chart,
carrying its unused computation sites together with the entire
original source reference. -/
def mbqcOriginalSourcePrefixBasis (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r]
    (hSize : mbqcPlanVertices plans ≤ r*r) (S : Type*) :
    MBQCOriginalRosterBasis plans (Qubits (r*r-mbqcPlanVertices plans) × S) 0 ≃
      (RSPTagVertex r → Bool) × S :=
  let m := mbqcPlanVertices plans
  let sites := nativeSourceGraphPrefixAddresses hSize
  let A := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin (r*r-m)) Bool).symm
  let B := A.trans (Equiv.arrowCongr sites (Equiv.refl Bool))
  (mbqcOriginalRosterInputEquiv plans _).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (B.prodCongr (Equiv.refl S)))

/-- Split the supplied square using the physical prefix and keep all
unused source states in the reference. This equality includes
every original copy, every original source vertex, and arbitrary
correlated memory beyond them. -/
theorem mbqcOriginalSourcePrefixBasis_product
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSize : mbqcPlanVertices plans ≤ r*r)
    {S : Type*} (ρ : Matrix S S ℂ) (bank : RSPTagVertex r → Matrix Bool Bool ℂ) :
    let addr := nativeSourceGraphPrefixAddresses hSize
    let E := mbqcOriginalSourcePrefixBasis plans hSize S
    let C := mbqcOriginalRosterInputEquiv plans (Qubits (r*r-mbqcPlanVertices plans) × S)
    (orientationProduct bank ⊗ₖ ρ).submatrix E E =
      (orientationProduct (fun i : Fin (mbqcPlanVertices plans) => bank (addr (.inl i))) ⊗ₖ
        (orientationProduct (fun i : Fin (r*r-mbqcPlanVertices plans) => bank (addr (.inr i))) ⊗ₖ ρ)).submatrix C C := by
  intro addr E C
  ext u v
  let A := (Equiv.sumArrowEquivProdArrow (Fin (mbqcPlanVertices plans)) (Fin (r*r-mbqcPlanVertices plans)) Bool).symm
  let key (w : RSPTagVertex r) := bank w ((E u).1 w) ((E v).1 w)
  have hJoin (z : MBQCOriginalRosterBasis plans (Qubits (r*r-mbqcPlanVertices plans) × S) 0)
      (i : Fin (mbqcPlanVertices plans) ⊕ Fin (r*r-mbqcPlanVertices plans)) :
      (E z).1 (addr i) = A ((C z).1,(C z).2.1) i := by
    change A ((C z).1,(C z).2.1) (addr.symm (addr i)) = _
    rw [Equiv.symm_apply_apply]
  have hProd : (∏ w : RSPTagVertex r, key w) =
      (∏ i : Fin (mbqcPlanVertices plans), bank (addr (.inl i)) ((C u).1 i) ((C v).1 i)) *
        (∏ j : Fin (r*r-mbqcPlanVertices plans), bank (addr (.inr j)) ((C u).2.1 j) ((C v).2.1 j)) := by
    rw [← addr.prod_comp key,Fintype.prod_sum_type]
    simp only [key,hJoin]
    rfl
  change (∏ w, key w) * ρ (C u).2.2 (C v).2.2 =
    (∏ i : Fin (mbqcPlanVertices plans), bank (addr (.inl i)) ((C u).1 i) ((C v).1 i)) *
      ((∏ i : Fin (r*r-mbqcPlanVertices plans), bank (addr (.inr i)) ((C u).2.1 i) ((C v).2.1 i)) *
        ρ (C u).2.2 (C v).2.2)
  rw [hProd,mul_assoc]

end

end QSampVerif.HNTest.NativeLabel
