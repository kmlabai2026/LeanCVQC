import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalPads
import Theorems.Lem_QSampVerif_NativeMBQCDiscardedResource
import Theorems.Lem_QSampVerif_ProtocolOriginalPreparationTerminalChart

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private abbrev DiscardedRows {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

private noncomputable def terminalSelectionIndex {A I : Type*} (e : A ↪ I) : DiscardedRows e ⊕ A ≃ I :=
  (Equiv.sumComm _ _).trans (((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl fun j => j ∈ Set.range e))

/-- Split the actual original terminal registers by the disclosed leaf
embedding, retaining every discarded row and the complete reference. -/
noncomputable def mbqcOriginalTerminalSelectionBasis {A I : Type*} (e : A ↪ I) (S : Type*) :
    ((I → Bool) × S) ≃ ((DiscardedRows e → Bool) × ((A → Bool) × S)) :=
  ((((Equiv.arrowCongr (terminalSelectionIndex e).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _))

theorem mbqcOriginalTerminalSelectionBasis_selected {A I S : Type*} (e : A ↪ I) (z : (I → Bool) × S) (a : A) :
    (mbqcOriginalTerminalSelectionBasis e S z).2.1 a = z.1 (e a) := rfl


/-- Separate the original terminal binary key into the discarded slots
and the original disclosed-key order, preserving both coordinate sets. -/
noncomputable def mbqcOriginalTerminalSelectionKeys {A I : Type*} (e : A ↪ I) :
    (I → ZMod 2 × ZMod 2) ≃ (DiscardedRows e → ZMod 2 × ZMod 2) × (A → ZMod 2 × ZMod 2) :=
  (Equiv.arrowCongr (terminalSelectionIndex e).symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem mbqcOriginalTerminalSelectionKeys_apply {A I : Type*} (e : A ↪ I) (key : I → ZMod 2 × ZMod 2) :
    mbqcOriginalTerminalSelectionKeys e key = (fun v => key v.val,fun a => key (e a)) := rfl

/-- The binary pad at every selected actual leaf row is the restriction
of the original terminal key; every complementary pad is carried on
its separate original terminal coordinate. -/
theorem mbqcOriginalTerminalBankPauli_selection {A I S : Type*} [Fintype A] [Fintype I]
    (e : A ↪ I) (key : I → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ) :
    let D := DiscardedRows e
    let _ : Fintype D := Fintype.ofFinite _
    let F := mbqcOriginalTerminalSelectionBasis e S
    let outer := rowTensor (fun i : D => pauliX ^ (key i.val).1.val * pauliZ ^ (key i.val).2.val)
    let keep := mbqcOriginalTerminalBankPauli (fun a => key (e a)) aux
    mbqcOriginalTerminalBankPauli key aux = (outer ⊗ₖ keep).submatrix F F := by
  intro D _ F outer keep
  ext ⟨u,s⟩ ⟨v,t⟩
  let M (i : I) := pauliX ^ (key i).1.val * pauliZ ^ (key i).2.val
  let term (i : I) := M i (u i) (v i)
  change (∏ i, term i) * aux s t = (∏ i : D, term i.val) * ((∏ a : A, term (e a)) * aux s t)
  have hReindex : (∏ i, term i) = (∏ i : D, term i.val) * ∏ a : A, term (e a) := by
    calc
      _ = ∏ j : D ⊕ A, term (terminalSelectionIndex e j) := ((terminalSelectionIndex e).prod_comp term).symm
      _ = _ := Fintype.prod_sum_type _
  rw [hReindex,mul_assoc]

/-- Discarded terminal rows become basis labels of the joint outer
operator while its selected coordinates keep exactly their original
leaf order. The replacement preserves the joint Kraus inequality. -/
theorem mbqcOriginalTerminalSelectedResidual_jointKraus {H A I S O : Type*}
    [Fintype H] [Fintype A] [Fintype I] [Fintype S] [Fintype O] [DecidableEq S]
    (e : A ↪ I) (G : H → Matrix O ((I → Bool) × S) ℂ) (hG : (∑ h, (G h)ᴴ * G h) ≤ 1) :
    let F := mbqcOriginalTerminalSelectionBasis e S
    let K h := (G h).submatrix id F.symm
    (∑ h : H, ∑ z : (DiscardedRows e → Bool),
      (discardedResourceResidual (K h) z)ᴴ * discardedResourceResidual (K h) z) ≤ 1 := by
  intro F K
  have hK : (∑ h, (K h)ᴴ * K h) ≤ 1 := by
    have hTerm (h : H) : (K h)ᴴ * K h = ((G h)ᴴ * G h).submatrix F.symm F.symm := by
      simp only [K,Matrix.conjTranspose_submatrix]
      exact (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm
    have hSum : (∑ h : H, (G h)ᴴ * G h).submatrix F.symm F.symm =
        ∑ h : H, ((G h)ᴴ * G h).submatrix F.symm F.symm := by
      ext a b
      simp only [Matrix.submatrix_apply,Matrix.sum_apply]
    simp only [hTerm,← hSum]
    apply Matrix.le_iff.mpr
    let T := ∑ h, (G h)ᴴ * G h
    have hMatrix : (1-T).submatrix F.symm F.symm = (1 : Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ).submatrix F.symm F.symm -
        T.submatrix F.symm F.symm := rfl
    rw [Matrix.submatrix_one_equiv] at hMatrix
    exact hMatrix ▸ (Matrix.le_iff.mp hG).submatrix F.symm
  exact discardedResourceResidual_jointKraus K hK

end QSampVerif
