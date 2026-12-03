import Theorems.Lem_QSampVerif_MBQCCopyOutputMarginal

set_option autoImplicit false

namespace QSampVerif.MBQCCopyOutputMarginal

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement
open scoped Matrix Classical

noncomputable section

variable {K T A : ℕ} {rows kept : Fin K → ℕ}

def outputSubrows (order : Fin T ≃ (j : Fin K) × Fin (rows j))
    (suborder : Fin A ≃ (j : Fin K) × Fin (kept j)) (pick : ∀ j, Fin (kept j) ↪ Fin (rows j)) : Fin A ↪ Fin T where
  toFun i := order.symm ⟨(suborder i).1,pick (suborder i).1 (suborder i).2⟩
  inj' := by
    intro i j h
    apply suborder.injective
    have hPair := order.symm.injective h
    generalize hi : suborder i = a at hPair ⊢
    generalize hj : suborder j = b at hPair ⊢
    obtain ⟨s,x⟩ := a
    obtain ⟨t,y⟩ := b
    have he := congrArg Sigma.fst hPair
    change s = t at he
    subst t
    exact congrArg (Sigma.mk s) ((pick s).injective (eq_of_heq (Sigma.mk.inj hPair).2))

theorem outputSubrows_basis (order : Fin T ≃ (j : Fin K) × Fin (rows j))
    (suborder : Fin A ≃ (j : Fin K) × Fin (kept j)) (pick : ∀ j, Fin (kept j) ↪ Fin (rows j))
    (x : Qubits T) (j : Fin K) :
    outputBasis suborder (x ∘ outputSubrows order suborder pick) j = outputBasis order x j ∘ pick j := by
  funext r
  change (fun p : (j : Fin K) × Fin (kept j) => x (order.symm ⟨p.1,pick p.1 p.2⟩)) (suborder (suborder.symm ⟨j,r⟩)) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Retain just the selected resource rows in each independent prepared
output, tracing out the unused rows in the same global physical order. -/
theorem outputProduct_reduced (order : Fin T ≃ (j : Fin K) × Fin (rows j))
    (suborder : Fin A ≃ (j : Fin K) × Fin (kept j)) (pick : ∀ j, Fin (kept j) ↪ Fin (rows j))
    (full : ∀ j, QState (rows j)) (target : ∀ j, QState (kept j)) (rest : ∀ j, QState (rows j))
    (hFactor : ∀ j x, full j x = target j (x ∘ pick j) * rest j x)
    (hRest : ∀ j (x y : Qubits (rows j)), (∀ w, w ∉ Set.range (pick j) → x w = y w) → rest j x = rest j y)
    (hFull : ∀ j, bornWeight (full j) = 1) (hTarget : ∀ j, bornWeight (target j) = 1) :
    referenceMarginal (outputSubrows order suborder pick) (Matrix.vecMulVec (outputProduct order full) (star (outputProduct order full))) =
      Matrix.vecMulVec (outputProduct suborder target) (star (outputProduct suborder target)) := by
  let e := outputSubrows order suborder pick
  let keptState := outputProduct suborder target
  let spare := outputProduct order rest
  let complete := outputProduct order full
  have hState (x : Qubits T) : complete x = keptState (x ∘ e) * spare x := by
    simp only [complete,keptState,spare,outputProduct,hFactor,outputSubrows_basis,Finset.prod_mul_distrib,e]
  have hSpare (x : Qubits T) (i : Fin A) (b : Bool) : spare (Function.update x (e i) b) = spare x := by
    unfold spare outputProduct
    apply Finset.prod_congr rfl
    intro j _
    apply hRest j
    intro w hw
    change Function.update x (e i) b (order.symm ⟨j,w⟩) = x (order.symm ⟨j,w⟩)
    refine Function.update_of_ne (fun he => hw ?_) _ _
    have hp : (⟨j,w⟩ : (j : Fin K) × Fin (rows j)) = ⟨(suborder i).1,pick (suborder i).1 (suborder i).2⟩ := order.symm.injective he
    generalize hk : suborder i = located at hp
    obtain ⟨k,r⟩ := located
    have hj := congrArg Sigma.fst hp
    change j = k at hj
    subst k
    exact ⟨r,(eq_of_heq (Sigma.mk.inj hp).2).symm⟩
  change referenceMarginal e (Matrix.vecMulVec complete (star complete)) = _
  rw [referenceMarginal_of_product e keptState spare complete hState hSpare (outputProduct_normalized _ _ hTarget),
    show bornWeight complete = 1 from outputProduct_normalized _ _ hFull]
  simp [keptState]

end

end QSampVerif.MBQCCopyOutputMarginal
