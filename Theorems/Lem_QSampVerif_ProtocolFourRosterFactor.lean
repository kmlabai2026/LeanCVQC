import Theorems.Lem_QSampVerif_RSPPureMarginalFactor
import Theorems.Lem_QSampVerif_MBQCCopyOutputMarginal
import Theorems.Lem_QSampVerif_DistillationAcceptedTree

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity PauliBinary Distillation MBQCCopyOutputMarginal
open scoped Classical Matrix

noncomputable section

/-- An ordered, pure resource marginal gives the exact physical forest
input on the original addressed jobs, with an arbitrary factor on all
other wires. The only reindexing is the verified order of the same
selected leaves and within-leaf coordinates. -/
theorem resourceRoster_factor_of_marginal {J : Type} [Fintype J] {copies width : J → ℕ}
    {K active ambient : ℕ} (leaf : Fin K ≃ (j : J) × Fin (copies j))
    (suborder : Fin active ≃ (l : Fin K) × Fin (width (leaf l).1))
    (out : Fin active ↪ Fin ambient) (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (hPlace : ∀ l q, out (suborder.symm ⟨l,q⟩) = place ⟨(leaf l).1,((leaf l).2,q)⟩)
    (columns : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ)
    (hColumns : ∀ j l, vectorWeight (columns j l) = 1)
    (ψ : QState ambient) (w : ℂ) :
    let cipher (l : Fin K) : QState (width (leaf l).1) :=
      columns (leaf l).1 (leaf l).2 ∘ (bitsEquiv _).symm
    let ket := outputProduct suborder cipher
    referenceMarginal out (Matrix.vecMulVec ψ (star ψ)) = w • Matrix.vecMulVec ket (star ket) →
    ∃ ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ,
      ∀ x : Qubits ambient,
        ψ x = (∏ j, ∏ l, columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩)))) *
          ref (fun i => x i.val) := by
  intro cipher ket hMarginal
  have hNorm (l : Fin K) : bornWeight (cipher l) = 1 :=
    (Equiv.sum_comp (bitsEquiv (width (leaf l).1)).symm (fun u => ‖columns (leaf l).1 (leaf l).2 u‖ ^ 2)).trans
      (hColumns (leaf l).1 (leaf l).2)
  have hKetNorm : bornWeight ket = 1 := outputProduct_normalized suborder cipher hNorm
  have hKet : ∃ u, ket u ≠ 0 := by
    by_contra! h
    simp [bornWeight,h] at hKetNorm
  obtain ⟨ref,hFactor⟩ := referenceMarginal_rankOne_factor out ψ ket w hKet hMarginal
  have hRange : Set.range out = Set.range place := by
    ext i
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨⟨l,q⟩,rfl⟩ := suborder.symm.surjective u
      exact ⟨⟨(leaf l).1,((leaf l).2,q)⟩,(hPlace l q).symm⟩
    · rintro ⟨⟨j,l,q⟩,rfl⟩
      have h (u : (j : J) × Fin (copies j)) (lift : Fin (width u.1)) :
          place ⟨u.1,(u.2,lift)⟩ ∈ Set.range out := by
        obtain ⟨a,rfl⟩ := leaf.surjective u
        exact ⟨suborder.symm ⟨a,lift⟩,hPlace a lift⟩
      exact h ⟨j,l⟩ q
  let C := wireSubsetBasisEquiv out
  let ref' (s : {i : Fin ambient // i ∉ Set.range place} → Bool) :=
    ref (fun q => s ⟨q.val,hRange ▸ q.property⟩)
  refine ⟨ref',fun x => ?_⟩
  have hC (l : Fin K) : outputBasis suborder (C x).1 l = fun q => x (place ⟨(leaf l).1,((leaf l).2,q)⟩) := by
    funext q
    change x (out (suborder.symm ⟨l,q⟩)) = _
    rw [hPlace]
  have hProduct : ket (C x).1 =
      ∏ j, ∏ l, columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩))) := by
    unfold ket outputProduct
    simp only [hC,cipher,Function.comp_apply]
    rw [Equiv.prod_comp leaf (fun a : (j : J) × Fin (copies j) =>
      columns a.1 a.2 ((bitsEquiv (width a.1)).symm (fun q => x (place ⟨a.1,(a.2,q)⟩))))]
    rw [Fintype.prod_sigma]
  exact (hFactor x).trans (congrArg (fun z : ℂ => z * ref (C x).2) hProduct)

end

end QSampVerif.HNTest.NativeMeasurement
