import Theorems.Lem_QSampVerif_RSPAdaptiveContinuationEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open scoped Matrix Classical

noncomputable section

/-- Any placement with an explicitly zero workspace realizes the same
effect on the retained input fibers, even if the rest of the incoming
source state is entangled with those retained coordinates. -/
theorem adaptiveZeroEffect_placed_fibers {m q n : ℕ} (E : Fin (m+q) ↪ Fin n)
    (steps : List (RoundStep (m+q))) (next : Transcript → Str) (accept : Transcript → Bool)
    (tr : Transcript) (ψ : QState n)
    (hZero : ∀ x : Qubits n, (x ∘ E ∘ Fin.natAdd m) ≠ (fun _ : Fin q => false) → ψ x = 0) :
    let old := (Fin.castLEEmb (Nat.le_add_right m q)).trans E
    runFrom (party next accept) (remapProver ⟨m+q,steps⟩ E) (some [true]) 0 steps.length tr ψ =
      ∑ s : Outside old → Bool, (quad (adaptiveZeroEffect steps next accept tr) (fun u =>
        ψ ((wireSubsetBasisEquiv old).symm (u,s)))).re := by
  intro old
  let A := wireSubsetBasisEquiv E
  let Z : Qubits q := fun _ => false
  let R := Outside E → Bool
  let parts : Qubits (m+q) ≃ Qubits m × Qubits q :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let B : Qubits n ≃ Qubits m × (Qubits q × R) := A.trans
    ((parts.prodCongr (Equiv.refl R)).trans (Equiv.prodAssoc _ _ _))
  have hFirst (x : Qubits n) : (B x).1 = x ∘ old := rfl
  have hSecond (x : Qubits n) : (B x).2 = (x ∘ E ∘ Fin.natAdd m,(A x).2) := rfl
  have hReplace (x : Qubits n) (u : Qubits m) : (B (Steane.replaceBits old x u)).2 = (B x).2 := by
    rw [hSecond,hSecond]
    apply Prod.ext
    · funext j
      apply Steane.replaceBits_outside
      rintro ⟨i,hi⟩
      have hEq := congrArg Fin.val (E.injective hi)
      change i.val = m+j.val at hEq
      omega
    · funext i
      apply Steane.replaceBits_outside
      rintro ⟨j,hj⟩
      exact i.property ⟨Fin.castAdd q j,hj⟩
  let F (s : R) (u : Qubits m) := ψ (B.symm (u,(Z,s)))
  let effect := adaptiveZeroEffect steps next accept tr
  have hState (s : R) : (fun y => ψ (A.symm (y,s))) = appendZeroState (F s) q := by
    funext y
    let x := A.symm (y,s)
    have hx : B x = ((y ∘ Fin.castAdd q),(y ∘ Fin.natAdd m,s)) := by
      change ((parts.prodCongr (Equiv.refl R)).trans (Equiv.prodAssoc _ _ _)) (A x) = _
      rw [show A x = (y,s) from A.apply_symm_apply _]
      rfl
    by_cases he : y ∘ Fin.natAdd m = Z
    · rw [appendZeroState,zeroState,if_pos he,mul_one]
      change ψ x = ψ (B.symm (y ∘ Fin.castAdd q,(Z,s)))
      rw [← he,← hx,B.symm_apply_apply]
    · have hWork : x ∘ E ∘ Fin.natAdd m = y ∘ Fin.natAdd m :=
        (congrArg Prod.fst (hSecond x)).symm.trans (congrArg (fun z => z.2.1) hx)
      change ψ x = appendZeroState (F s) q y
      rw [hZero x (fun hz => he (hWork.symm.trans hz)),appendZeroState,zeroState,if_neg he,mul_zero]
  have hL : runFrom (party next accept) (remapProver ⟨m+q,steps⟩ E) (some [true]) 0 steps.length tr ψ =
      ∑ s : R, (quad effect (F s)).re := by
    rw [runFrom_remapProver]
    apply Finset.sum_congr rfl
    intro s _
    rw [show (fun u => ψ ((wireSubsetBasisEquiv E).symm (u,s))) = _ from hState s]
    exact (adaptiveZeroEffect_run steps next accept tr (F s)).symm
  rw [hL]
  let π := wireSubsetSpectatorEquiv old B hFirst
  symm
  calc
    _ = ∑ s : Qubits q × R, (quad effect (fun u => ψ (B.symm (u,s)))).re := by
      simp_rw [wireSubsetSpectatorEquiv_slice old B hFirst hReplace]
      exact π.sum_comp (fun s : Qubits q × R => (quad effect (fun u => ψ (B.symm (u,s)))).re)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_single Z ?_ (fun h => (h (Finset.mem_univ Z)).elim)
      intro s _ hs
      apply Finset.sum_eq_zero
      intro rest _
      have hVec : (fun u => ψ (B.symm (u,(s,rest)))) = 0 := by
        funext u
        apply hZero
        intro he
        apply hs
        have h := B.apply_symm_apply (u,(s,rest))
        rw [show s = _ from (congrArg (fun z => z.2.1) h).symm]
        exact (congrArg Prod.fst (hSecond _)).trans he
      rw [hVec]
      simp [quad]

end

end QSampVerif.HNTest.NativeMeasurement
