import Theorems.Lem_QSampVerif_RSPAdaptiveContinuationEffect
import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open scoped Matrix Classical

noncomputable section

/-- A placed effect on an explicitly zero workspace pulls back to the
same effect on the retained input fibers. -/
theorem trace_placedZero_fibers {m q n : ℕ} (E : Fin (m+q) ↪ Fin n)
    (M : Matrix (Qubits (m+q)) (Qubits (m+q)) ℂ) (ψ : QState n)
    (hZero : ∀ x : Qubits n, (x ∘ E ∘ Fin.natAdd m) ≠ (fun _ : Fin q => false) → ψ x = 0) :
    let old := (Fin.castLEEmb (Nat.le_add_right m q)).trans E
    let insert := zeroAppendMatrix m q
    (M * referenceMarginal E (Matrix.vecMulVec ψ (star ψ))).trace.re =
      ∑ s : Outside old → Bool, (quad (insertᴴ*M*insert) (fun u =>
        ψ ((wireSubsetBasisEquiv old).symm (u,s)))).re := by
  intro old insert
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
  let effect := insertᴴ * M * insert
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
  have hL : (M * referenceMarginal E (Matrix.vecMulVec ψ (star ψ))).trace.re =
      ∑ s : R, (quad effect (F s)).re := by
    rw [← referenceMarginal_quad_trace,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [hState s,← zeroAppendMatrix_mulVec]
    unfold effect quad
    simp only [insert,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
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

/-- The effect for the native continuation with zero workspace depends
only on the retained input fibers of the original state. -/
theorem adaptiveZeroEffect_placed_fibers {m q n : ℕ} (E : Fin (m+q) ↪ Fin n)
    (steps : List (RoundStep (m+q))) (next : Transcript → Str) (accept : Transcript → Bool)
    (tr : Transcript) (ψ : QState n)
    (hZero : ∀ x : Qubits n, (x ∘ E ∘ Fin.natAdd m) ≠ (fun _ : Fin q => false) → ψ x = 0) :
    let old := (Fin.castLEEmb (Nat.le_add_right m q)).trans E
    runFrom (party next accept) (remapProver ⟨m+q,steps⟩ E) (some [true]) 0 steps.length tr ψ =
      ∑ s : Outside old → Bool, (quad (adaptiveZeroEffect steps next accept tr) (fun u =>
        ψ ((wireSubsetBasisEquiv old).symm (u,s)))).re := by
  intro old
  rw [runFrom_placed_marginal]
  exact trace_placedZero_fibers E (adaptiveEffect ⟨m+q,steps⟩ next accept 0 steps.length tr) ψ hZero

/-- Adding fresh spectator wires leaves every retained-reference effect
unchanged, including the off-diagonal terms of its reference fibers. -/
theorem appendZeroState_retainedEffectFibers {n k : ℕ} (e : Fin k ↪ Fin n) (scratch : ℕ)
    (effect : Matrix (Qubits k) (Qubits k) ℂ) (ψ : QState n) :
    let placed := e.trans (Fin.castLEEmb (Nat.le_add_right n scratch))
    (∑ s : Outside placed → Bool, (quad effect (fun u => appendZeroState ψ scratch
      ((wireSubsetBasisEquiv placed).symm (u,s)))).re) =
      ∑ s : Outside e → Bool, (quad effect (fun u => ψ ((wireSubsetBasisEquiv e).symm (u,s)))).re := by
  intro placed
  let R := Outside e → Bool
  let A := wireSubsetBasisEquiv e
  let parts : Qubits (n+scratch) ≃ Qubits n × Qubits scratch :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let B : Qubits (n+scratch) ≃ Qubits k × (R × Qubits scratch) := parts.trans
    ((A.prodCongr (Equiv.refl (Qubits scratch))).trans (Equiv.prodAssoc _ _ _))
  have hFirst (x : Qubits (n+scratch)) : (B x).1 = x ∘ placed := rfl
  have hSecond (x : Qubits (n+scratch)) : (B x).2 = ((A (x ∘ Fin.castAdd scratch)).2,x ∘ Fin.natAdd n) := rfl
  have hReplace (x : Qubits (n+scratch)) (u : Qubits k) :
      (B (Steane.replaceBits placed x u)).2 = (B x).2 := by
    rw [hSecond,hSecond]
    apply Prod.ext
    · funext i
      apply Steane.replaceBits_outside
      rintro ⟨j,hj⟩
      exact i.property ⟨j,Fin.ext (congrArg (fun b : Fin (n+scratch) => b.val) hj)⟩
    · funext i
      apply Steane.replaceBits_outside
      rintro ⟨j,hj⟩
      have hEq := congrArg Fin.val hj
      change (e j).val = n+i.val at hEq
      have := (e j).isLt
      omega
  let mass (s : R × Qubits scratch) := (quad effect (fun u => appendZeroState ψ scratch (B.symm (u,s)))).re
  let π := wireSubsetSpectatorEquiv placed B hFirst
  have hAt (u : Qubits k) (s : R) (z : Qubits scratch) :
      appendZeroState ψ scratch (B.symm (u,(s,z))) = ψ (A.symm (u,s)) * zeroState scratch z := by
    let x := B.symm (u,(s,z))
    have hx : B x = (u,(s,z)) := B.apply_symm_apply _
    have hP : x ∘ Fin.castAdd scratch = A.symm (u,s) := by
      apply A.injective
      rw [A.apply_symm_apply]
      exact Prod.ext (congrArg (fun b : Qubits k × (R × Qubits scratch) => b.1) hx)
        ((congrArg Prod.fst (hSecond x)).symm.trans (congrArg (fun b => b.2.1) hx))
    have hS : x ∘ Fin.natAdd n = z := (congrArg Prod.snd (hSecond x)).symm.trans (congrArg (fun b => b.2.2) hx)
    change appendZeroState ψ scratch x = _
    rw [appendZeroState,hP,hS]
  calc
    _ = ∑ s : R × Qubits scratch, mass s := by
      simp_rw [wireSubsetSpectatorEquiv_slice placed B hFirst hReplace]
      exact π.sum_comp mass
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      let z : Qubits scratch := fun _ => false
      have hMass (s' : Qubits scratch) : mass (s,s') =
          if s' = z then (quad effect (fun u => ψ (A.symm (u,s)))).re else 0 := by
        unfold mass
        simp only [hAt,zeroState]
        split
        · simp
        · simp only [mul_zero]
          change (quad effect (0 : QState k)).re = 0
          simp [quad]
      simp only [hMass]
      rw [Finset.sum_eq_single z]
      · simp [A]
      · intro w _ hw
        rw [if_neg hw]
      · intro hz
        exact (hz (Finset.mem_univ z)).elim

end

end QSampVerif.HNTest.NativeMeasurement
