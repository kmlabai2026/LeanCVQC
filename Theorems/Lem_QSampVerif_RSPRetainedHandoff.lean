import Theorems.Lem_QSampVerif_RSPIdealRoutedComputation
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect
import Theorems.Lem_QSampVerif_NativeAdaptivePlacement

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

/-- Tracing first to the interpreter data and then to selected output
wires agrees with tracing directly to those same physical wires. -/
theorem referenceMarginal_trans {m n k : ℕ} (outer : Fin n ↪ Fin m) (inner : Fin k ↪ Fin n)
    (D : Matrix (Qubits m) (Qubits m) ℂ) :
    referenceMarginal inner (referenceMarginal outer D) = referenceMarginal (inner.trans outer) D := by
  let outerSplit := wireSubsetBasisEquiv outer
  let innerSplit := wireSubsetBasisEquiv inner
  let w := inner.trans outer
  let split := wireSubsetBasisEquiv w
  let A := {j : Fin n // j ∉ Set.range inner} → Bool
  let B := {j : Fin m // j ∉ Set.range outer} → Bool
  let C := {j : Fin m // j ∉ Set.range w} → Bool
  let nested : Qubits m ≃ Qubits k × (A × B) :=
    (outerSplit.trans (innerSplit.prodCongr (Equiv.refl B))).trans (Equiv.prodAssoc _ _ _)
  let z : Qubits k := fun _ => false
  let q (s : C) := (nested (split.symm (z, s))).2
  have hReplace (x : Qubits m) (u : Qubits k) : nested (Steane.replaceBits w x u) = (u, (nested x).2) := by
    apply Prod.ext
    · funext i
      exact Steane.replaceBits_inside _ _ _ _
    · apply Prod.ext
      · funext i
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => i.property ⟨j, outer.injective hj⟩)
      · funext i
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => i.property ⟨inner j, hj⟩)
  have hTransport (u : Qubits k) (s : C) : nested (split.symm (u, s)) = (u, q s) := by
    have hX : Steane.replaceBits w (split.symm (z, s)) u = split.symm (u, s) := by
      apply split.injective
      rw [split.apply_symm_apply]
      apply Prod.ext
      · funext i
        exact Steane.replaceBits_inside _ _ _ _
      · funext i
        exact (Steane.replaceBits_outside _ _ _ _ i.property).trans
          (congrFun (congrArg Prod.snd (split.apply_symm_apply (z, s))) i)
    rw [← hX, hReplace]
  have hInj : Function.Injective q := by
    intro a b h
    exact congrArg Prod.snd (split.symm.injective (nested.injective
      ((hTransport z a).trans ((congrArg (fun c => (z, c)) h).trans (hTransport z b).symm))))
  have hSurj : Function.Surjective q := by
    intro a
    let x := nested.symm (z, a)
    have hP : (split x).1 = z := congrArg Prod.fst (nested.apply_symm_apply (z, a))
    let s := (split x).2
    refine ⟨s, ?_⟩
    have hX : split.symm (z, s) = x := by rw [← hP]; exact split.symm_apply_apply x
    change (nested (split.symm (z, s))).2 = a
    rw [hX]
    exact congrArg Prod.snd (nested.apply_symm_apply (z, a))
  let eq := Equiv.ofBijective q ⟨hInj, hSurj⟩
  ext u v
  let term (s : A × B) := D (nested.symm (u, s)) (nested.symm (v, s))
  change (∑ a : A, ∑ b : B, term (a, b)) = ∑ s : C, D (split.symm (u, s)) (split.symm (v, s))
  rw [← Fintype.sum_prod_type]
  trans ∑ s : C, term (eq s)
  · exact (eq.sum_comp term).symm
  · apply Finset.sum_congr rfl
    intro s _
    have h (u : Qubits k) : split.symm (u, s) = nested.symm (u, eq s) :=
      nested.injective ((hTransport u s).trans (nested.apply_symm_apply (u, eq s)).symm)
    dsimp only [term]
    rw [← h u, ← h v]

/-- The sum over the unchanged spectator fibers is exactly the trace of the
local effect against the ordered reduced density matrix. -/
theorem referenceMarginal_quad_trace {m k : ℕ} (e : Fin k ↪ Fin m)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (∑ s : {j : Fin m // j ∉ Set.range e} → Bool, quad M (fun u => ψ (split.symm (u, s)))) =
      (M * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace := by
  let split := wireSubsetBasisEquiv e
  let Spectators := {j : Fin m // j ∉ Set.range e} → Bool
  let φ (s : Spectators) (u : Qubits k) := ψ (split.symm (u, s))
  let term (s : Spectators) (u v : Qubits k) := M u v * (φ s v * star (φ s u))
  change (∑ s : Spectators, quad M (φ s)) = _
  have hExpand (s : Spectators) : quad M (φ s) = ∑ u, ∑ v, term s u v := by
    change (∑ u : Qubits k, star (φ s u) * ∑ v : Qubits k, M u v * φ s v) = _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    unfold term
    ring
  simp only [hExpand]
  calc
    (∑ s, ∑ u, ∑ v, term s u v) = ∑ u, ∑ v, ∑ s, term s u v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = _ := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, referenceMarginal, Matrix.of_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      rfl

private theorem quad_trace_outer {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (v : QState k) :
    (M * Matrix.vecMulVec v (star v)).trace = quad M v := by
  change (∑ i : Qubits k, ∑ j : Qubits k, M i j * (v j * star (v i))) =
    ∑ i : Qubits k, star (v i) * ∑ j : Qubits k, M i j * v j
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Any adaptive native continuation on the retained wires has exactly the
probability determined by its ordered input marginal. -/
theorem runFrom_fiber_mass (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
      runFrom (party next accept) P (some [true]) i k tr (fun u => ψ (split.symm (u, s)))) =
      ((adaptiveEffect P next accept i k tr) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  dsimp only
  simp_rw [runFrom_eq_adaptiveEffect]
  rw [← Complex.re_sum, referenceMarginal_quad_trace]

/-- A conditional rank-one input marginal feeds the same adaptive MBQC
continuation as its normalized computation vector, with the original
prefix Born mass. -/
theorem runFrom_fiber_rankOne (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript)
    (ψ : QState m) (base : QState P.n) (weight : ℝ)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec base (star base)) :
    let split := wireSubsetBasisEquiv e
    (∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
      runFrom (party next accept) P (some [true]) i k tr (fun u => ψ (split.symm (u, s)))) =
      weight * runFrom (party next accept) P (some [true]) i k tr base := by
  dsimp only
  rw [runFrom_fiber_mass, hMarginal, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, quad_trace_outer,
      runFrom_eq_adaptiveEffect, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The actual native continuation on placed memory uses precisely the
ordered input marginal, even though the earlier state includes the source
and Bell interpreter's entire spectator memory. -/
theorem runFrom_placed_marginal (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState m) :
    runFrom (party next accept) (remapProver P e) (some [true]) i k tr ψ =
      ((adaptiveEffect P next accept i k tr) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [runFrom_remapProver, runFrom_fiber_mass]

/-- A prefix branch with the stated ideal conditional marginal has the same
weight-scaled probability in the literal appended MBQC round sequence. -/
theorem runFrom_placed_rankOne_after_prefix (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (front : List (RoundStep m)) (next : Transcript → Str) (accept : Transcript → Bool)
    (k : ℕ) (tr : Transcript) (ψ : QState m) (base : QState P.n) (weight : ℝ)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec base (star base)) :
    runFrom (party next accept) ⟨m, front ++ (remapProver P e).steps⟩
      (some [true]) front.length k tr ψ =
      weight * runFrom (party next accept) P (some [true]) 0 k tr base := by
  have hPrefix := runFrom_after_prefix (remapProver P e) front next accept 0 k tr ψ
  rw [Nat.add_zero] at hPrefix
  rw [hPrefix, runFrom_remapProver]
  exact runFrom_fiber_rankOne P e next accept 0 k tr ψ base weight hMarginal

end

end QSampVerif.HNTest.NativeMeasurement
