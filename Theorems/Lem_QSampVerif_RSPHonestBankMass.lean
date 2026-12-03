import Theorems.Lem_QSampVerif_RSPHonestTapeProduct
import Theorems.Lem_QSampVerif_RealGateCompilation

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

/-- Every ordered attempt coordinate in one simultaneous embedding into the
persistent register. The Bell interpreter uses an ordered subset of this bank. -/
def HonestRSPSchedule.allAttemptWires : Fin (d.attempts * d.attempt.n) ↪ Fin (d.tag.width A) :=
  finProdFinEquiv.symm.toEmbedding.trans {
    toFun := fun p => d.attemptWire A p.1 p.2
    inj' := by
      intro p q h
      have hIdx : p.1 = q.1 := by
        by_contra hNe
        exact d.attemptWire_disjoint A p.1 q.1 hNe p.2 q.2 h
      apply Prod.ext hIdx
      exact (d.attemptWire A p.1).injective (h.trans (congrArg (fun k => d.attemptWire A k q.2) hIdx).symm) }

private theorem allAttemptWires_at (i : Fin d.attempts) (j : Fin d.attempt.n) :
    d.allAttemptWires A (finProdFinEquiv (i, j)) = d.attemptWire A i j := by
  simp only [HonestRSPSchedule.allAttemptWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

private theorem allAttemptWires_range (j : Fin (d.tag.width A)) :
    j ∈ Set.range (d.allAttemptWires A) ↔ ∃ i k, d.attemptWire A i k = j := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective u
    exact ⟨i, k, (allAttemptWires_at A d i k).symm.trans hu⟩
  · rintro ⟨i, k, hk⟩
    exact ⟨finProdFinEquiv (i, k), (allAttemptWires_at A d i k).trans hk⟩

private def unpackAttemptBits : Qubits (d.attempts * d.attempt.n) ≃ (Fin d.attempts → Qubits d.attempt.n) where
  toFun := fun x i j => x (finProdFinEquiv (i, j))
  invFun := fun x j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv := by
    intro x
    funext j
    exact congrArg x (finProdFinEquiv.apply_symm_apply j)
  right_inv := by
    intro x
    funext i j
    exact congrArg (fun p => x p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))

private abbrev OutsideAttempts := {j : Fin (d.tag.width A) // j ∉ Set.range (d.allAttemptWires A)} → Bool

/-- Split a computational basis assignment into its independent local attempt
registers and the leftover wires. -/
def HonestRSPSchedule.attemptBasis : Qubits (d.tag.width A) ≃
    (Fin d.attempts → Qubits d.attempt.n) × OutsideAttempts A d :=
  (wireSubsetBasisEquiv (d.allAttemptWires A)).trans ((unpackAttemptBits d).prodCongr (Equiv.refl _))

theorem HonestRSPSchedule.attemptBasis_apply (x : Qubits (d.tag.width A)) :
    (d.attemptBasis A x).1 = fun i => x ∘ d.attemptWire A i := by
  funext i j
  exact congrArg x (allAttemptWires_at A d i j)

/-- Package one pure vector per physical attempt. The Born mass factors into
its separate local masses, with the spectator bits still initialized. -/
theorem HonestRSPSchedule.bankState_bornWeight (states : Fin d.attempts → QState d.attempt.n) :
    bornWeight (d.bankState A states) = ∏ i, bornWeight (states i) := by
  let e := d.attemptBasis A
  let output := d.bankState A states
  let B (u : Fin d.attempts → Qubits d.attempt.n) (s : OutsideAttempts A d) := e.symm (u, s)
  have hEntry (u : Fin d.attempts → Qubits d.attempt.n) (s : OutsideAttempts A d) :
      output (B u s) = if s = (fun _ => false) then ∏ i, states i (u i) else 0 := by
    have hA : (fun i => (B u s) ∘ d.attemptWire A i) = u :=
      (d.attemptBasis_apply A (B u s)).symm.trans (congrArg Prod.fst (e.apply_symm_apply (u, s)))
    have hB : (fun j : {j : Fin (d.tag.width A) // j ∉ Set.range (d.allAttemptWires A)} => B u s j.val) = s :=
      congrArg Prod.snd (e.apply_symm_apply (u, s))
    have hZero : (∀ j, (¬∃ i k, d.attemptWire A i k = j) → (B u s) j = false) ↔ s = (fun _ => false) := by
      constructor
      · intro h
        funext j
        rw [← hB]
        exact h j.val (fun hj => j.2 ((allAttemptWires_range A d j.val).2 hj))
      · intro h j hj
        let v : {j : Fin (d.tag.width A) // j ∉ Set.range (d.allAttemptWires A)} :=
          ⟨j, fun hj' => hj ((allAttemptWires_range A d j).1 hj')⟩
        exact (congrFun hB v).trans (congrFun h v)
    unfold output HonestRSPSchedule.bankState
    simp only [← fun i => congrFun hA i]
    rw [if_congr hZero rfl rfl]
    split <;> simp
  change (∑ x : Qubits (d.tag.width A), ‖output x‖ ^ 2) = _
  rw [← e.symm.sum_comp (fun x => ‖output x‖ ^ 2), Fintype.sum_prod_type]
  have hOne (u : Fin d.attempts → Qubits d.attempt.n) :
      (∑ s : OutsideAttempts A d, ‖output (B u s)‖ ^ 2) = ∏ i, ‖states i (u i)‖ ^ 2 := by
    simp_rw [hEntry]
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hNorm : ‖(∏ i, states i (u i))‖ = ∏ i, ‖states i (u i)‖ := norm_prod _ _
      simp only [if_true, hNorm, Finset.prod_pow]
    · intro s _ hs
      simp [hs]
    · simp
  change (∑ u, ∑ s, ‖output (B u s)‖ ^ 2) = _
  simp_rw [hOne]
  exact (Fintype.prod_sum (fun i (x : Qubits d.attempt.n) => ‖states i x‖ ^ 2)).symm

/-- The actual fixed-tape prefix Born weight is the product of its local
attempt weights, in genuine chronological report coordinates. -/
theorem HonestRSPSchedule.sourcePaths_bornWeight (messages : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome) :
    bornWeight (pathState (d.prover A) messages 0 (2 * d.attempts) (d.sourcePaths A reports) (zeroState (d.prover A).n)) =
      ∏ i, bornWeight (d.attemptState messages reports i (zeroState d.attempt.n)) := by
  have hStart : zeroState (d.prover A).n = d.bankState A (fun _ => zeroState d.attempt.n) := (d.bankState_zero A).symm
  rw [hStart]
  change bornWeight (pathState (d.prover A) messages (2 * 0) (2 * d.attempts)
    (d.sourcePath A reports 0 d.attempts (by omega)) (d.bankState A (fun _ => zeroState d.attempt.n))) = _
  have hState := d.sourcePath_state A messages reports 0 d.attempts (by omega) (fun _ => zeroState d.attempt.n)
  simp only [Nat.zero_le, Nat.zero_add, Fin.isLt, and_self, if_true] at hState
  exact (congrArg (fun ψ : QState (d.tag.width A) => bornWeight ψ) hState).trans (d.bankState_bornWeight A _)

end

end QSampVerif.HNTest.NativeMeasurement
