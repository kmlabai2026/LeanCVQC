import Theorems.Lem_QSampVerif_RSPRetainedEffectPlacement

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open BoundedStackExecution Turing
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r]

/-- On a real honest fixed-tape source branch, the physically placed
retained continuation evaluates the selected effect on the actual
conditional fibers. Unselected attempts contribute only their Born masses. -/
theorem HonestRSPSchedule.bankState_retainedContinuationMass (A : TM2ComputableAux Bool Bool)
    [∀ k, Fintype (A.tm.Γ k)] (d : HonestRSPSchedule r) {q : ℕ} (T : RetainedContinuation r q)
    (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n) (E : Fin (r*r*9+q) ↪ Fin (d.tag.width A))
    (hRef : (Fin.castLEEmb (Nat.le_add_right (r*r*9) q)).trans E = rspTagReferenceBank r (d.attemptReferences A) keep)
    (hWork : ∀ j : Fin q, E (Fin.natAdd (r*r*9) j) ∉ Set.range (d.allAttemptWires A)) :
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let P := remapProver ⟨r*r*9+q,T.steps⟩ E
    runFrom (party (T.next axes labels) (T.accept axes labels)) P (some [true]) 0 T.steps.length T.startTranscript
      (d.bankState A states) =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (T.effect log) (d.retainedProduct keep states s)).re := by
  intro axes labels P
  have hZero (x : Qubits (d.tag.width A))
      (h : (x ∘ E ∘ Fin.natAdd (r*r*9)) ≠ (fun _ : Fin q => false)) : d.bankState A states x = 0 := by
    unfold HonestRSPSchedule.bankState
    have hOutside : ¬ ∀ w, (¬ ∃ i j, d.attemptWire A i j = w) → x w = false := by
      intro hElse
      apply h
      funext j
      apply hElse
      rintro ⟨i,k,hp⟩
      refine hWork j ⟨finProdFinEquiv (i,k),?_⟩
      simp only [HonestRSPSchedule.allAttemptWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
      exact hp
    rw [if_neg hOutside,mul_zero]
  have h := adaptiveZeroEffect_placed_fibers E T.steps (T.next axes labels) (T.accept axes labels)
    T.startTranscript (d.bankState A states) hZero
  have hEffect : adaptiveZeroEffect T.steps (T.next axes labels) (T.accept axes labels) T.startTranscript = T.effect log := by
    unfold RetainedContinuation.effect
    rw [dif_pos hKeep]
  rw [hEffect,hRef] at h
  exact h.trans (d.bankState_retainedEffectFibers A keep states (T.effect log))

/-- The honest source's original unused data wires and the newly
appended workspace can together serve the canonical retained effect. -/
theorem HonestRSPSchedule.bankState_retainedContinuationMass_append (A : TM2ComputableAux Bool Bool)
    [∀ k, Fintype (A.tm.Γ k)] (d : HonestRSPSchedule r) {q extra : ℕ} (T : RetainedContinuation r q)
    (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n) (E : Fin (r*r*9+q) ↪ Fin (d.tag.width A+extra))
    (hRef : (Fin.castLEEmb (Nat.le_add_right (r*r*9) q)).trans E =
      (rspTagReferenceBank r (d.attemptReferences A) keep).trans (Fin.castLEEmb (Nat.le_add_right (d.tag.width A) extra)))
    (hWork : ∀ j : Fin q, E (Fin.natAdd (r*r*9) j) ∉ Set.range
      ((d.allAttemptWires A).trans (Fin.castLEEmb (Nat.le_add_right (d.tag.width A) extra)))) :
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let P := remapProver ⟨r*r*9+q,T.steps⟩ E
    runFrom (party (T.next axes labels) (T.accept axes labels)) P (some [true]) 0 T.steps.length T.startTranscript
      (appendZeroState (d.bankState A states) extra) =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (T.effect log) (d.retainedProduct keep states s)).re := by
  intro axes labels P
  let n := d.tag.width A
  let ψ := d.bankState A states
  let φ := appendZeroState ψ extra
  have hZero (x : Qubits (n+extra)) (h : (x ∘ E ∘ Fin.natAdd (r*r*9)) ≠ (fun _ : Fin q => false)) : φ x = 0 := by
    by_contra hNonzero
    have hCore : ψ (x ∘ Fin.castAdd extra) ≠ 0 := by
      intro hz
      apply hNonzero
      change appendZeroState ψ extra x = 0
      rw [appendZeroState,hz,zero_mul]
    have hExtra : x ∘ Fin.natAdd n = fun _ : Fin extra => false := by
      by_contra hBad
      apply hNonzero
      change appendZeroState ψ extra x = 0
      rw [appendZeroState,zeroState,if_neg hBad,mul_zero]
    apply h
    funext j
    change x (E (Fin.natAdd (r*r*9) j)) = false
    generalize hPort : E (Fin.natAdd (r*r*9) j) = w
    induction w using Fin.addCases with
    | left v =>
      have hv : ¬ ∃ i s, d.attemptWire A i s = v := by
        rintro ⟨i,s,his⟩
        apply hWork j
        refine ⟨finProdFinEquiv (i,s),?_⟩
        rw [hPort]
        simp only [HonestRSPSchedule.allAttemptWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
        exact congrArg (Fin.castAdd extra) his
      by_contra hBit
      apply hCore
      unfold ψ HonestRSPSchedule.bankState
      have hBad : ¬ ∀ w, (¬ ∃ i s, d.attemptWire A i s = w) → (x ∘ Fin.castAdd extra) w = false := fun hc => hBit (hc v hv)
      rw [if_neg hBad,mul_zero]
    | right v => exact congrFun hExtra v
  have h := adaptiveZeroEffect_placed_fibers E T.steps (T.next axes labels) (T.accept axes labels) T.startTranscript φ hZero
  have hEffect : adaptiveZeroEffect T.steps (T.next axes labels) (T.accept axes labels) T.startTranscript = T.effect log := by
    unfold RetainedContinuation.effect
    rw [dif_pos hKeep]
  rw [hEffect,hRef] at h
  exact h.trans ((appendZeroState_retainedEffectFibers (rspTagReferenceBank r (d.attemptReferences A) keep) extra (T.effect log) ψ).trans
    (d.bankState_retainedEffectFibers A keep states (T.effect log)))

end

end QSampVerif.HNTest.NativeMeasurement
