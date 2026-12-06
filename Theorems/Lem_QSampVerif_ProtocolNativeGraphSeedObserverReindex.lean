import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserver

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 13200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] NativeFixedTranscript.Path

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem originalGraphSeed_keys_mask (plans : List MBQCCopyPlan) (log : RSPAttemptLog)
    (tape : Str) (bits : ℕ) (seed : Seed plans) (h : originalRSPGraphSeed plans log tape bits = seed) :
    let m := mbqcPlanVertices plans
    List.ofFn seed.1 = rspMBQCKeyList log m (mbqcKeyTape tape bits m) ∧
      List.ofFn seed.2 = mbqcMaskTape tape bits m := by
  subst seed
  exact ⟨originalRSPGraphSeed_keyList plans log tape bits,rfl⟩

private theorem graphObserver_transport {I A M Y : Type*}
    [AddCommMonoid M] [Module ℂ M] [AddCommMonoid Y] [Module ℂ Y]
    (oldPad pad : I → A) (oldRead read : I → M →ₗ[ℂ] Y)
    (oldGuard guard oldAccepted accepted : I → Prop)
    (hPad : oldPad = pad) (hRead : oldRead = read)
    (hGuard : ∀ i, guard i → oldGuard i) (hAccept : ∀ i, oldAccepted i → accepted i)
    (h : ∃ observe : A → M →ₗ[ℂ] Y,
      (∀ table, observe table = 0 ∨ ∃ i, oldAccepted i ∧ oldPad i = table ∧ observe table = oldRead i) ∧
      ∀ i, oldGuard i → observe (oldPad i) = oldRead i) :
    ∃ observe : A → M →ₗ[ℂ] Y,
      (∀ table, observe table = 0 ∨ ∃ i, accepted i ∧ pad i = table ∧ observe table = read i) ∧
      ∀ i, guard i → observe (pad i) = read i := by
  subst oldPad oldRead
  obtain ⟨observe,hSome,hObserve⟩ := h
  refine ⟨observe,fun table => ?_,fun i hi => hObserve i (hGuard i hi)⟩
  rcases hSome table with hZero | ⟨i,hi,hTable,hRep⟩
  · exact Or.inl hZero
  · exact Or.inr ⟨i,hAccept i hi,hTable,hRep⟩

/-- Transport an original continuation observer to the precise analytic
seeds realized by the same tapes and source logs. -/
theorem originalGraphSeedObserver_reindex {I A O Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (plans : List MBQCCopyPlan) (front : ClassicalVerifier) (x : Str) (start bits : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (selected : A ↪ (Σ j : Fin plans.length, Fin plans[j].shape.rows))
    (tape : I → Str) (log : I → RSPAttemptLog) (seed : I → Seed plans)
    (read : I → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (accepted : I → Transcript → Prop)
    (hSeed : ∀ i, originalRSPGraphSeed plans (log i) (tape i) bits = seed i) :
    let m := mbqcPlanVertices plans
    let oldSeed i := originalRSPGraphSeed plans (log i) (tape i) bits
    let keys i := rspMBQCKeyList (log i) m (mbqcKeyTape (tape i) bits m)
    let mask i := mbqcMaskTape (tape i) bits m
    let oldTail i := originalGraphSeedHistory P plans front x start a b (keys i) (mask i)
    let tail i := originalGraphSeedHistory P plans front x start a b (List.ofFn (seed i).1) (List.ofFn (seed i).2)
    let pad s := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols a s ∘ selected
    let oldGuard i := validateCopies plans 0 (keys i) (mask i) front x (oldTail i) = true
    let guard i := validateCopies plans 0 (List.ofFn (seed i).1) (List.ofFn (seed i).2) front x (tail i) = true
    (∃ observe : (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ),
      (∀ table, observe table = 0 ∨ ∃ i, accepted i (oldTail i) ∧ pad (oldSeed i) = table ∧
        observe table = read i (oldTail i)) ∧
      ∀ i, oldGuard i → observe (pad (oldSeed i)) = read i (oldTail i)) →
    ∃ observe : (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ),
      (∀ table, observe table = 0 ∨ ∃ i, accepted i (tail i) ∧ pad (seed i) = table ∧
        observe table = read i (tail i)) ∧
      ∀ i, guard i → observe (pad (seed i)) = read i (tail i) := by
  intro m oldSeed keys mask oldTail tail pad oldGuard guard hOld
  have hWords (i : I) := originalGraphSeed_keys_mask plans (log i) (tape i) bits (seed i) (hSeed i)
  have hTail (i : I) : tail i = oldTail i :=
    congrArg₂ (originalGraphSeedHistory P plans front x start a b) (hWords i).1 (hWords i).2
  have hPad : pad ∘ oldSeed = pad ∘ seed := funext fun i => congrArg pad (hSeed i)
  have hRead : (fun i => read i (oldTail i)) = fun i => read i (tail i) :=
    funext fun i => congrArg (read i) (hTail i).symm
  have hGuard (i : I) (hi : guard i) : oldGuard i := by
    change validateCopies plans 0 (List.ofFn (seed i).1) (List.ofFn (seed i).2) front x (tail i) = true at hi
    rw [(hWords i).1,(hWords i).2,hTail i] at hi
    exact hi
  have hAccept (i : I) : accepted i (oldTail i) → accepted i (tail i) := by
    rw [hTail i]
    exact id
  exact graphObserver_transport (pad ∘ oldSeed) (pad ∘ seed) (fun i => read i (oldTail i)) (fun i => read i (tail i))
    oldGuard guard (fun i => accepted i (oldTail i)) (fun i => accepted i (tail i)) hPad hRead hGuard hAccept hOld

end

end QSampVerif.HNTest.NativeMeasurement
