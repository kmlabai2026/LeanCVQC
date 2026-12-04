import Theorems.Lem_QSampVerif_ProtocolTargetUniformPhysicalHistory
import Theorems.Lem_QSampVerif_ProtocolTargetCounterfactualPath
import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput
import Theorems.Lem_QSampVerif_ProtocolTargetOrderedLowMass

set_option autoImplicit false
set_option maxHeartbeats 4250000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

private theorem targetUniqueGuard_sum {D : Type} [Fintype D] (accepted : Prop) [Decidable accepted] (guard : D → Prop)
    (hUnique : accepted → ∃! d, guard d) (hAccept : ∀ d, guard d → accepted) (m : ℝ) :
    (if accepted then m else 0) = ∑ d, if guard d then m else 0 := by
  by_cases h : accepted
  · obtain ⟨d,hd,hOnly⟩ := hUnique h
    rw [if_pos h,Finset.sum_eq_single d,if_pos hd]
    · intro e _ he
      exact if_neg (fun hp => he (hOnly e hp))
    · exact fun hdMem => (hdMem (Finset.mem_univ d)).elim
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun d _ => if_neg (fun hd => h (hAccept d hd))).symm

/-- On a fixed physical pad input, the original accepted native mass is
the sum of the strict gate terms evaluated with the corresponding
physical member callbacks. -/
theorem targetGuardedBornSum_onPhysicalInput {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (o : Orders lam C) (p : TargetPhysicalPadInput v lam C)
    (P : Prover) (actual : Transcript → Str) (decision : Transcript → Option Str)
    (next : Orders lam C → Transcript → Str) (start : ℕ) (past : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (input : QState P.n) (z : Qubits C.outW.length) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let count := (targetReadRounds lam C).length
    let book (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement o
    let selected (d : TargetStrictGateTape lam C) := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz o
    let tape (d : TargetStrictGateTape lam C) := p.tape π split tracks (book d)
    let mask (d : TargetStrictGateTape lam C) := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks (book d) (tape d)).1
    let guard (cb : Transcript → Str) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
      (targetNativePauliPath_adaptive π cap (book d) z P cb start a past).passes 0 count (mask d)
    let placed (d : TargetStrictGateTape lam C) :=
      let b := book d
      let pads := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ)
      let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
      let χ : B 0 → ℂ := targetClearLoadedGate orders 0 (targetClearInitialCore ξ) ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      G (selected d) *ᵥ (pads (tape d) 0 *ᵥ χ)
    let accepted (a : Path P start count) :=
      decision (adaptivePath P actual start count a past input).1 = some (List.ofFn z)
    (∀ a, accepted a → ∃! d : TargetStrictGateTape lam C, guard actual d a) →
    (∀ a d, guard actual d a → accepted a) →
    (∀ a d, guard actual d a → input = placed d) →
    (∀ a d, let full := past ++ (adaptiveRecords P actual start count a past).map Prod.snd
      guard actual d a → ∀ j < count,
        actual (full.take (past.length+j)) = next (selected d) (full.take (past.length+j))) →
    (nativeAcceptedOutput P actual decision start count past (Matrix.vecMulVec input (star input)) (List.ofFn z)).re =
      ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count, if guard (next (selected d)) d a then
        bornWeight (adaptivePath P (next (selected d)) start count a past (placed d)).2 else 0 := by
  intro B count book selected tape mask guard placed accepted hUnique hAccept hInput hCommand
  rw [nativeAcceptedOutput_dyad]
  change runFrom (adaptiveParty actual (fun tr => some [decide (decision tr = some (List.ofFn z))])) P (some [true]) start count past input = _
  rw [runFrom_eq_adaptivePaths]
  let pathMass (a : Path P start count) := bornWeight (adaptivePath P actual start count a past input).2
  have hFlag (a : Path P start count) :
      (some [decide (decision (adaptivePath P actual start count a past input).1 = some (List.ofFn z))] = some [true]) ↔ accepted a := by
    change (some [decide (accepted a)] = some [true]) ↔ _
    simp
  calc
    _ = ∑ a : Path P start count, if accepted a then pathMass a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : accepted a
      · rw [if_pos ((hFlag a).mpr h),if_pos h]
      · rw [if_neg (fun hf => h ((hFlag a).mp hf)),if_neg h]
    _ = ∑ a : Path P start count, ∑ d : TargetStrictGateTape lam C, if guard actual d a then pathMass a else 0 :=
      Finset.sum_congr rfl (fun a _ => targetUniqueGuard_sum (accepted a) (fun d => guard actual d a) (hUnique a) (hAccept a) (pathMass a))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro a _
      have hSame : (if guard actual d a then pathMass a else 0) =
          if guard actual d a then bornWeight (adaptivePath P actual start count a past (placed d)).2 else 0 := by
        by_cases h : guard actual d a
        · rw [if_pos h,if_pos h]
          exact congrArg (fun state => bornWeight (adaptivePath P actual start count a past state).2) (hInput a d h)
        · rw [if_neg h,if_neg h]
      exact hSame.trans (targetNativePauliPath_adaptive_guardedBorn_eq π cap (book d) z P actual (next (selected d)) start a past
        hLen (mask d) (placed d) (hCommand a d))

end QSampVerif
