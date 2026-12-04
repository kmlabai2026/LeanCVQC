import Theorems.Lem_QSampVerif_ProtocolTargetClearCCZTimeline
import Theorems.Lem_QSampVerif_ProtocolTargetCCZBareTrajectory
import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZRetire
import Theorems.Lem_QSampVerif_CCZNativeFutureStep

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 5100000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Word (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

private theorem targetChronologicalCCZClearTrajectory_succ {v lam : ℕ} {C : TargetCircuit} (R : Type)
    [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin (Last lam C) → Fin 3 → Bool) (i : Fin (Last lam C)) (a d e : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e) (b : TargetPadRefinement lam C)
    (q : ∀ s : Fin 10, Word v s × Word v s) (y : ∀ s : Fin 10, Word v s)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val) → ℂ) (t : Fin 10) :
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b))
    let k := targetReadGateStart lam C i.val+t.val
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e t hGate)
    targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e hGate π b q y ψ t.succ =
      fun z => (U k *ᵥ targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e hGate π b q y ψ t.castSucc)
        (Equiv.cast (congrArg NativeMeasuredWord width.symm) (y t+(q t).1),z) := by
  intro U k width
  conv_lhs => unfold targetChronologicalCCZClearTrajectory
  rw [Fin.induction_succ]
  rfl

private theorem targetCCZLoadedStepBare {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (word : ∀ j : Fin 10, Word v j) (ψ : NativeUseBareRegister v 0 Ref → ℂ) (t : Fin 10) :
    let reduced := targetCCZBareTrajectory v split tracks π b word ψ t.castSucc
    let loaded := nativeUseFutureTensor v split tracks b t.castSucc reduced
    (fun x => (nativeUsePlacedDecodedPrepare v split tracks π t b *ᵥ loaded) (word t,x)) =
      nativeUseFutureTensor v split tracks b t.succ (targetCCZBareTrajectory v split tracks π b word ψ t.succ) := by
  intro reduced loaded
  have hStep := nativeUsePlacedDecodedStep_futureTensor v split tracks π b t reduced (word t)
  rw [targetCCZBareTrajectory_succ]
  funext x
  have h := congrFun hStep x
  simpa only [nativeMeasuredWordSlice_mulVec] using h

/-- The actual complete loaded CCZ chronology agrees with its
on-demand clear trajectory on an arbitrary carried input. -/
theorem targetChronologicalCCZClearTrajectory_future {v lam : ℕ} {C : TargetCircuit} (R : Type)
    [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin (Last lam C) → Fin 3 → Bool) (i : Fin (Last lam C)) (a d e : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e) (b : TargetPadRefinement lam C)
    (q : ∀ s : Fin 10, Word v s × Word v s) (y : ∀ s : Fin 10, Word v s)
    (ψ : NativeUseBareRegister v 0 (TargetCCZGateOutside v lam C R i
      (targetCCZOperandEmbedding lam C i ![a,d,e] hGate)) → ℂ) (s : Fin 11) :
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let Ref := TargetCCZGateOutside v lam C R i op
    let : Fintype Ref := targetCCZGateOutsideFintype v R i op
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e hGate
    let word (t : Fin 10) := y t+(q t).1
    targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e hGate π b q y
      (nativeUseFutureTensor v split tracks (b.ccz i) 0 ψ ∘ E 0) s =
      nativeUseFutureTensor v split tracks (b.ccz i) s
        (targetCCZBareTrajectory v split tracks π (b.ccz i) word ψ s) ∘ E s := by
  intro op Ref _ E word
  let : Fintype Ref := targetCCZGateOutsideFintype v R i op
  induction s using Fin.induction with
  | zero => rfl
  | succ t ih =>
    rw [targetChronologicalCCZClearTrajectory_succ,ih]
    let reduced := targetCCZBareTrajectory v split tracks π (b.ccz i) word ψ t.castSucc
    let loaded := nativeUseFutureTensor v split tracks (b.ccz i) t.castSucc reduced
    refine (targetChronologicalCCZ_clearRow R hOut split tracks selected i a d e hGate π b t (word t) loaded).trans ?_
    let finite := targetCCZGateOutsideFintype v R i op
    let dec : DecidableEq Ref := inferInstanceAs (DecidableEq (TargetCCZGateOutside v lam C R i op))
    let prep (choice : DecidableEq Ref) := @nativeUsePlacedDecodedPrepare Ref finite choice v split tracks π t (b.ccz i)
    have hDec : prep (Classical.decEq Ref) = prep dec := congrArg prep (Subsingleton.elim _ _)
    change (fun z => (prep (Classical.decEq Ref) *ᵥ loaded) (word t,E t.succ z)) = _
    rw [hDec]
    have hLocal := @targetCCZLoadedStepBare Ref finite dec v split tracks π (b.ccz i) word ψ t
    exact congrArg (fun φ : NativeUseRegister v split tracks t.succ Ref → ℂ => φ ∘ E t.succ) hLocal

end QSampVerif
