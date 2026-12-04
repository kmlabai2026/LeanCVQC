import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalHadamard
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalCCZ

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

private theorem targetSpentPadSuffixPasses_lengthCast {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ k, (cut k).Spent → Prop) (i a d : ℕ) (e : a = d) (p : targetSpentPadSuffix cut i a) :
    targetSpentPadSuffixPasses cut test i d (cast (congrArg (targetSpentPadSuffix cut i) e) p) ↔
      targetSpentPadSuffixPasses cut test i a p := by
  cases e
  rfl

private theorem targetChronologicalGates_remaining {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : ℕ) (hi : i ≤ Last lam C) :
    let state := targetGatePadStateAt π split tracks b p i hi
    let P := targetChronologicalPad hOut π split tracks b T p
    let W := targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let start := targetCompiledPadReadStart lam C
    let m := targetReadPadWidth v lam C
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let test k a := loadedPadTransportAlong m B W U P P
      (start k) (start (k+1)-start k) (targetCompiledGateSpentReadEquiv π split tracks b k a).1
    targetSpentPadSuffixPasses (targetCompiledGatePadCut π split tracks b) test i (Last lam C-i) state.remaining.2 := by
  intro state P W U start m B test
  let cut := targetCompiledGatePadCut π split tracks b
  rcases hi.eq_or_lt with rfl | hi'
  · apply (targetSpentPadSuffixPasses_lengthCast cut test _ _ 0 (Nat.sub_self _) state.remaining.2).mp
    trivial
  · let j : Fin (Last lam C) := ⟨i,hi'⟩
    let hLen := targetGateRemaining_succ j
    let st := state.advance j
    have hLocal : test i (state.cut j).2 := by
      cases hg : (compiledTargetWord lam C)[j] with
      | h wire => exact targetChronologicalHadamard_transport hOut π split tracks b T p j wire hg
      | ccz a d e => exact targetChronologicalCCZ_transport hOut π split tracks b T p j a d e hg
    have hRest : targetSpentPadSuffixPasses cut test (i+1) (Last lam C-(i+1)) st.remaining.2 :=
      targetChronologicalGates_remaining hOut π split tracks b T p (i+1) j.isLt
    apply (targetSpentPadSuffixPasses_lengthCast cut test i _ _ hLen state.remaining.2).mp
    have ht := congrArg Prod.snd (state.remaining_advance j)
    change cast (congrArg (targetSpentPadSuffix cut i) hLen) state.remaining.2 = ((state.cut j).2,st.remaining.2) at ht
    rw [ht]
    exact ⟨hLocal,hRest⟩
termination_by Last lam C-i
decreasing_by
  exact Nat.sub_lt_sub_left hi' (Nat.lt_succ_self _)

/-- The native pad trace along the complete compiled gate word uses
the original fresh pad tape and updates the actual whole-register keys. -/
theorem targetChronologicalGateTape_transport {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) :
    let cut := targetCompiledGatePadCut π split tracks b
    let final := targetOriginalPadTapeEquiv cut 0 (Last lam C) p
    let P := targetChronologicalPad hOut π split tracks b T p
    let W := targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    loadedPadTransportAlong (targetReadPadWidth v lam C) (targetChronologicalBasis v lam C R hOut split tracks) W U P P
      0 (targetReadGateStart lam C (Last lam C)) (targetCompiledSpentPadReadEquiv π split tracks b final.2).1 := by
  intro cut final P W U
  apply targetCompiledSpentPadReadEquiv_transport π split tracks b
  exact targetChronologicalGates_remaining hOut π split tracks b T p 0 (Nat.zero_le _)

end QSampVerif
