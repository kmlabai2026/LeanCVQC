import Theorems.Lem_QSampVerif_ProtocolTargetStrictRefinement
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalReference

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- Extend the common physical member selections to the compiled
instruction table. The Hadamard entry has no selected member. -/
def targetPhysicalCCZTable {lam : ℕ} {C : TargetCircuit} (s : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : Fin (Last lam C)) (g : Fin 3) : Bool :=
  if h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false then s (⟨i,h⟩,g) else false

/-- Reindexing the original private order exposes the same actual
ciphertext matrix at every native cut, independently of the strict
decoded trajectory. -/
theorem targetChronologicalPrepare_reindexed_order {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (d : TargetStrictDecodedTape lam C) (s : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let logical := (d.padRefinement (fun _ => false)).ccz
    let e := targetCCZOrderSelectorsEquiv lam C logical
    let b := d.padRefinement (e.symm s)
    targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none =
      targetChronologicalPrepare (v := v) R hOut split tracks (targetPhysicalCCZTable s) none := by
  intro logical e b
  funext k
  by_cases hk : k < (targetReadRounds lam C).length
  · let r := targetChronologicalReadAt hk
    rw [targetChronologicalPrepare_on R hOut split tracks (targetRefinedCCZMember b) none r,
      targetChronologicalPrepare_on R hOut split tracks (targetPhysicalCCZTable s) none r]
    clear_value r
    cases r with
    | hadamard i wire hGate => rfl
    | ccz i a c z j hGate =>
      have hi : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by
        simp [hGate,PhysicalEmitter.gateTag]
      have hMember : targetRefinedCCZMember b i = targetPhysicalCCZTable s i := by
        funext g
        have h := d.reindexed_member s ⟨i,hi⟩ g
        change targetRefinedCCZMember b i g = s (⟨i,hi⟩,g) at h
        rw [targetPhysicalCCZTable,dif_pos hi]
        exact h
      simp only [TargetChronologicalRead.prepare]
      rw [hMember]
    | terminal out => rfl
  · simp only [targetChronologicalPrepare,dif_neg hk]

end QSampVerif
