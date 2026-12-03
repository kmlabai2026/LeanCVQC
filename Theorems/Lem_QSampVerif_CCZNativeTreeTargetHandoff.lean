import Theorems.Lem_QSampVerif_CCZNativeTreeTargetSupport
import Theorems.Lem_QSampVerif_ProtocolTargetActiveResourceWires

set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The original Section 10 retained-root chart and the target's frozen
magic reference occupy the same literal physical wires. -/
theorem treeTargetWires_eq_frozen (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v) :
    P.treeTargetWires (cczStateMembers first state.verifierState) hDepth = targetFrozenCCZWires P hDepth first state := by
  unfold treeTargetWires targetFrozenCCZWires
  apply congrArg (· ∪ Set.range P.targetUseFreshPlacement)
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨⟨r,p⟩,rfl⟩ := (PreparationTreeKind.ccz.flattenedResource v).surjective q
    exact ⟨(r,finProdFinEquiv p),(P.retainedCCZTreeWires_at (cczTreeRoot hDepth) (cczStateMembers first state.verifierState) r p).symm⟩
  · rintro ⟨⟨r,q⟩,rfl⟩
    obtain ⟨p,rfl⟩ := (finProdFinEquiv : Positions v ≃ Fin (3*7^v)).surjective q
    exact ⟨PreparationTreeKind.ccz.flattenedResource v (r,p),
      P.retainedCCZTreeWires_at (cczTreeRoot hDepth) (cczStateMembers first state.verifierState) r p⟩

theorem residue_ignores_frozen (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (ρ : QState ambient)
    (hρ : P.TreeResidueSupported (cczStateMembers first state.verifierState) (cczTreeNodeOrder depth) ρ) :
    SupportedAwayFrom (targetFrozenCCZWires P hDepth first state) ρ := by
  rw [← P.treeTargetWires_eq_frozen hDepth first state]
  exact P.residue_ignores_targetWires (cczStateMembers first state.verifierState) hDepth ρ hρ

/-- If the literal decoder replay's final pads are the actual verifier
state at the root addresses, its authenticated physical survivor is the
magic factor expected by Section 11, without any physical state change. -/
theorem keptColumn_eq_targetMagic (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (R : HonestPlacedNodeReplay (v := v) (cczTreeRoot hDepth) (cczStateMembers first state.verifierState) split tracks π)
    (hKeys : R.final ∘ firstCandidateAddress = state.live (targetCCZRootPlacement P hDepth first state)
      (targetCCZRootOrigin P hDepth first state hDigits)) (x : Qubits ambient) :
    P.honestNodeKeptColumn (cczTreeRoot hDepth) (cczStateMembers first state.verifierState) split tracks π R x =
      authenticatedMagicColumn π (state.live (targetCCZRootPlacement P hDepth first state)
        (targetCCZRootOrigin P hDepth first state hDigits)) (ambientPacketBasis (targetCCZRootPlacement P hDepth first state) x).1 := by
  unfold honestNodeKeptColumn
  rw [hKeys]
  apply congrArg (authenticatedMagicColumn π _)
  funext r p
  rw [ambientPacketBasis_used]
  rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
