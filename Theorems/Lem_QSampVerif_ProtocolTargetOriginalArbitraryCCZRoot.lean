import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourCCZInput
import Theorems.Lem_QSampVerif_CCZRegisterPadTransport

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12600

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open HNTest.NativeMeasurement
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- A clean retained parent enters its next original node using the
same clear encoded column and the same live pad transport as an
arbitrary incoming source. -/
theorem originalPaddedChildColumn_magic (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v 3) (a : RegisterBasis v 3) :
    originalPaddedChildColumn π key (authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) a =
      authenticatedMagicColumn π key a :=
  applyRegisterPads_encodeRegister π key (fun b (_ : Unit) => (magicState (b 0,b 1,b 2) : ℂ)) a ()

/-- A clean terminal parent of the original CCZ tree is the actual
target resource under the verifier's retained pads. The original
untouched auxiliary factor joins that parent on its selected
physical wires. Only past retired coordinates remain in the residue. -/
theorem originalArbitraryFrontier_targetRoot
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (member : CCZPublicMembers depth)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (key : RegisterKeys v 3)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member (cczTreeNodeOrder depth) ρ) :
    let root := cczTreeRoot hDepth
    let actual := cczStateMembers (depth := depth) first state.verifierState
    let π := PreparationTreeKind.reportPerm v P.π
    let order := targetCCZSecretOrder before.length (FourRosterReplay.secrets P.tapes)
    let untouched := P.originalCCZIntervalTargetAux gates reports hDigits hSlots
    let resource := targetFrozenCCZResource P hDepth hDigits first state π order A
    member root = actual root →
    (∀ r : Fin 3, key r = P.liveTreePad hDigits state (root.retainedPacket member r)) →
    column (.inr root) = authenticatedMagicColumn π key →
    SupportedWithin (Set.range P.place) ρ ∧
    SupportedAwayFrom (targetFrozenCCZWires P hDepth first state) ρ ∧
    P.originalArbitraryFrontier member gates reports hDigits hSlots column (cczTreeNodeOrder depth) [] ρ
      (fun x => untouched x * external x) =
      fun x => resource x * (ρ x * external x) := by
  intro root actual π order untouched resource hMem hKey hClean
  have hPkt (r : Fin 3) : root.retainedPacket member r = root.retainedPacket actual r := by
    unfold CCZTreeNode.retainedPacket
    rw [hMem]
  have hFootprint : P.treeTargetWires member hDepth = targetFrozenCCZWires P hDepth first state := by
    rw [← P.treeTargetWires_eq_frozen hDepth first state]
    unfold treeTargetWires
    apply congrArg (fun place => Set.range place ∪ Set.range P.targetUseFreshPlacement)
    funext q
    obtain ⟨⟨r,p⟩,rfl⟩ := (PreparationTreeKind.ccz.flattenedResource v).surjective q
    exact (P.retainedCCZTreeWires_at root member r p).trans
      ((congrArg (fun a => P.place (a,finProdFinEquiv p)) (hPkt r)).trans
        (P.retainedCCZTreeWires_at root actual r p).symm)
  refine ⟨?_,hFootprint ▸ P.residue_ignores_targetWires member hDepth ρ hρ,?_⟩
  · intro x y h
    apply hρ
    intro node _ p q _
    exact h _ ⟨(p,q),rfl⟩
  · funext x
    let place := targetCCZRootPlacement P hDepth first state
    let K := state.live place (targetCCZRootOrigin P hDepth first state hDigits)
    have hPads : key = K := by
      funext r
      rw [hKey r,hPkt r]
      exact (P.targetCCZRootPad_eq_liveTreePad hDepth first state hDigits r).symm
    have hBasis : (fun r => P.decoderPacketReport x (root.retainedPacket member r)) =
        (ambientPacketBasis place x).1 := by
      funext r p
      rw [ambientPacketBasis_used,hPkt]
      rfl
    have hFrozen := P.targetFrozenCCZResource_eq_originalAux gates reports hDigits hSlots hDepth first state A x
    change resource x = authenticatedMagicColumn π K (ambientPacketBasis place x).1 * untouched x at hFrozen
    rw [P.originalArbitraryFrontier_root member gates reports hDigits hSlots column hDepth ρ
      (fun x => untouched x * external x) x,hClean,hBasis,hPads,hFrozen]
    ac_rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
