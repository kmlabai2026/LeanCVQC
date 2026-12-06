import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderGoodOutput
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOutputBasis
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZRoot
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadInput

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open TriorthogonalCCZ CCZGlobalPreparationLayout RealCompilerLayout
open scoped Classical Matrix

noncomputable section

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The active magic and the complete external reference in the
original terminal decoder basis. -/
def originalNodeDecoderActiveRead (x : Qubits ambient) :
    RegisterBasis v 3 × L.OriginalDecoderExternalReference node member :=
  (originalDecoderActiveBasis v _ (L.originalNodeDecoderTerminalBasis node member x).1).2

/-- A wire outside the original tree belongs to the decoder's actual
external reference, after removing the syndrome and both endpoints
of every scheduled decoder Bell resource. -/
def originalNodeDecoderOutsideTreeAddress (w : {j : Fin ambient // j ∉ Set.range L.place}) :
    {j // j ∉ Set.range (L.originalDecoderSecondFreshPlace node member)} := by
  have hSyn : w.val ∉ Set.range (L.syndromePlace node member) := by
    rintro ⟨⟨j,p⟩,h⟩
    exact w.property ⟨(node.syndromePacket member j,p),h⟩
  let u := (⟨w.val,hSyn⟩ : {j : Fin ambient // j ∉ Set.range (L.syndromePlace node member)})
  have hFirst : u ∉ Set.range (L.originalDecoderFirstFreshPlace node member) := by
    rintro ⟨⟨g,p⟩,h⟩
    exact w.property ⟨(.inr (node,CCZNodeAuxPacket.decoderH g 0),p),congrArg Subtype.val h⟩
  let a := (⟨u,hFirst⟩ : {j // j ∉ Set.range (L.originalDecoderFirstFreshPlace node member)})
  have hSecond : a ∉ Set.range (L.originalDecoderSecondFreshPlace node member) := by
    rintro ⟨⟨g,p⟩,h⟩
    exact w.property ⟨(.inr (node,CCZNodeAuxPacket.decoderH g 1),p),congrArg (Subtype.val ∘ Subtype.val) h⟩
  exact ⟨a,hSecond⟩

theorem originalNodeDecoderActiveRead_outsideTree (x : Qubits ambient)
    (w : {j : Fin ambient // j ∉ Set.range L.place}) :
    (L.originalNodeDecoderActiveRead node member x).2
      (L.originalNodeDecoderOutsideTreeAddress node member w) = x w.val := by
  let addr := L.originalNodeDecoderOutsideTreeAddress node member w
  change (ambientPacketBasis (L.syndromePlace node member) x).2 addr.val.val = x w.val
  exact ambientPacketBasis_unused (L.syndromePlace node member) x addr.val.val

/-- Read the original external amplitude as a physical bit string on
every untouched tree-external wire. -/
def originalNodeDecoderExternalBits
    (r : L.OriginalDecoderExternalReference node member) : Qubits ambient :=
  fun w => if h : w ∉ Set.range L.place then r (L.originalNodeDecoderOutsideTreeAddress node member ⟨w,h⟩) else false

theorem originalNodeDecoderExternalBits_eq (x : Qubits ambient) {w : Fin ambient}
    (h : w ∉ Set.range L.place) :
    L.originalNodeDecoderExternalBits node member (L.originalNodeDecoderActiveRead node member x).2 w = x w := by
  unfold originalNodeDecoderExternalBits
  rw [dif_pos h]
  exact L.originalNodeDecoderActiveRead_outsideTree node member x ⟨w,h⟩

theorem originalNodeDecoderActivePlace_root (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v) :
    let root := cczTreeRoot hDepth
    let members := cczStateMembers (depth := depth) first state.verifierState
    L.originalNodeDecoderActivePlace root members = targetCCZRootPlacement L hDepth first state := by
  intro root members
  apply Function.Embedding.ext
  intro ⟨j,w⟩
  exact L.originalNodeDecoderActivePlace_at root members j w

/-- In the exact active decoder chart, the frozen original CCZ
resource consists of its retained magic factor and its original
unopened auxiliaries in the same external coordinates. -/
theorem originalNodeDecoderActiveRead_frozenResource (hDepth : 0 < depth)
    (hDigits : ∀ d ∈ L.keys, d.length ≤ 2) (first : ℕ) (state : NativeCCZKeyState v)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (bank : TargetCCZAuxiliaryBank v before.length depth L.roster) :
    let root := cczTreeRoot hDepth
    let members := cczStateMembers (depth := depth) first state.verifierState
    let place := targetCCZRootPlacement L hDepth first state
    let keys := state.live place (targetCCZRootOrigin L hDepth first state hDigits)
    let original (p : TargetCCZAuxPacket) :=
      let o := bank.keyOrigin p
      nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
    let auxiliary (r : L.OriginalDecoderExternalReference root members) :=
      targetCCZFreshResource π order original L.targetUseFreshPlacement (L.originalNodeDecoderExternalBits root members r)
    ∀ (η : L.OriginalDecoderExternalReference root members → ℂ) (x : Qubits ambient),
      let a := L.originalNodeDecoderActiveRead root members x
      originalDecoderLiveMagicColumn π keys (fun r => auxiliary r * η r) a =
        targetFrozenCCZResource L hDepth hDigits first state π order bank x * η a.2 := by
  intro root members place keys original auxiliary η x a
  have hActive : a.1 = (ambientPacketBasis place x).1 :=
    (L.originalNodeDecoderTerminalBasis_active root members x).trans
      (congrArg (fun p => (ambientPacketBasis p x).1) (L.originalNodeDecoderActivePlace_root hDepth first state))
  have hAux : auxiliary a.2 = targetCCZFreshResource π order original L.targetUseFreshPlacement x := by
    apply targetCCZFreshResource_congrBits
    intro p
    exact L.originalNodeDecoderExternalBits_eq root members x (L.targetUseFresh_not_tree p.1 p.2)
  unfold originalDecoderLiveMagicColumn targetFrozenCCZResource
  change authenticatedMagicColumn π keys a.1 * (auxiliary a.2 * η a.2) = _
  rw [hActive,hAux]
  exact (mul_assoc _ _ _).symm

end TriorthogonalCCZ.CCZGlobalPreparationLayout

/-- The final root ledger uses the same physical magic triple and
current pad book as the original selected target input. Its unopened
target auxiliary coordinates are the original root block's coordinates. -/
theorem TargetAcceptedLayout.selectedDecoderRoot_fromLedger {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = run.roster)
    (hDepth : 0 < depth) (state : NativeCCZKeyState v)
    (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (i : TargetCCZIndex lam C)
    (retained : RegisterKeys v 3) :
    let j := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)
      (targetCCZRootIndexEquiv lam C i)
    let first := j.val*cczDistillationNodes depth
    let node := cczTreeRoot hDepth
    let member := cczStateMembers (depth := depth) first state.verifierState
    let L := B.originalCCZRootLayout run hJobs i
    let input := B.selectedPhysicalInput run hJobs hDepth state
    let keys := B.selectedPadInput run hJobs hDepth state initial
    state.live (targetCCZRootPlacement L hDepth first state) (targetCCZRootOrigin L hDepth first state B.keyDigits) = retained →
    input.root i = L.originalNodeDecoderActivePlace node member ∧
    input.auxiliary i = L.targetUseFreshPlacement ∧
    padComponents (Positions v) ∘ (keys.ccz i).1 = retained := by
  intro j first node member L input keys hRetained
  let root := run.rootAt j
  let Q := root.layout
  have hRootRoster : Q.roster = L.roster := root.rosterEq.trans
    (hRoster.symm.trans (B.originalCCZBlock_roster (hJobs.symm.trans root.jobsEq)).symm)
  have hPlace : input.root i = targetCCZRootPlacement Q hDepth first state ∧ input.auxiliary i = Q.targetUseFreshPlacement :=
    B.selectedPhysicalInput_ccz run hJobs hDepth state i
  have hInput : ∀ r, state.live (targetCCZRootPlacement Q hDepth first state)
      (targetCCZRootOrigin Q hDepth first state root.keyDigits) r = padComponents (Positions v) ((keys.ccz i).1 r) :=
    (B.selectedPadInput_ccz run hJobs hDepth state initial i).1
  refine ⟨?_,?_,?_⟩
  · funext p
    have hTransport := Q.targetCCZRootPlacement_eq_of_roster L hRootRoster hDepth first state
    have hActive := L.originalNodeDecoderActivePlace_root hDepth first state
    exact (congrFun hPlace.1 p).trans (congrArg (fun f : Fin 3 × Fin (3*7^v) ↪ Fin ambient => f p)
      (hTransport.trans hActive.symm))
  · funext p
    exact (congrFun hPlace.2 p).trans (congrArg (fun f : TargetCCZAuxPacket × Fin (3*7^v) ↪ Fin ambient => f p)
      (Q.targetUseFreshPlacement_eq_of_roster L hRootRoster))
  · funext r
    have hAt := Q.targetCCZRootPad_eq_liveTreePad hDepth first state root.keyDigits r
    have hMove := Q.liveTreePad_eq_of_roster L hRootRoster root.keyDigits B.keyDigits state
      (node.retainedPacket member r)
    have hBack := L.targetCCZRootPad_eq_liveTreePad hDepth first state B.keyDigits r
    exact (hInput r).symm.trans (hAt.trans (hMove.trans (hBack.symm.trans (congrFun hRetained r))))

end

end QSampVerif
