import Theorems.Lem_QSampVerif_ProtocolCCZLiteralRosterReplay
import Theorems.Lem_QSampVerif_ProtocolCCZHonestDecoderTerminal
import Theorems.Lem_QSampVerif_ProtocolTargetActiveResourceWires

set_option autoImplicit false
set_option maxRecDepth 13500
set_option maxHeartbeats 50000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection

noncomputable section

private theorem pad_from_origin_congr {v : ℕ} {a b : List Str}
    (left : NativeRosterKeyOrigin v a) (right : NativeRosterKeyOrigin v b)
    (hRoster : a = b) (hOrigin : HEq left right) :
    nativePreparedPacketKeys left.kind v left.bank left.first left.height left.row =
      nativePreparedPacketKeys right.kind v right.bank right.first right.height right.row := by
  subst b
  rw [eq_of_heq hOrigin]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P Q : CCZGlobalPreparationLayout v depth ambient before after)

/-- A live pad lookup on an original packet depends on the shared
serialized preparation bank and the stored updates on the same wire. -/
theorem liveTreePad_eq_of_roster (hRoster : P.roster = Q.roster)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2)
    (s : NativeCCZKeyState v) (a : CCZTreePacket depth) : P.liveTreePad hP s a = Q.liveTreePad hQ s a := by
  have hPad : P.originalPacketPad a hP = Q.originalPacketPad a hQ :=
    pad_from_origin_congr _ _ hRoster (P.originalPacketKey_heq Q hRoster a hP hQ)
  have hPlace := P.place_eq_of_roster Q hRoster
  exact congrArg₂ (fun (place : CCZTreePacket depth × Fin (3*7^v) ↪ Fin ambient) pad =>
    (s.pads[(place (a,⟨0,by positivity⟩)).val]?.getD none).getD pad) hPlace hPad

/-- Original target auxiliaries have the same physical addresses in
any realization of the same serialized root roster. -/
theorem targetUseFreshPlacement_eq_of_roster (hRoster : P.roster = Q.roster) :
    P.targetUseFreshPlacement = Q.targetUseFreshPlacement := by
  let place : TargetCCZAuxPacket × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after) :=
    ⟨fun q => targetCCZFreshPreparedAddress v depth before after q.1 q.2,
      targetCCZFreshPreparedAddress_injective v depth before after⟩
  unfold targetUseFreshPlacement
  exact congrArg place.trans (preparationRosterWirePlacement_eq_of_roster v depth ambient (cczGlobalJobs depth before after)
    P.bits P.base P.sourceRounds Q.bits Q.base Q.sourceRounds P.π Q.π P.tapes P.keys Q.tapes Q.keys
    P.tapes_length Q.tapes_length P.dataFits Q.dataFits P.keysFit Q.keysFit hRoster)

theorem targetCCZRootPlacement_eq_of_roster (hRoster : P.roster = Q.roster)
    (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v) :
    targetCCZRootPlacement P hDepth first state = targetCCZRootPlacement Q hDepth first state := by
  unfold targetCCZRootPlacement
  exact congrArg (CCZTreeNode.placePackets
    (cczRetainedPacket (cczTreeRoot hDepth) (cczStateMembers first state.verifierState))) (P.place_eq_of_roster Q hRoster)

private theorem targetCCZRootKeys_eq_of_roster (hRoster : P.roster = Q.roster)
    (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2) :
    state.live (targetCCZRootPlacement P hDepth first state) (targetCCZRootOrigin P hDepth first state hP) =
      state.live (targetCCZRootPlacement Q hDepth first state) (targetCCZRootOrigin Q hDepth first state hQ) := by
  funext r
  exact (P.targetCCZRootPad_eq_liveTreePad hDepth first state hP r).trans
    ((P.liveTreePad_eq_of_roster Q hRoster hP hQ state _).trans
      (Q.targetCCZRootPad_eq_liveTreePad hDepth first state hQ r).symm)

private def originalAuxKeys {v base depth : ℕ} {bank : List Str}
    (a : TargetCCZAuxiliaryBank v base depth bank) (p : TargetCCZAuxPacket) : Pad (Positions v) :=
  let o := a.keyOrigin p
  nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row

private theorem originalAuxKeys_transport {v base depth : ℕ} {a b : List Str} (h : a = b)
    (A : TargetCCZAuxiliaryBank v base depth a) :
    originalAuxKeys A = originalAuxKeys (cast (congrArg (TargetCCZAuxiliaryBank v base depth) h) A) := by
  subst b
  rfl

private theorem targetFrozenCCZResource_congr (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (B : TargetCCZAuxiliaryBank v before.length depth Q.roster)
    (hPlace : targetCCZRootPlacement P hDepth first state = targetCCZRootPlacement Q hDepth first state)
    (hFresh : P.targetUseFreshPlacement = Q.targetUseFreshPlacement)
    (hRoot : state.live (targetCCZRootPlacement P hDepth first state) (targetCCZRootOrigin P hDepth first state hP) =
      state.live (targetCCZRootPlacement Q hDepth first state) (targetCCZRootOrigin Q hDepth first state hQ))
    (hAux : originalAuxKeys A = originalAuxKeys B) :
    targetFrozenCCZResource P hDepth hP first state π order A = targetFrozenCCZResource Q hDepth hQ first state π order B := by
  funext x
  have hMagic := congrArg₂ (fun k (place : Fin 3 × Fin (3*7^v) ↪ Fin ambient) =>
    authenticatedMagicColumn π k (ambientPacketBasis place x).1) hRoot hPlace
  have hColumns := congrArg₂ (fun k (place : TargetCCZAuxPacket × Fin (3*7^v) ↪ Fin ambient) =>
    targetCCZFreshResource π order k place x) hAux hFresh
  exact congrArg₂ (· * ·) hMagic hColumns

/-- The fixed original target factor and all of its physical wires
agree across realizations of the same accepted root roster. -/
theorem targetFrozenCCZ_eq_of_roster (hRoster : P.roster = Q.roster)
    (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) :
    let A' : TargetCCZAuxiliaryBank v before.length depth Q.roster := cast (congrArg (TargetCCZAuxiliaryBank v before.length depth) hRoster) A
    targetFrozenCCZResource P hDepth hP first state π order A =
      targetFrozenCCZResource Q hDepth hQ first state π order A' ∧
    targetFrozenCCZWires P hDepth first state = targetFrozenCCZWires Q hDepth first state := by
  intro A'
  have hPlace := P.targetCCZRootPlacement_eq_of_roster Q hRoster hDepth first state
  have hFresh := P.targetUseFreshPlacement_eq_of_roster Q hRoster
  refine ⟨targetFrozenCCZResource_congr P Q hDepth first state hP hQ π order A A' hPlace hFresh
    (targetCCZRootKeys_eq_of_roster P Q hRoster hDepth first state hP hQ) (@originalAuxKeys_transport v before.length depth P.roster Q.roster hRoster A),?_⟩
  exact congrArg₂ (fun (root : Fin 3 × Fin (3*7^v) ↪ Fin ambient)
    (fresh : TargetCCZAuxPacket × Fin (3*7^v) ↪ Fin ambient) => Set.range root ∪ Set.range fresh) hPlace hFresh

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
