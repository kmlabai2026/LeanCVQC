import Theorems.Lem_QSampVerif_ProtocolCCZRetainedKeyReplay
import Theorems.Lem_QSampVerif_ProtocolTargetCCZOriginalLayout
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZFreeze
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourColumns
import Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptRoots

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation TriorthogonalCCZ
open HNTest.NativeMeasurement
open scoped Classical

noncomputable section

/-- Packet extraction and the original terminal CNOT key update depend
only on the replayed surviving word of that job. -/
theorem nativePreparedPacketKeys_eq_of_replayedWord (k : PreparationTreeKind) (v : ℕ)
    (left right : List (Str × List Str)) (first height : ℕ)
    (h : distillationReplayKey (k.distillationOrientation v) (terminalDistillationLeaves left) first height =
      distillationReplayKey (k.distillationOrientation v) (terminalDistillationLeaves right) first height) :
    nativePreparedPacketKeys k v left first height = nativePreparedPacketKeys k v right first height := by
  have hPacket :
      distillationReplayPacketKey (k.distillationOrientation v) left first height =
        distillationReplayPacketKey (k.distillationOrientation v) right first height := by
    funext r
    unfold distillationReplayPacketKey
    rw [h]
  cases k <;> simp only [nativePreparedPacketKeys,hPacket]

namespace TargetAcceptedLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (L M : TargetAcceptedLayout v depth ambient lam C)

/-- The packet key records of a single job on the actual original
accepted preparation roster. -/
def originalPreparationBank (j : Fin (protocolPreparationJobs lam C).length) : List (Str × List Str) :=
  (preparationRosterLeafPlacement v depth L.bits L.base ambient L.sourceRounds L.perm
    (protocolPreparationJobs lam C) L.tapes L.keys L.tapesLength L.dataFits L.keysFit j).distillationBank L.keys

theorem originalPreparationBank_at (j : Fin (protocolPreparationJobs lam C).length) :
    L.roster[j.val]? = some (distillationKeyRecords (L.originalPreparationBank j)) := by
  let B := preparationRosterLeafPlacement v depth L.bits L.base ambient L.sourceRounds L.perm
    (protocolPreparationJobs lam C) L.tapes L.keys L.tapesLength L.dataFits L.keysFit j
  have h := preparationRosterLeafPlacement_at v depth L.bits L.base ambient L.sourceRounds L.perm
    (protocolPreparationJobs lam C) L.tapes L.keys L.tapesLength L.dataFits L.keysFit j
  exact h.trans (congrArg some (B.distillationBank_encode L.keys).symm)

/-- A retained preparation word is a full CCZ leaf word or the sole
surviving Four root word at that same original job. -/
def originalRetainedPreparationWord (j : Fin (protocolPreparationJobs lam C).length) (first height : ℕ) :
    (Fin ((protocolPreparationJobs lam C)[j].resourceRows v) → ZMod 2) ×
      (Fin ((protocolPreparationJobs lam C)[j].resourceRows v) → ZMod 2) :=
  distillationReplayKey ((protocolPreparationJobs lam C)[j].distillationOrientation v)
    (terminalDistillationLeaves (L.originalPreparationBank j)) first height

theorem originalRetainedPreparationWord_keptFour (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (i : Fin (fourPreparationJobIndices (protocolPreparationJobs lam C)).length) :
    L.originalRetainedPreparationWord (FourRosterReplay.originalRosterJobIndex (protocolPreparationJobs lam C) i) 0 depth =
      (L.fourReplay gates reports hSlots).originalRosterKeyTape.1 i :=
  ((L.fourReplay gates reports hSlots).originalRosterKeyTape_kept i).symm

/-- The common post-Four data, with no constraint on the original
measured Four pad fibers. -/
structure RetainedFourBankEq : Prop where
  place : L.place = M.place
  perm : L.perm = M.perm
  leaf : ∀ j : Fin (protocolPreparationJobs lam C).length,
    (protocolPreparationJobs lam C)[j] = .ccz → ∀ first < ((protocolPreparationJobs lam C)[j]).realCopies depth,
      L.originalRetainedPreparationWord j first 0 = M.originalRetainedPreparationWord j first 0
  root : ∀ j : Fin (protocolPreparationJobs lam C).length, (protocolPreparationJobs lam C)[j] ≠ .ccz →
    L.originalRetainedPreparationWord j 0 depth = M.originalRetainedPreparationWord j 0 depth

theorem RetainedFourBankEq.rootPacketKeys {L M : TargetAcceptedLayout v depth ambient lam C}
    (h : L.RetainedFourBankEq M) (j : Fin (protocolPreparationJobs lam C).length)
    (k : PreparationTreeKind) (hk : (protocolPreparationJobs lam C)[j] = k) (hFour : k ≠ .ccz) :
    nativePreparedPacketKeys k v (L.originalPreparationBank j) 0 depth =
      nativePreparedPacketKeys k v (M.originalPreparationBank j) 0 depth := by
  subst k
  exact nativePreparedPacketKeys_eq_of_replayedWord _ v _ _ 0 depth (h.root j hFour)

/-- Equality of the retained part of the independent original key tape
is precisely the Four-root equality needed by the later stages. -/
theorem retainedFourBankEq_of_keyTape (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hPlace : L.place = M.place) (hPerm : L.perm = M.perm)
    (hLeaf : ∀ j : Fin (protocolPreparationJobs lam C).length,
      (protocolPreparationJobs lam C)[j] = .ccz → ∀ first < ((protocolPreparationJobs lam C)[j]).realCopies depth,
        L.originalRetainedPreparationWord j first 0 = M.originalRetainedPreparationWord j first 0)
    (hRoot : (L.fourReplay gates reports hSlots).originalRosterKeyTape.1 =
      (M.fourReplay gates reports hSlots).originalRosterKeyTape.1) :
    L.RetainedFourBankEq M := by
  refine ⟨hPlace,hPerm,hLeaf,?_⟩
  intro j hj
  let jobs := protocolPreparationJobs lam C
  obtain ⟨i,hi⟩ := (FourRosterReplay.originalRosterJobEquiv jobs).surjective ⟨j,hj⟩
  have hIndex : FourRosterReplay.originalRosterJobIndex jobs i = j := congrArg Subtype.val hi
  subst j
  rw [L.originalRetainedPreparationWord_keptFour gates reports hSlots i,
    M.originalRetainedPreparationWord_keptFour gates reports hSlots i,hRoot]

private theorem originalCCZBlock_pad {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (h : L.RetainedFourBankEq M) (a : CCZTreePacket depth) :
    (L.originalCCZBlock hJobs).originalPacketPad a L.keyDigits =
      (M.originalCCZBlock hJobs).originalPacketPad a M.keyDigits := by
  let P := L.originalCCZBlock hJobs
  let Q := M.originalCCZBlock hJobs
  let jobs := cczGlobalJobs depth before after
  let original := protocolPreparationJobs lam C
  let bank (Z : CCZGlobalPreparationLayout v depth ambient before after) (j : Fin jobs.length) :=
    (preparationRosterLeafPlacement v depth Z.bits Z.base ambient Z.sourceRounds Z.π jobs Z.tapes Z.keys
      Z.tapes_length Z.dataFits Z.keysFit j).distillationBank Z.keys
  have hTransport (j : Fin jobs.length) (first height : ℕ)
      (hDepth : (jobs[j] = .ccz ∧ height = 0 ∧ first < (jobs[j]).realCopies depth) ∨
        (jobs[j] ≠ .ccz ∧ first = 0 ∧ height = depth)) :
      nativePreparedPacketKeys jobs[j] v (bank P j) first height =
        nativePreparedPacketKeys jobs[j] v (bank Q j) first height := by
    have transfer (js : List PreparationTreeKind) (e : original = js) (i : Fin js.length)
        (hDepth : (js[i] = .ccz ∧ height = 0 ∧ first < (js[i]).realCopies depth) ∨
          (js[i] ≠ .ccz ∧ first = 0 ∧ height = depth)) :
        let bank' (Z : TargetAcceptedLayout v depth ambient lam C) :=
          (preparationRosterLeafPlacement v depth Z.bits Z.base ambient Z.sourceRounds Z.perm js Z.tapes Z.keys
            (by rw [← e]; exact Z.tapesLength) (by rw [← e]; exact Z.dataFits)
            (by rw [← e]; exact Z.keysFit) i).distillationBank Z.keys
        nativePreparedPacketKeys js[i] v (bank' L) first height =
          nativePreparedPacketKeys js[i] v (bank' M) first height := by
      subst js
      apply nativePreparedPacketKeys_eq_of_replayedWord
      rcases hDepth with ⟨hc,rfl,hFirst⟩ | ⟨hc,rfl,rfl⟩
      · exact h.leaf i hc first hFirst
      · exact h.root i hc
    exact transfer jobs hJobs j hDepth
  rcases a with ⟨leaf,r⟩ | ⟨node,p⟩
  · let j := cczGlobalLeafJob depth before after
    let hKind := cczGlobalLeafJob_kind depth before after
    have hFirst : leaf.val < (jobs[j]).realCopies depth := by
      change leaf.val < ((cczGlobalJobs depth before after)[j.val]'j.isLt).realCopies depth
      rw [hKind]
      exact leaf.isLt
    exact congrFun (hTransport j leaf.val 0 (Or.inl ⟨hKind,rfl,hFirst⟩))
      (Fin.cast (congrArg PreparationTreeKind.logicalWires hKind.symm) r)
  · let e := cczPreparedAuxPacketEquiv p
    let j := cczGlobalAuxJob before after node e
    let hKind := cczGlobalAuxJob_kind before after node e
    have hAux (s : CCZPreparedAuxPacket) : s.kind ≠ .ccz := by
      rcases s with a | (a | (a | a)) <;> intro he <;> cases he
    have hExcept : jobs[j] ≠ .ccz := fun hj => hAux e (hKind.symm.trans hj)
    exact congrFun (hTransport j 0 depth (Or.inr ⟨hExcept,rfl,rfl⟩))
      (Fin.cast (congrArg PreparationTreeKind.logicalWires hKind.symm) e.packet)

private theorem originalPacketPad_eq_of_roster
    {before after : List PreparationTreeKind} (P Q : CCZGlobalPreparationLayout v depth ambient before after)
    (hRoster : P.roster = Q.roster) (a : CCZTreePacket depth)
    (hP : ∀ k ∈ P.keys,k.length ≤ 2) (hQ : ∀ k ∈ Q.keys,k.length ≤ 2) :
    P.originalPacketPad a hP = Q.originalPacketPad a hQ := by
  have key_congr {left right : List Str} (p : NativeRosterKeyOrigin v left) (q : NativeRosterKeyOrigin v right)
      (hList : left = right) (hEq : HEq p q) :
      nativePreparedPacketKeys p.kind v p.bank p.first p.height p.row =
        nativePreparedPacketKeys q.kind v q.bank q.first q.height q.row := by
    subst right
    rw [eq_of_heq hEq]
  exact key_congr _ _ hRoster (P.originalPacketKey_heq Q hRoster a hP hQ)

/-- The original Section 10 controllers at the two actual banks agree
on all effective keys and addresses used after the accepted Four cut. -/
theorem RetainedFourBankEq.cczRun {L M : TargetAcceptedLayout v depth ambient lam C} (h : L.RetainedFourBankEq M)
    (R T : NativeCCZRun v depth ambient) (hJobsR : R.jobs = protocolPreparationJobs lam C)
    (hJobsT : T.jobs = protocolPreparationJobs lam C)
    (hPermR : L.perm = flatTrapPermutation R.π) (hPermT : M.perm = flatTrapPermutation T.π)
    (hRosterR : L.roster = R.roster) (hRosterT : M.roster = T.roster) (hOrder : R.orders = T.orders) :
    R.RetainedKeysEq T := by
  have hPiFlat := hPermR.symm.trans (h.perm.trans hPermT)
  have hPi : R.π = T.π := by
    apply Equiv.ext
    intro p
    have he := congrArg (fun q : Equiv.Perm (Fin (3*7^v)) => PreparationTreeKind.reportPerm v q p) hPiFlat
    simpa only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply] using he
  refine ⟨hJobsR.trans hJobsT.symm,hPi,hOrder,?_⟩
  intro i hi hj
  let P := R.rootAt ⟨i,hi⟩
  let Q := T.rootAt ⟨i,hj⟩
  have hPos : P.before.length = Q.before.length := by
    rw [P.prefixLength,Q.prefixLength]
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
      ((congrArg (fun jobs => (cczRootJobIndices jobs)[i]?) (hJobsR.trans hJobsT.symm)).trans
        (List.getElem?_eq_getElem hj)))
  have agree {before after before' after' : List PreparationTreeKind}
      (X : CCZGlobalPreparationLayout v depth ambient before after) (Y : CCZGlobalPreparationLayout v depth ambient before' after')
      (eX : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
      (eY : protocolPreparationJobs lam C = cczGlobalJobs depth before' after')
      (hPos : before.length = before'.length) (hX : X.roster = L.roster) (hY : Y.roster = M.roster)
      (dX : ∀ k ∈ X.keys,k.length ≤ 2) (dY : ∀ k ∈ Y.keys,k.length ≤ 2) :
      X.place = Y.place ∧ ∀ a, X.originalPacketPad a dX = Y.originalPacketPad a dY := by
    obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq (eX.symm.trans eY) hPos
    let X' := L.originalCCZBlock eX
    let Y' := M.originalCCZBlock eY
    have hx : X.roster = X'.roster := hX.trans (L.originalCCZBlock_roster eX).symm
    have hy : Y.roster = Y'.roster := hY.trans (M.originalCCZBlock_roster eY).symm
    have hp : X'.place = Y'.place := by
      apply Function.Embedding.ext
      intro a
      exact (L.originalCCZBlock_place eX a).trans
        ((congrArg (fun e : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient =>
          e (eX.symm ▸ cczTreePreparedAddress v depth before after a)) h.place).trans (M.originalCCZBlock_place eY a).symm)
    refine ⟨(X.place_eq_of_roster X' hx).trans (hp.trans (Y.place_eq_of_roster Y' hy).symm),?_⟩
    intro a
    exact (originalPacketPad_eq_of_roster X X' hx a dX L.keyDigits).trans
      ((L.originalCCZBlock_pad M eX h a).trans (originalPacketPad_eq_of_roster Y Y' hy a dY M.keyDigits).symm)
  exact agree P.layout Q.layout (hJobsR.symm.trans P.jobsEq) (hJobsT.symm.trans Q.jobsEq)
    hPos (P.rosterEq.trans hRosterR.symm) (Q.rosterEq.trans hRosterT.symm) P.keyDigits Q.keyDigits

end TargetAcceptedLayout

end

end QSampVerif
