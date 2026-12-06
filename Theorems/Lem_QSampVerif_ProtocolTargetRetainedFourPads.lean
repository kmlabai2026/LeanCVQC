import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourBank
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadInput
import Theorems.Lem_QSampVerif_ProtocolTargetPublicCommands

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
open Distillation TriorthogonalCCZ TriorthogonalCCZ.CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (L M : TargetAcceptedLayout v depth ambient lam C)

private theorem targetAuxKeyBank_eq_preparationBank {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hRoster : P.roster = L.roster)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (p : TargetCCZAuxPacket)
    (j : Fin (protocolPreparationJobs lam C).length) (hj : j.val = before.length+p.jobOffset) :
    (A.keyOrigin p).bank = L.originalPreparationBank j := by
  have h : P.roster[before.length+p.jobOffset]? = some (distillationKeyRecords (A.keyOrigin p).bank) :=
    (List.getElem?_eq_getElem (A.jobFits p)).trans (congrArg some (A.original p))
  have hAt := (congrArg (fun rows : List Str => rows[before.length+p.jobOffset]?) hRoster).symm.trans h
  have hGet := (congrArg (fun i : ℕ => L.roster[i]?) hj).trans hAt
  exact distillationKeyRecords_injective (Option.some.inj (hGet.symm.trans (L.originalPreparationBank_at j)))

/-- The actual selected original target key bundle is unchanged when
the retained preparation keys and the original Section 10 state agree. -/
theorem RetainedFourBankEq.selectedPadInput {L M : TargetAcceptedLayout v depth ambient lam C} (h : L.RetainedFourBankEq M)
    (R T : NativeCCZRun v depth ambient) (hJobsR : R.jobs = protocolPreparationJobs lam C)
    (hJobsT : T.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (s : NativeCCZKeyState v)
    (hRosterR : L.roster = R.roster) (hRosterT : M.roster = T.roster) (hReplay : R.RetainedKeysEq T)
    (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) :
    L.selectedPadInput R hJobsR hDepth s initial = M.selectedPadInput T hJobsT hDepth s initial := by
  let left := L.selectedPadInput R hJobsR hDepth s initial
  let right := M.selectedPadInput T hJobsT hDepth s initial
  have hH (i : TargetHadamardIndex lam C) : left.hadamard i = right.hadamard i := by
    let q := targetHadamardOperand i
    let hGate := targetHadamardOperand_gate i
    let j : Fin (protocolPreparationJobs lam C).length :=
      ⟨targetInstructionRosterBase lam C i.val.val,(List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i.val q hGate)).choose⟩
    have hj : (protocolPreparationJobs lam C)[j] = .hadamard :=
      (List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i.val q hGate)).choose_spec
    obtain ⟨X,_,_,_,hX,_⟩ := targetHadamardFromAcceptedRoster v depth L.bits L.base ambient L.sourceRounds lam C
      L.perm L.tapes L.keys L.tapesLength L.dataFits L.keysFit i.val q hGate
    obtain ⟨Y,_,_,_,hY,_⟩ := targetHadamardFromAcceptedRoster v depth M.bits M.base ambient M.sourceRounds lam C
      M.perm M.tapes M.keys M.tapesLength M.dataFits M.keysFit i.val q hGate
    have hBankX : X.distillationBank L.keys = L.originalPreparationBank j :=
      distillationKeyRecords_injective (Option.some.inj (hX.symm.trans (L.originalPreparationBank_at j)))
    have hBankY : Y.distillationBank M.keys = M.originalPreparationBank j :=
      distillationKeyRecords_injective (Option.some.inj (hY.symm.trans (M.originalPreparationBank_at j)))
    have hKey : distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v) (X.distillationBank L.keys) 0 depth =
        distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v) (Y.distillationBank M.keys) 0 depth := by
      rw [hBankX,hBankY]
      exact h.rootPacketKeys j .hadamard hj (by decide)
    have hLeft := L.selectedPadInput_hadamard R hJobsR hDepth s initial i X hX
    have hRight := M.selectedPadInput_hadamard T hJobsT hDepth s initial i Y hY
    apply Prod.ext
    · apply (padComponents (Positions v)).injective
      exact hLeft.1.trans ((congrFun hKey ⟨0,by decide⟩).trans hRight.1.symm)
    · apply (padComponents (Positions v)).injective
      exact hLeft.2.trans ((congrFun hKey ⟨1,by decide⟩).trans hRight.2.symm)
  have hC (i : TargetCCZIndex lam C) : left.ccz i = right.ccz i := by
    let idx := targetCCZRootIndexEquiv lam C i
    let first := idx.val*cczDistillationNodes depth
    let l := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobsR.symm) idx
    let r := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobsT.symm) idx
    let X := R.rootAt l
    let Y := T.rootAt r
    let P := X.layout
    let Q := Y.layout
    have hPos : X.before.length = Y.before.length := by
      have hl : (cczRootJobIndices R.jobs)[idx.val]? = some X.before.length :=
        (List.getElem?_eq_getElem l.isLt).trans (congrArg some X.prefixLength.symm)
      have hr : (cczRootJobIndices T.jobs)[idx.val]? = some Y.before.length :=
        (List.getElem?_eq_getElem r.isLt).trans (congrArg some Y.prefixLength.symm)
      rw [hJobsR] at hl
      rw [hJobsT] at hr
      exact Option.some.inj (hl.symm.trans hr)
    obtain ⟨hPlace,hPad⟩ := hReplay.packet idx.val l.isLt r.isLt
    have hLeft := L.selectedPadInput_ccz R hJobsR hDepth s initial i
    have hRight := M.selectedPadInput_ccz T hJobsT hDepth s initial i
    apply Prod.ext
    · funext j
      apply (padComponents (Positions v)).injective
      let a : CCZTreePacket depth := (cczTreeRoot hDepth).retainedPacket (cczStateMembers first s.verifierState) j
      have hLive : P.liveTreePad X.keyDigits s a = Q.liveTreePad Y.keyDigits s a := by
        have hPlace' : P.place = Q.place := hPlace
        have hPad' : P.originalPacketPad a X.keyDigits = Q.originalPacketPad a Y.keyDigits := hPad a
        unfold liveTreePad
        rw [hPlace',hPad']
      calc
        _ = P.liveTreePad X.keyDigits s a := (hLeft.1 j).symm.trans
          (P.targetCCZRootPad_eq_liveTreePad hDepth first s X.keyDigits j)
        _ = Q.liveTreePad Y.keyDigits s a := hLive
        _ = _ := (Q.targetCCZRootPad_eq_liveTreePad hDepth first s Y.keyDigits j).symm.trans (hRight.1 j)
    · funext p
      apply (padComponents (Positions v)).injective
      let A := (P.targetAuxiliaryBank_exists X.keyDigits).choose
      let B := (Q.targetAuxiliaryBank_exists Y.keyDigits).choose
      let loc := targetCCZGlobalUseAuxJob depth X.before X.after p
      let e := X.jobsEq.symm.trans hJobsR
      let j := Fin.cast (congrArg List.length e) loc
      have hKind : (protocolPreparationJobs lam C)[j] = p.kind := by
        let m : ℕ := loc.val
        have hx := (List.getElem?_eq_getElem loc.isLt).trans
          (congrArg some (targetCCZGlobalUseAuxJob_kind depth X.before X.after p))
        have he := congrArg (fun js : List PreparationTreeKind => js[m]?) e
        exact Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans (he.symm.trans hx))
      have hFour : p.kind ≠ .ccz := by cases p <;> intro hp <;> cases hp
      have hl := L.targetAuxKeyBank_eq_preparationBank P (X.rosterEq.trans hRosterR.symm) A p j rfl
      have hr := M.targetAuxKeyBank_eq_preparationBank Q (Y.rosterEq.trans hRosterT.symm) B p j
        (congrArg (fun b : ℕ => b+p.jobOffset) hPos)
      have hKey : nativePreparedPacketKeys p.kind v (A.keyOrigin p).bank 0 depth p.row =
          nativePreparedPacketKeys p.kind v (B.keyOrigin p).bank 0 depth p.row := by
        rw [hl,hr]
        exact congrFun (h.rootPacketKeys j p.kind hKind hFour) p.row
      exact (hLeft.2 A p).symm.trans (hKey.trans (hRight.2 B p))
  have h0 : left.initial = right.initial := rfl
  have h1 : left.hadamard = right.hadamard := funext hH
  have h2 : left.ccz = right.ccz := funext hC
  have ext (a b : TargetPhysicalPadInput v lam C) (h0 : a.initial = b.initial)
      (h1 : a.hadamard = b.hadamard) (h2 : a.ccz = b.ccz) : a = b := by
    cases a
    cases b
    cases h0
    cases h1
    cases h2
    rfl
  exact ext left right h0 h1 h2

end

end QSampVerif.TargetAcceptedLayout
