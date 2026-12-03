import Theorems.Lem_QSampVerif_ProtocolTargetCCZLocalBank
import Theorems.Lem_QSampVerif_ProtocolTargetHonestReadout
import Theorems.Lem_QSampVerif_PaddedEvalTest

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ NativeEvalProgram

/-- Serialized raw readout bits and ordered physical packet words uniquely
determine one another, without removing any private masks. -/
def nativeRawPacketEquiv (v count : ℕ) : Qubits (count*(3*7^v)) ≃ (Fin count → Report v) where
  toFun := nativeRawPacket
  invFun := fun raw j =>
    let p := (finProdFinEquiv : Fin count × Fin (3*7^v) ≃ Fin (count*(3*7^v))).symm j
    decide (raw p.1 (finProdFinEquiv.symm p.2) = 1)
  left_inv := by
    intro raw
    funext j
    let e := (finProdFinEquiv : Fin count × Fin (3*7^v) ≃ Fin (count*(3*7^v)))
    let p := e.symm j
    change decide (((raw (e (p.1,finProdFinEquiv (finProdFinEquiv.symm p.2)))).toNat : ZMod 2) = 1) = raw j
    rw [Equiv.apply_symm_apply,show e p = j from e.apply_symm_apply j]
    exact (by decide : ∀ b : Bool, decide ((b.toNat : ZMod 2) = 1) = b) _
  right_inv := by
    intro raw
    funext i p
    let e := (finProdFinEquiv : Fin count × Fin (3*7^v) ≃ Fin (count*(3*7^v)))
    change ((decide (raw (e.symm (e (i,finProdFinEquiv p))).1
      (finProdFinEquiv.symm (e.symm (e (i,finProdFinEquiv p))).2) = 1)).toNat : ZMod 2) = raw i p
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (by decide : ∀ b : ZMod 2, ((decide (b = 1)).toNat : ZMod 2) = b) _

/-- Evaluation of one ordered physical report agrees with its complete
public padded reply, using the exact native width. -/
theorem evalReport_isPadded {reports count : ℕ} (E : EvalCircuit) (hw : E.outW.length = count) (hCount : count ≤ reports)
    (x : Qubits E.N) : evalReport E reports x = paddedOutcome hCount (evalReport E count x) := by
  funext j
  change ((E.outW[j.val]?).map x).getD false =
    if h : j.val < count then evalReport E count x ⟨j.val,h⟩ else false
  by_cases h : j.val < count
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h,List.getElem?_eq_none (hw.trans_le (Nat.le_of_not_gt h))]
    rfl

/-- One actual target CCZ command, supplied with a padded reply of the
original grouped readout, realizes the shared local projector on the
same original core and all untouched reference coordinates. -/
theorem targetCCZSharedReadout_eq_local {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (s : Fin 10)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (hCount : (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (ψ : QState ambient) :
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (targetCCZReadPlacement split tracks selected s place)
    let reply := paddedOutcome hCount ((nativeRawPacketEquiv v (cczUseReadWord s).length).symm (raw s))
    ∀ (hGates : E.circ.flatten.length ≤ gates),
      sharedEvalCoreStep ψ (⟨E,le_rfl,hGates,reply⟩ : SharedEvalRecord ambient gates reports) =
        nativeLocalUseProjected split tracks selected 0 raw s (targetCCZLocalBankPlace place) ψ := by
  classical
  intro E reply hGates
  let n := (cczUseReadWord s).length*(3*7^v)
  let bankPlace := targetCCZLocalBankPlace place
  let F := nativeLocalUseEval split tracks selected 0 s bankPlace
  have hEval : F = E := targetCCZLocalBank_eval place split tracks selected s
  have hWidth : E.outW.length = n := (packetCliffordEval_sizes _ _ _).2
  funext x
  trans (if evalReport E reports x = reply then runLayered E.circ ψ x else 0)
  · exact sharedEvalCoreStep_fullWidth E hGates reply ψ x
  rw [evalReport_isPadded E hWidth hCount x]
  change (if paddedOutcome hCount (evalReport E n x) = paddedOutcome hCount ((nativeRawPacketEquiv v _).symm (raw s)) then
    runLayered E.circ ψ x else 0) = _
  let he := nativeRawPacketEquiv v (cczUseReadWord s).length
  have hRaw : evalReport E n x = he.symm (raw s) ↔ ∀ r, nativeRawPacket (evalReport E n x) r = raw s r := by
    constructor
    · intro h r
      exact congrFun ((congrArg he h).trans (he.apply_symm_apply (raw s))) r
    · intro h
      apply he.injective
      exact (funext h).trans (he.apply_symm_apply (raw s)).symm
  have hGuard : (paddedOutcome hCount (evalReport E n x) = paddedOutcome hCount (he.symm (raw s))) ↔
      ∀ r, nativeRawPacket (evalReport E n x) r = raw s r := (paddedOutcome hCount).injective.eq_iff.trans hRaw
  trans (if ∀ r, nativeRawPacket (evalReport E n x) r = raw s r then runLayered E.circ ψ x else 0)
  · exact if_congr hGuard rfl rfl
  symm
  change (if ∀ r, nativeRawPacket (evalReport F n x) r = raw s r then runLayered F.circ ψ x else 0) = _
  have hReport : evalReport F n x = evalReport E n x :=
    EvalCircuit.evalReport_congr (show F.N = ambient from rfl) (show E.N = ambient from rfl) hEval n x
  have hCircuit : (F.circ : Layered ambient) = (E.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr (show F.N = ambient from rfl) (show E.N = ambient from rfl) hEval)
  rw [hReport,hCircuit]
  rfl

/-- Completed member choices give exactly the same physical read at a cut
as any earlier state agreeing on all choices available at that cut. -/
theorem targetCCZReadPlacement_agrees {v ambient : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (early late : Fin 3 → Bool) (s : Fin 10)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → early g = late g) :
    targetCCZReadPlacement split tracks early s place = targetCCZReadPlacement split tracks late s place := by
  apply Function.Embedding.ext
  intro a
  have h := cczUseReadRole_agrees split tracks (fun _ => early) (fun _ => late) 0 s hKnown a.1
  change place (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => early)
      (cczUseReadRole split tracks 0 s a.1)),a.2) =
    place (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => late)
      (cczUseReadRole split tracks 0 s a.1)),a.2)
  rw [h]

/-- One literal native target read with its full padded report, on the
physical member addresses known at this cut. -/
noncomputable def targetCCZSharedUseRecord {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (s : Fin 10) : SharedEvalRecord ambient gates reports :=
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (targetCCZReadPlacement split tracks (member s) s place)
  let reply := paddedOutcome (hCount s) ((nativeRawPacketEquiv v (cczUseReadWord s).length).symm (raw s))
  ⟨E,le_rfl,(packetCliffordEval_sizes _ _ _).1.le.trans (hGates s),reply⟩

/-- Feed the same ten literal padded records through the placed target
wires, resolving each member as it is known at the respective cut. -/
noncomputable def targetCCZSharedUsePrefix {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ : QState ambient) (s : Fin 11) : QState ambient :=
  Fin.induction ψ (fun r φ => sharedEvalCoreStep φ (targetCCZSharedUseRecord place split tracks member raw hCount hGates r)) s

/-- The adaptive physical CCZ prefix is the actual chronological fold
over its complete padded command records, for every starting core state. -/
theorem targetCCZSharedUsePrefix_foldl {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ : QState ambient) (s : Fin 11) :
    targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s =
      ((List.ofFn (targetCCZSharedUseRecord place split tracks member raw hCount hGates)).take s.val).foldl sharedEvalCoreStep ψ := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    let records := List.ofFn (targetCCZSharedUseRecord place split tracks member raw hCount hGates)
    have hs : s.val < records.length := by simpa only [records,List.length_ofFn] using s.isLt
    rw [show List.take s.succ.val records = List.take s.val records ++ [records[s.val]] from List.take_succ_eq_append_getElem hs,
      List.foldl_append]
    change sharedEvalCoreStep (targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s.castSucc)
      (targetCCZSharedUseRecord place split tracks member raw hCount hGates s) = _
    rw [ih]
    exact congrArg (sharedEvalCoreStep _) (List.getElem_ofFn hs).symm

/-- Every original chronological target projector equals the native
local-bank prefix. The reported orders may be chosen adaptively. -/
theorem targetCCZSharedUsePrefix_eq_local {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool) (chosen : Fin 3 → Bool)
    (hKnown : ∀ s g, (cczUseControlCut g).val ≤ s.val → member s g = chosen g)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ : QState ambient) (s : Fin 11) :
    targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s =
      nativeLocalUsePrefix split tracks chosen 0 raw (targetCCZLocalBankPlace place) ψ s := by
  induction s using Fin.induction with
  | zero => rfl
  | succ r ih =>
    unfold targetCCZSharedUsePrefix nativeLocalUsePrefix at ih ⊢
    rw [Fin.induction_succ,Fin.induction_succ,ih]
    have hPlace := targetCCZReadPlacement_agrees place split tracks (member r) chosen r (hKnown r)
    let record (p : Fin (cczUseReadRoleCount r) × Fin (3*7^v) ↪ Fin ambient) : SharedEvalRecord ambient gates reports :=
      ⟨packetCliffordEval (cczUseReadGateWord r) (cczUseReadWord r) p,le_rfl,
        (packetCliffordEval_sizes _ _ _).1.le.trans (hGates r),
        paddedOutcome (hCount r) ((nativeRawPacketEquiv v (cczUseReadWord r).length).symm (raw r))⟩
    change sharedEvalCoreStep _ (record (targetCCZReadPlacement split tracks (member r) r place)) = _
    rw [congrArg record hPlace]
    exact targetCCZSharedReadout_eq_local place split tracks chosen r raw (hCount r) _ _

end QSampVerif
