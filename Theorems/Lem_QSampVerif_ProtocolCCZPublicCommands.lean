import Theorems.Lem_QSampVerif_ProtocolCCZRunSend
import Theorems.Lem_QSampVerif_ProtocolFourPublicGeometry
import Theorems.Lem_QSampVerif_CCZNativeUseMemberOrder
import Theorems.Lem_QSampVerif_CCZNativeCompactPlacement

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open TriorthogonalCCZ Distillation TrapCode CCZInjection
open scoped Classical

/-- An ordered disclosed selection fixes every original prepared
packet location, regardless of the encrypted terminal key table. -/
theorem preparationRosterWirePlacement_eq_of_publicSelection
    (v depth base ambient : ℕ) (jobs : List PreparationTreeKind)
    (bits₁ rounds₁ bits₂ rounds₂ : ℕ) (π₁ π₂ : Equiv.Perm (Fin (3*7^v)))
    (tapes₁ keys₁ tapes₂ keys₂ : List Str)
    (hLen₁ : jobs.length = tapes₁.length) (hLen₂ : jobs.length = tapes₂.length)
    (hData₁ : base+mbqcPlanVertices (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁) ≤ ambient)
    (hData₂ : base+mbqcPlanVertices (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂) ≤ ambient)
    (hKeys₁ : ((mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₁.length)
    (hKeys₂ : ((mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₂.length)
    (hSelected : ∀ j : Fin jobs.length, ((preparationRosterRevealRows v depth bits₁ π₁ jobs tapes₁).getD j.val ([],[])).2 =
      ((preparationRosterRevealRows v depth bits₂ π₂ jobs tapes₂).getD j.val ([],[])).2) :
    preparationRosterWirePlacement v depth bits₁ base ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ =
      preparationRosterWirePlacement v depth bits₂ base ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ := by
  ext ⟨j,l,row⟩
  let L := preparationRosterLeafPlacement v depth bits₁ base ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ j
  let R := preparationRosterLeafPlacement v depth bits₂ base ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ j
  have hL : L.selected.length = jobs[j].realCopies depth :=
    preparationRosterLeafPlacement_count v depth bits₁ base ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ j
  have hR : R.selected.length = jobs[j].realCopies depth :=
    preparationRosterLeafPlacement_count v depth bits₂ base ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ j
  let ll := Fin.cast hL.symm l
  let rr := Fin.cast hR.symm l
  change (L.wire ll row).val = (R.wire rr row).val
  have hFirst : L.first = R.first :=
    (preparationRevealCopyOffset_eq v depth bits₁ π₁ jobs tapes₁ hLen₁ j).trans
      (preparationRevealCopyOffset_eq v depth bits₂ π₂ jobs tapes₂ hLen₂ j).symm
  have hGeometry := (preparationRosterPlans_geometry v depth bits₁ π₁ jobs tapes₁ hLen₁).trans
    (preparationRosterPlans_geometry v depth bits₂ π₂ jobs tapes₂ hLen₂).symm
  have hLeaf : L.selected[ll] = R.selected[rr] := by
    have h : L.selected = R.selected := hSelected j
    have hw := congrArg (fun s : List ℕ => s.getD l.val 0) h
    have hll : l.val < L.selected.length := ll.isLt
    have hrr : l.val < R.selected.length := rr.isLt
    rw [List.getD_eq_getElem _ _ hll,List.getD_eq_getElem _ _ hrr] at hw
    exact hw
  rw [L.wire_publicValue,R.wire_publicValue,hFirst,hLeaf]
  unfold mbqcPlanVertices
  simp only [List.map_take,hGeometry]

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

/-- The same original job decomposition and disclosed selections give
one physical layout across all private CCZ keys and permutations. -/
theorem place_eq_of_publicSelection {v depth ambient : ℕ} {before after otherBefore otherAfter : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient otherBefore otherAfter)
    (hJobs : cczGlobalJobs depth before after = cczGlobalJobs depth otherBefore otherAfter)
    (hPosition : before.length = otherBefore.length) (hBase : P.base = Q.base)
    (hSelected : ∀ j : Fin (cczGlobalJobs depth before after).length,
      (P.reveals.getD j.val ([],[])).2 = (Q.reveals.getD j.val ([],[])).2) : P.place = Q.place := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJobs hPosition
  have hWire (B : ℕ) (hP : B = P.base) (hQ : B = Q.base) : P.place = Q.place := by
    unfold CCZGlobalPreparationLayout.place
    let J := cczGlobalJobs depth before after
    let first : CCZTreePacket depth × Fin (3*7^v) ↪ PreparedRosterAddress v depth J :=
      ⟨cczTreePreparedAddress v depth before after,cczTreePreparedAddress_injective v depth before after⟩
    have h := preparationRosterWirePlacement_eq_of_publicSelection v depth B ambient J
      P.bits P.sourceRounds Q.bits Q.sourceRounds P.π Q.π P.tapes P.keys Q.tapes Q.keys
      P.tapes_length Q.tapes_length (hP.symm ▸ P.dataFits) (hQ.symm ▸ Q.dataFits) P.keysFit Q.keysFit hSelected
    have hLeft : preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π J P.tapes P.keys
        P.tapes_length P.dataFits P.keysFit =
        preparationRosterWirePlacement v depth P.bits B ambient P.sourceRounds P.π J P.tapes P.keys
          P.tapes_length (hP.symm ▸ P.dataFits) P.keysFit := by cases hP; rfl
    have hRight : preparationRosterWirePlacement v depth Q.bits Q.base ambient Q.sourceRounds Q.π J Q.tapes Q.keys
        Q.tapes_length Q.dataFits Q.keysFit =
        preparationRosterWirePlacement v depth Q.bits B ambient Q.sourceRounds Q.π J Q.tapes Q.keys
          Q.tapes_length (hQ.symm ▸ Q.dataFits) Q.keysFit := by cases hQ; rfl
    exact congrArg first.trans (hLeft.trans (h.trans hRight.symm))
  exact hWire P.base rfl hBase

theorem roundEval_eq_of_publicSelection {v depth ambient : ℕ}
    {before after otherBefore otherAfter : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient otherBefore otherAfter)
    (hJobs : cczGlobalJobs depth before after = cczGlobalJobs depth otherBefore otherAfter)
    (hPosition : before.length = otherBefore.length) (hBase : P.base = Q.base)
    (hSelected : ∀ j : Fin (cczGlobalJobs depth before after).length,
      (P.reveals.getD j.val ([],[])).2 = (Q.reveals.getD j.val ([],[])).2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) :
    P.roundEval split tracks node member k = Q.roundEval split tracks node member k := by
  have hPlaces := P.place_eq_of_publicSelection Q hJobs hPosition hBase hSelected
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJobs hPosition
  exact P.roundEval_eq_of_place Q hPlaces split tracks node member k

end TriorthogonalCCZ.CCZGlobalPreparationLayout

/-- For any fixed decoded history of the original CCZ tree, replacing
its private pair orders with the physically selected members is a
coordinatewise permutation. The original order average can therefore
keep the selected physical commands fixed inside the decoded sum. -/
def cczOriginalControlOrdersEquiv {depth : ℕ}
    (decoded : CCZTreeNode depth → Fin 14 → UseDecodedRecord) :
    Equiv.Perm (CCZPublicMembers depth) where
  toFun o n i := orderedNativeUseMembers (useDecodedBit (decoded n i).2.2) (o n i)
  invFun o n i := orderedNativeUseMembers (useDecodedBit (decoded n i).2.2) (o n i)
  left_inv o := by
    funext n i g
    change xor (useDecodedBit (decoded n i).2.2 g)
      (xor (useDecodedBit (decoded n i).2.2 g) (o n i g)) = o n i g
    cases useDecodedBit (decoded n i).2.2 g <;> cases o n i g <;> rfl
  right_inv o := by
    funext n i g
    change xor (useDecodedBit (decoded n i).2.2 g)
      (xor (useDecodedBit (decoded n i).2.2 g) (o n i g)) = o n i g
    cases useDecodedBit (decoded n i).2.2 g <;> cases o n i g <;> rfl

theorem cczOriginalControlOrdersEquiv_selected {depth : ℕ}
    (decoded : CCZTreeNode depth → Fin 14 → UseDecodedRecord) (selected : CCZPublicMembers depth)
    (node : CCZTreeNode depth) (i : Fin 14) :
    orderedNativeUseMembers (useDecodedBit (decoded node i).2.2)
      ((cczOriginalControlOrdersEquiv decoded).symm selected node i) = selected node i :=
  congrFun (congrFun ((cczOriginalControlOrdersEquiv decoded).apply_symm_apply selected) node) i

namespace TriorthogonalCCZ.NativeCCZRun

/-- Across private CCZ preparations with the same disclosed placements
and the same arrived member choices, all five classes of original
encoder, use, syndrome and decoder instructions coincide exactly. -/
theorem command_eq_of_publicSelection {v depth ambient : ℕ} (R S : NativeCCZRun v depth ambient)
    (hJobs : R.jobs = S.jobs)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j gates reports : ℕ) (hR : j < R.horizon) (hS : j < S.horizon) (s t : NativeCCZKeyState v) :
    let a := cczDistillationRoundAddress depth j
    let A := R.rootAt ⟨a.1,(R.address_bounds j hR).1⟩
    let B := S.rootAt ⟨a.1,(S.address_bounds j hS).1⟩
    A.layout.base = B.layout.base →
    (∀ k : Fin R.jobs.length, (A.layout.reveals.getD k.val ([],[])).2 = (B.layout.reveals.getD k.val ([],[])).2) →
    cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) s.verifierState =
      cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState →
    R.command split tracks j gates reports hR s = S.command split tracks j gates reports hS t := by
  intro a A B hBase hSelected hMember
  have hLists := A.jobsEq.symm.trans (hJobs.trans B.jobsEq)
  have hAt : A.before.length = B.before.length := by
    rw [A.prefixLength,B.prefixLength]
    exact Option.some.inj ((List.getElem?_eq_getElem (R.address_bounds j hR).1).symm.trans
      ((congrArg (fun jobs => (cczRootJobIndices jobs)[a.1]?) hJobs).trans
        (List.getElem?_eq_getElem (S.address_bounds j hS).1)))
  have hNode : R.nodeAt j hR = S.nodeAt j hS := rfl
  have hLocal : R.localRound j hR = S.localRound j hS := rfl
  let member := cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) s.verifierState
  let E := A.layout.roundEval split tracks (R.nodeAt j hR) member (R.localRound j hR)
  let F := B.layout.roundEval split tracks (S.nodeAt j hS)
    (cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState) (S.localRound j hS)
  have hEF : E = F := by
    change A.layout.roundEval split tracks (R.nodeAt j hR) member (R.localRound j hR) =
      B.layout.roundEval split tracks (S.nodeAt j hS)
        (cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState) (S.localRound j hS)
    rw [← hNode,← hLocal,← hMember]
    exact A.layout.roundEval_eq_of_publicSelection B.layout hLists hAt hBase
      (fun k => hSelected (Fin.cast (congrArg List.length A.jobsEq).symm k)) split tracks _ _ _
  change NativeProgramEncoding.evalProgram ambient gates reports E _ =
    NativeProgramEncoding.evalProgram ambient gates reports F _
  have hEncode {U W : EvalCircuit} (he : U = W) (hU : U.N ≤ ambient) (hW : W.N ≤ ambient) :
      NativeProgramEncoding.evalProgram ambient gates reports U hU =
        NativeProgramEncoding.evalProgram ambient gates reports W hW := by
    subst W
    rfl
  exact hEncode hEF _ _

end TriorthogonalCCZ.NativeCCZRun

/-- On two admitted original CCZ prefixes, the actual clipped
announcement is identical once their disclosed geometry and arrived
member choices agree. The retained decoded key states may differ. -/
theorem protocolCCZLiteralNext_eq_of_publicSelection {v depth ambient : ℕ}
    (R S : NativeCCZRun v depth ambient) (hJobs : R.jobs = S.jobs)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x leftTape rightTape : Str) (left right : Transcript)
    (start j gates reports : ℕ) (hR : j < R.horizon) (hS : j < S.horizon)
    (s t : NativeCCZKeyState v) :
    let cap := V.msgBound x
    let a := cczDistillationRoundAddress depth j
    let A := R.rootAt ⟨a.1,(R.address_bounds j hR).1⟩
    let B := S.rootAt ⟨a.1,(S.address_bounds j hS).1⟩
    A.layout.base = B.layout.base →
    (∀ k : Fin R.jobs.length, (A.layout.reveals.getD k.val ([],[])).2 = (B.layout.reveals.getD k.val ([],[])).2) →
    cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) s.verifierState =
      cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState →
    left.length = start+j → right.length = start+j →
    R.stateAt split tracks start cap left = some s → S.stateAt split tracks start cap right = some t →
    (∀ h : left.length-start < R.horizon, V.next (V.view x leftTape left) =
      ((R.stateAt split tracks start cap left).map (R.command split tracks (left.length-start) gates reports h)).getD []) →
    (∀ h : right.length-start < S.horizon, V.next (V.view x rightTape right) =
      ((S.stateAt split tracks start cap right).map (S.command split tracks (right.length-start) gates reports h)).getD []) →
    (V.next (V.view x leftTape left)).take cap = (V.next (V.view x rightTape right)).take cap := by
  intro cap a A B hBase hSelect hMember hLeft hRight hStateR hStateS hRouteR hRouteS
  have eL : left.length-start = j := hLeft ▸ Nat.add_sub_cancel_left start j
  have eR : right.length-start = j := hRight ▸ Nat.add_sub_cancel_left start j
  have hSendR := hRouteR (eL.symm ▸ hR)
  have hSendS := hRouteS (eR.symm ▸ hS)
  rw [hStateR,Option.map_some,Option.getD_some] at hSendR
  rw [hStateS,Option.map_some,Option.getD_some] at hSendS
  have hAt (T : NativeCCZRun v depth ambient) (u : NativeCCZKeyState v) {i k : ℕ}
      (hi : i < T.horizon) (hk : k < T.horizon) (e : i = k) :
      T.command split tracks i gates reports hi u = T.command split tracks k gates reports hk u := by
    cases e
    rfl
  exact congrArg (List.take cap) (hSendR.trans ((hAt R s _ hR eL).trans
    ((R.command_eq_of_publicSelection S hJobs split tracks j gates reports hR hS s t hBase hSelect hMember).trans
      ((hAt S t _ hS eR).symm.trans hSendS.symm))))


end QSampVerif
