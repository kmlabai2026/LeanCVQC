import Theorems.Lem_QSampVerif_ProtocolTargetInitialGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetFrontContext
import Theorems.Lem_QSampVerif_ProtocolDistillationKeyBank

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation

/-- The exact initialized live state on a literal accepted roster. Each
address and mask comes from the original selected zero packet, even for
a target word containing no CCZ instruction. -/
theorem targetSeedFromAcceptedRoster_forTapes {context seed : Str → Str} (hSeed : TargetInitialFromViewSpec context seed)
    (v depth bits base ambient sourceRounds lam : ℕ) (C : TargetCircuit)
    (V : ClassicalVerifier) (start : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tapes keys : List Str)
    (hLen : (protocolPreparationJobs lam C).length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (hDigits : ∀ d ∈ keys,d.length ≤ 2) :
    let jobs := protocolPreparationJobs lam C
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    let roster := preparationSelectedRosterBank v base jobs reveals copies keys
    let global := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
    ∃ pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v),
      (∀ (tape : Str) (tr : List (Str × Str)),
        let view := V.view (commonInput lam C) tape tr
        context view = tup [view,unary (7^v),unary (3*7^v),unary (4^depth),wireList (List.ofFn π),tup roster,unary start] →
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows global pads)) ∧
      ∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ (L : PreparationLeafPlacement .zero v base ambient sourceRounds plans) (hLeaf : 0 < L.selected.length),
          roster[q.val]? = some (distillationKeyRecords (L.distillationBank keys)) ∧
          (∀ j, global ((targetInitialLiveGeometry v depth lam C).place (q,j)) =
            preparationLeafPacket L ⟨0,hLeaf⟩ ⟨0,by decide⟩ j) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank keys) 0 depth ⟨0,by decide⟩ := by
  intro jobs plans copies reveals roster global
  let logical := ambientWidth C.n (targetTicketBits lam C)
  let addr (q : Fin logical) := targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩
  let index (q : Fin logical) := (addr q).1
  let source (q : Fin logical) := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys
    hLen hData hKeys (index q)
  have hk (q : Fin logical) : jobs[index q] = .zero :=
    (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
  let L (q : Fin logical) : PreparationLeafPlacement .zero v base ambient sourceRounds plans := hk q ▸ source q
  have hRaw (k : PreparationTreeKind) (h : k = .zero)
      (A : PreparationLeafPlacement k v base ambient sourceRounds plans) :
      let Z : PreparationLeafPlacement .zero v base ambient sourceRounds plans := h ▸ A
      Z.selected.length = A.selected.length ∧
      (∀ j : Fin A.selected.length,
        mbqcTerminalKeyIndex copies (A.copyIndex j).val 0+k.resourceRows v ≤ keys.length) →
      ∀ j : Fin Z.selected.length,
        mbqcTerminalKeyIndex copies (Z.copyIndex j).val 0+PreparationTreeKind.zero.resourceRows v ≤ keys.length := by
    cases h
    intro Z hw
    exact hw.2
  have hSel (k : PreparationTreeKind) (h : k = .zero)
      (A : PreparationLeafPlacement k v base ambient sourceRounds plans) :
      (h ▸ A : PreparationLeafPlacement .zero v base ambient sourceRounds plans).selected.length = A.selected.length := by
    cases h
    rfl
  have hFit (q : Fin logical) : 4^depth ≤ (L q).selected.length := by
    rw [show (L q).selected.length = (source q).selected.length from hSel _ (hk q) _,
      show (source q).selected.length = jobs[index q].realCopies depth from
        preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys (index q),
      hk,PreparationTreeKind.realCopies_of_four _ _ (by decide)]
  have hLeaf (q : Fin logical) : 0 < (L q).selected.length := (by positivity : 0 < 4^depth).trans_le (hFit q)
  have hRows (q : Fin logical) (j : Fin (L q).selected.length) :
      mbqcTerminalKeyIndex copies ((L q).copyIndex j).val 0+PreparationTreeKind.zero.resourceRows v ≤ keys.length :=
    hRaw _ (hk q) (source q) ⟨hSel _ (hk q) _,preparationRosterLeafPlacement_keyWidth
      v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys (index q)⟩ j
  have hRecord (k : PreparationTreeKind) (h : k = .zero) (A : PreparationLeafPlacement k v base ambient sourceRounds plans) :
      let Z : PreparationLeafPlacement .zero v base ambient sourceRounds plans := h ▸ A
      tup (preparationSelectedRunBank k v base A.first copies keys A.selected) =
        distillationKeyRecords (Z.distillationBank keys) := by
    cases h
    intro Z
    exact (Z.distillationBank_encode keys).symm
  have hRoster (q : Fin logical) : roster[q.val]? = some (distillationKeyRecords ((L q).distillationBank keys)) :=
    (preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys (index q)).trans
      (congrArg some (hRecord _ (hk q) (source q)))
  let pads (q : Fin logical) := distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
    ((L q).distillationBank keys) 0 depth ⟨0,by decide⟩
  refine ⟨pads,?_,?_⟩
  swap
  · intro q
    refine ⟨L q,hLeaf q,hRoster q,?_,rfl⟩
    intro j
    exact targetInitialPreparedAddress_wire v depth bits base ambient sourceRounds lam C π tapes keys hLen hData hKeys q j (hLeaf q)
  intro tape tr view hContext
  have hInit := hSeed V lam C tape tr (7^v) depth (3*7^v) start (wireList (List.ofFn π)) roster hContext
    L keys hLeaf rfl hFit hRows hDigits hRoster
  apply hInit.trans
  apply congrArg tup
  apply congrArg List.ofFn
  funext q
  change targetPreparedPacketRecord (L q) keys depth (hLeaf q) ⟨0,by decide⟩ =
    targetLivePacket (fun j => global ((targetInitialLiveGeometry v depth lam C).place (q,j))) (pads q)
  have hWire (j : Fin (3*7^v)) : global ((targetInitialLiveGeometry v depth lam C).place (q,j)) =
      preparationLeafPacket (L q) ⟨0,hLeaf q⟩ ⟨0,by decide⟩ j :=
    targetInitialPreparedAddress_wire v depth bits base ambient sourceRounds lam C π tapes keys hLen hData hKeys q j (hLeaf q)
  unfold targetPreparedPacketRecord targetLivePacket
  simp only [hWire,pads]

/-- The same initialized live chart on every prefix of one tape. -/
theorem targetSeedFromAcceptedRoster_stable {context seed : Str → Str} (hSeed : TargetInitialFromViewSpec context seed)
    (v depth bits base ambient sourceRounds lam : ℕ) (C : TargetCircuit)
    (V : ClassicalVerifier) (tape : Str) (start : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tapes keys : List Str)
    (hLen : (protocolPreparationJobs lam C).length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (hDigits : ∀ d ∈ keys,d.length ≤ 2) :
    let jobs := protocolPreparationJobs lam C
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    let roster := preparationSelectedRosterBank v base jobs reveals copies keys
    let global := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
    ∃ pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v),
      ∀ tr : List (Str × Str),
        let view := V.view (commonInput lam C) tape tr
        context view = tup [view,unary (7^v),unary (3*7^v),unary (4^depth),wireList (List.ofFn π),tup roster,unary start] →
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows global pads) := by
  intro jobs plans copies reveals roster global
  obtain ⟨pads,hAt,_⟩ := targetSeedFromAcceptedRoster_forTapes hSeed v depth bits base ambient sourceRounds lam C V start
    π tapes keys hLen hData hKeys hDigits
  exact ⟨pads,hAt tape⟩

/-- On one view of the accepted preparation roster, initialization
produces the selected packet addresses with their replayed private masks. -/
theorem targetSeedFromAcceptedRoster {context seed : Str → Str} (hSeed : TargetInitialFromViewSpec context seed)
    (v depth bits base ambient sourceRounds lam : ℕ) (C : TargetCircuit)
    (V : ClassicalVerifier) (tape : Str) (tr : List (Str × Str)) (start : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tapes keys : List Str)
    (hLen : (protocolPreparationJobs lam C).length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (hDigits : ∀ d ∈ keys,d.length ≤ 2) :
    let jobs := protocolPreparationJobs lam C
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    let roster := preparationSelectedRosterBank v base jobs reveals copies keys
    let view := V.view (commonInput lam C) tape tr
    context view = tup [view,unary (7^v),unary (3*7^v),unary (4^depth),wireList (List.ofFn π),tup roster,unary start] →
    let global := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
    ∃ pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v),
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows global pads) := by
  intro jobs plans copies reveals roster view hContext global
  obtain ⟨pads,hAt⟩ := targetSeedFromAcceptedRoster_stable hSeed v depth bits base ambient sourceRounds lam C V tape start
    π tapes keys hLen hData hKeys hDigits
  exact ⟨pads,hAt tr hContext⟩

end QSampVerif
