import Theorems.Lem_QSampVerif_CCZNativeRosterRows
import Theorems.Lem_QSampVerif_ProtocolSelectedLeafPlacement

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity

private theorem wireList_ofFn_cast {m n ambient : ℕ} (h : m = n) (f : Fin n → Fin ambient) :
    wireList (List.ofFn (f ∘ Fin.cast h)) = wireList (List.ofFn f) := by
  cases h
  rfl

private theorem list_head_cons_tail {A : Type*} (u : List A) (h : 0 < u.length) : u = u[0] :: u.tail := by
  cases u with
  | nil => simp at h
  | cons a as => rfl

/-- Bind the packet-row compiler's root records to the exact original
accepted source-preparation handoff. Four-ary retention leaves the
first selected record at the same physical addresses. -/
noncomputable def cczAcceptedNodeRoster_fromPreparation
    (v depth bits base ambient sourceRounds first : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (hJobs : ∀ s : CCZPreparedAuxPacket, ∃ h : first+s.job.val < jobs.length, jobs[first+s.job.val] = s.kind) :
    let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    CCZAcceptedNodeRoster (3*7^v) ambient (preparationSelectedRosterBank v base jobs reveals copies keys) first := by
  dsimp only
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let reveals := preparationRosterRevealRows v depth bits π jobs tapes
  let J (s : CCZPreparedAuxPacket) : Fin jobs.length := ⟨first+s.job.val,(hJobs s).choose⟩
  let L (s : CCZPreparedAuxPacket) :=
    preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys (J s)
  have hCount (s : CCZPreparedAuxPacket) : 0 < (L s).selected.length := by
    rw [show (L s).selected.length = jobs[J s].realCopies depth from
      preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys (J s)]
    cases jobs[J s] <;> exact Nat.pow_pos (by decide)
  let rootAt (s : CCZPreparedAuxPacket) : Fin (L s).selected.length := ⟨0,hCount s⟩
  have hRow (s : CCZPreparedAuxPacket) : s.kind.logicalWires*(3*7^v) = jobs[J s].resourceRows v := by
    have h : jobs[J s] = s.kind := (hJobs s).choose_spec
    rw [h]
    rfl
  let f (s : CCZPreparedAuxPacket) : Fin (s.kind.logicalWires*(3*7^v)) ↪ Fin ambient :=
    (finCongr (hRow s)).toEmbedding.trans ((L s).wire (rootAt s))
  refine ⟨f,?_⟩
  intro s
  let bank := preparationSelectedRunBank jobs[J s] v base (L s).first copies keys (L s).selected
  let k := tup ((keys.drop (mbqcTerminalKeyIndex copies ((L s).copyIndex (rootAt s)).val 0)).take
    (jobs[J s].resourceRows v))
  have hBankLen : 0 < bank.length := by simpa only [bank,preparationSelectedRunBank,List.length_map] using hCount s
  have hBankHead : bank[0] = tup [wireList (List.ofFn ((L s).wire (rootAt s))),k] :=
    (L s).record_eq keys (rootAt s)
  have hWire : wireList (List.ofFn (f s)) = wireList (List.ofFn ((L s).wire (rootAt s))) :=
    wireList_ofFn_cast (hRow s) ((L s).wire (rootAt s))
  have hIndex : first+s.job.val < (preparationSelectedRosterBank v base jobs reveals copies keys).length := by
    simpa only [preparationSelectedRosterBank,List.length_map,List.length_range] using (J s).isLt
  refine ⟨hIndex,k,bank.tail,?_⟩
  simp only [preparationSelectedRosterBank,List.getElem_map,List.getElem_range]
  rw [List.getD_eq_getElem _ _ (J s).isLt]
  change tup bank = _
  rw [list_head_cons_tail bank hBankLen,hBankHead,hWire]
  rfl

end QSampVerif.TriorthogonalCCZ
