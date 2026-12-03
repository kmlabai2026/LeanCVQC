import Theorems.Lem_QSampVerif_ProtocolFourOriginalContext

set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 2700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer NativeProgramEncoding
open Distillation TrapCode NativeFixedTranscript
open scoped Classical

/-- The original preparation roster has one physical ledger for all of
its four-ary jobs. Different jobs have their original native widths. -/
structure FourRosterReplay (v depth bits base ambient sourceRounds gates reports : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes keys : List Str) where
  rows : jobs.length = tapes.length
  fits : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient
  keyCount : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
    MBQCVerifierCopy.terminalRounds).sum ≤ keys.length
  keyWidth : ∀ w ∈ keys, w.length ≤ 2
  slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports

namespace FourRosterReplay

private abbrev Reports (n : ℕ) := Fin 3 → Fin n → ZMod 2
private abbrev Key (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}

def rounds (jobs : List PreparationTreeKind) (depth : ℕ) : ℕ :=
  (fourPreparationJobIndices jobs).length*distillationRounds depth

def job (r : Fin (rounds jobs depth)) : Fin jobs.length :=
  ⟨(fourDistillationRoundAddress jobs depth r).1,(fourDistillationRoundAddress_valid jobs depth r r.isLt).1⟩

def nodeIndex (r : Fin (rounds jobs depth)) : Fin (fourTreeNodeOrder depth).length :=
  ⟨(fourDistillationRoundAddress jobs depth r).2,(fourDistillationRoundAddress_valid jobs depth r r.isLt).2.2⟩

theorem address (r : Fin (rounds jobs depth)) :
    fourDistillationRoundAddress jobs depth r = ((job r).val,(nodeIndex r).val) := (Prod.eta _).symm

def node (r : Fin (rounds jobs depth)) : FourTreeNode depth := (fourTreeNodeOrder depth)[nodeIndex r]

theorem kind_four (r : Fin (rounds jobs depth)) : jobs[job r] ≠ .ccz := by
  have hr := (fourDistillationRoundAddress_valid jobs depth r r.isLt).2.1
  rw [address r,List.getD_eq_getElem _ _ (job r).isLt] at hr
  exact hr

variable (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

noncomputable def leaves (r : Fin (rounds jobs depth)) :
    PreparationLeafPlacement jobs[job r] v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes) :=
  preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount (job r)

theorem leaves_length (r : Fin (rounds jobs depth)) : (R.leaves r).selected.length = 4^depth :=
  (preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount
    (job r)).trans (jobs[job r].realCopies_of_four depth (kind_four r))

def secrets (tapes : List Str) : List Bool := tapes.map fun w => w.getD 0 false

def secret (h : jobs.length = tapes.length) (r : Fin (rounds jobs depth)) : Bool :=
  (secrets tapes)[(job r).val]'(by rw [secrets,List.length_map,← h]; exact (job r).isLt)

noncomputable def roster (v depth bits base sourceRounds : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes keys : List Str) : List Str :=
  preparationSelectedRosterBank v base jobs (preparationRosterRevealRows v depth bits π jobs tapes)
    (mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)) keys

noncomputable def contextWord (v depth bits base sourceRounds : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes keys : List Str) : Str :=
  tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup (roster v depth bits base sourceRounds π jobs tapes keys),
    wireList (List.ofFn π),tup ((secrets tapes).map fun bit => [bit])]

noncomputable def eval (r : Fin (rounds jobs depth)) : EvalCircuit :=
  (node r).evalCircuit (jobs[job r].distillationOrientation v) ((R.leaves r).fourPlacement (R.leaves_length r))

noncomputable def replayKeys (r : Fin (rounds jobs depth)) : Fin 4 → Key (jobs[job r].resourceRows v) :=
  (node r).replayedKeys (jobs[job r].distillationOrientation v)
    (terminalDistillationLeaves ((R.leaves r).distillationBank keys))

def decodedCheck (_R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)
    (r : Fin (rounds jobs depth)) (decoded : Reports (jobs[job r].resourceRows v)) : Prop :=
  preparationDistillationDecodedChecks jobs[job r] (secret _R.rows r) (PreparationTreeKind.reportPerm v π) decoded

noncomputable def ValidReport (r : Fin (rounds jobs depth)) (raw : Reports (jobs[job r].resourceRows v)) : Prop :=
  R.decodedCheck r (decodeGadgetReport (distillationMixedKeySplit (jobs[job r].distillationOrientation v) (R.replayKeys r)).2 raw)

noncomputable def physical (r : Fin (rounds jobs depth)) (raw : Reports (jobs[job r].resourceRows v))
    (h : R.ValidReport r raw) : FourPhysicalRecord ambient gates reports where
  n := jobs[job r].resourceRows v
  pattern := jobs[job r].distillationOrientation v
  place := (node r).placement ((R.leaves r).fourPlacement (R.leaves_length r))
  gatesFit := (R.slots jobs[job r]).1
  reportFit := (R.slots jobs[job r]).2
  check := R.decodedCheck r
  keys := R.replayKeys r
  raw := raw
  message := []
  accepted := h

/-- The uniform public message for the original roster clock has exactly
the original selected job's physical circuit. -/
theorem send_eq {front V : ClassicalVerifier} {context bounds fourSend fourCheck : Str → Str}
    (hCallbacks : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (x tape : Str) (tr : Transcript) (r : Fin (rounds jobs depth))
    (hContext : context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys)
    (hBounds : bounds x = tup [unary ambient,unary gates,unary reports]) :
    fourSend (tup [V.view x tape tr,unary r.val]) = evalProgram ambient gates reports (R.eval r) le_rfl := by
  exact hCallbacks.send_native V x tape tr v depth bits base ambient sourceRounds gates reports r.val π jobs tapes keys
    R.rows R.fits R.keyCount (job r) (nodeIndex r) r.isLt (address r) (R.slots _).1 (R.slots _).2
    (tup ((secrets tapes).map fun bit => [bit])) (R.leaves_length r) hContext hBounds

/-- The uniform reply callback tests the actual clipped report at the
original roster clock against the same earlier physical pad replay. -/
theorem check_iff {front V : ClassicalVerifier} {context bounds fourSend fourCheck : Str → Str}
    (hCallbacks : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (x tape : Str) (tr : Transcript) (r : Fin (rounds jobs depth))
    (raw : Reports (jobs[job r].resourceRows v)) (hCap : reports ≤ V.msgBound x)
    (hAt : front.rounds x+1+r.val < tr.length)
    (hRaw : (tr[front.rounds x+1+r.val]'hAt).2 = List.ofFn (fourSharedReport (R.slots _).2 raw))
    (hContext : context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys) :
    fourCheck (tup [V.view x tape tr,unary r.val]) = [true] ↔ R.ValidReport r raw := by
  have hRoster : (roster v depth bits base sourceRounds π jobs tapes keys).length = jobs.length := by
    simp only [roster,preparationSelectedRosterBank,List.length_map,List.length_range]
  have hs : (secrets tapes)[(job r).val]? = some (secret R.rows r) := List.getElem?_eq_getElem _
  have hCtx : context (V.view x tape tr) =
      tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup (roster v depth bits base sourceRounds π jobs tapes keys),
        wireList (List.ofFn (flatTrapPermutation (PreparationTreeKind.reportPerm v π))),
        tup ((secrets tapes).map fun bit => [bit])] := by
    rw [flatTrapPermutation_reportPerm]
    exact hContext
  exact hCallbacks.check_native V x tape tr jobs (roster v depth bits base sourceRounds π jobs tapes keys) (secrets tapes)
    depth v base ambient sourceRounds r.val reports _ keys (job r) (R.leaves r) (nodeIndex r) (R.leaves_length r)
    (PreparationTreeKind.reportPerm v π) (secret R.rows r) raw r.isLt (address r) hRoster
    (preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount (job r))
    hs (preparationRosterLeafPlacement_keyWidth v depth bits base ambient sourceRounds π jobs tapes keys
      R.rows R.fits R.keyCount (job r)) R.keyWidth (R.slots _).2 ((R.slots _).2.trans hCap) hAt hRaw hCtx

end FourRosterReplay

end QSampVerif.HNTest.NativeMeasurement
