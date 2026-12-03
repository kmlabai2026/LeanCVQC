import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalPair
import Theorems.Lem_QSampVerif_NativeDistillationDecodedReport
import Theorems.Lem_QSampVerif_NativeFourEvalCore
import Theorems.Lem_QSampVerif_ProtocolPreparationTrapEncoding

set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 2350000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeProgramEncoding NativeEvalProgram
open Distillation TrapCode NativeFixedTranscript
open scoped Classical

theorem flatTrapPermutation_reportPerm (v : ℕ) (π : Equiv.Perm (Fin (3*7^v))) :
    flatTrapPermutation (PreparationTreeKind.reportPerm v π) = π := by
  ext j
  simp only [flatTrapPermutation,PreparationTreeKind.reportPerm,Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.symm_apply_apply]

/-- The actual controller's public Four message is the exact canonical
native Eval command on the original selected leaf table. -/
theorem ProtocolFourTypedCallbacks.send_native {front : ClassicalVerifier} {context bounds fourSend fourCheck : Str → Str}
    (hc : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (V : ClassicalVerifier) (x tape : Str) (tr : Transcript)
    (v depth bits base ambient sourceRounds gates reports round : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (j : Fin jobs.length) (i : Fin (fourTreeNodeOrder depth).length)
    (hRange : round < (fourPreparationJobIndices jobs).length*distillationRounds depth)
    (hAddr : fourDistillationRoundAddress jobs depth round = (j.val,i.val))
    (hg : 6*jobs[j].resourceRows v ≤ gates) (hr : 3*jobs[j].resourceRows v ≤ reports)
    (secretOrder : Str) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    let roster := preparationSelectedRosterBank v base jobs reveals copies keys
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
    ∀ (hLeaves : L.selected.length = 4^depth),
    context (V.view x tape tr) = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,
      wireList (List.ofFn π),secretOrder] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    fourSend (tup [V.view x tape tr,unary round]) =
      (fourTreeNodeOrder depth)[i].program (jobs[j].distillationOrientation v) (L.fourPlacement hLeaves) gates reports := by
  intro plans copies reveals roster L hLeaves hContext hBounds
  obtain ⟨command,reply,verdict,hCommand,_,_,hSend,_⟩ := hc
  exact (hSend V x tape tr round depth v ambient gates reports jobs roster _ secretOrder hContext hBounds).trans
    (hCommand v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys j i hRange hAddr hg hr)

/-- At the actual post-disclosure clock, the authentic verdict uses the
same original terminal pad replay and the same consumed report as the
checked physical four-to-one node. -/
theorem ProtocolFourTypedCallbacks.check_native {front : ClassicalVerifier} {context bounds fourSend fourCheck : Str → Str}
    (hc : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (V : ClassicalVerifier) (x tape : Str) (tr : Transcript)
    (jobs : List PreparationTreeKind) (roster : List Str) (secrets : List Bool)
    (depth v base ambient sourceRounds round reports : ℕ) (plans : List MBQCCopyPlan) (keys : List Str)
    (j : Fin jobs.length) (L : PreparationLeafPlacement jobs[j] v base ambient sourceRounds plans)
    (i : Fin (fourTreeNodeOrder depth).length) (hLeaves : L.selected.length = 4^depth)
    (π : Equiv.Perm (Positions v)) (secret : Bool)
    (raw : Fin 3 → Fin (jobs[j].resourceRows v) → ZMod 2)
    (hRange : round < (fourPreparationJobIndices jobs).length*distillationRounds depth)
    (hAddr : fourDistillationRoundAddress jobs depth round = (j.val,i.val))
    (hRoster : roster.length = jobs.length)
    (hRecord : roster[j.val]? = some (tup (preparationSelectedRunBank jobs[j] v base L.first
      (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected)))
    (hSecret : secrets[j.val]? = some secret)
    (hKeys : ∀ p : Fin L.selected.length,
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex p).val 0+
        jobs[j].resourceRows v ≤ keys.length)
    (hDigits : ∀ w ∈ keys, w.length ≤ 2)
    (hr : 3*jobs[j].resourceRows v ≤ reports) (hClip : 3*jobs[j].resourceRows v ≤ V.msgBound x)
    (hIndex : front.rounds x+1+round < tr.length)
    (hRaw : (tr[front.rounds x+1+round]'hIndex).2 = List.ofFn (fourSharedReport hr raw))
    (hContext : context (V.view x tape tr) = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,
      wireList (List.ofFn (flatTrapPermutation π)),tup (secrets.map fun b => [b])]) :
    let p := jobs[j].distillationOrientation v
    let node := (fourTreeNodeOrder depth)[i]
    let replayed := node.replayedKeys p (terminalDistillationLeaves (L.distillationBank keys))
    fourCheck (tup [V.view x tape tr,unary round]) = [true] ↔
      preparationDistillationDecodedChecks jobs[j] secret π (decodeGadgetReport (distillationMixedKeySplit p replayed).2 raw) := by
  intro p node replayed
  obtain ⟨command,reply,verdict,_,hVerdict,hReply,_,hCheck⟩ := hc
  rw [hCheck V x tape tr round hIndex,hContext]
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let words := List.ofFn (fourSharedReport hr raw)
  let width := 3*jobs[j].resourceRows v
  have hEnough : width ≤ (words.take (V.msgBound x)).length := by
    simp only [words,List.length_take,List.length_ofFn,le_min_iff]
    exact ⟨hClip,hr⟩
  have hTake : (words.take (V.msgBound x)).take width = distillationRawReport raw := by
    rw [List.take_take,Nat.min_eq_left hClip]
    exact fourSharedReport_take hr raw
  rw [hRaw,hReply jobs depth v round roster perm secrets (words.take (V.msgBound x)) j hRange (congrArg Prod.fst hAddr)]
  rw [if_pos hEnough,hTake]
  have h := hVerdict jobs roster secrets depth v base ambient sourceRounds round plans keys j L i hLeaves π
    (distillationRawBits raw) secret hRange hAddr hRoster hRecord hSecret hKeys hDigits
  rw [show distillationRawReport raw = List.ofFn (distillationRawBits raw) from rfl,h]
  simp only [List.cons.injEq,and_true]
  exact preparationDistillationVerdict_decode jobs[j] secret π replayed raw

end QSampVerif.HNTest.NativeMeasurement
