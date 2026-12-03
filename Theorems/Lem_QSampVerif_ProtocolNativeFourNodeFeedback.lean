import Theorems.Lem_QSampVerif_ProtocolDistillationFeedback
import Theorems.Lem_QSampVerif_ProtocolDistillationKeyBank

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode HonestSourceEval UnaryTupleArithmetic

/-- The verifier runs this callback on a recorded physical reply. The
gate address row and private terminal records refer to the same selected
leaves that fed the native distillation circuit. -/
def distillationNodeFeedbackInput {k : PreparationTreeKind} {depth v : ℕ} (node : FourTreeNode depth)
    (secret : Bool) (π : Equiv.Perm (Positions v))
    (raw : Qubits (3*(k.resourceRows v))) (bank : List (Str × List Str)) : Str :=
  tup [k.code ++ [secret],tup [unary (7^v),unary k.logicalWires,wireList (List.ofFn (flatTrapPermutation π)),List.ofFn raw],
    tup [unary (k.resourceRows v),tup (List.ofFn fun i => [k.distillationOrientation v i]),
      input (fun j : Fin 4 => (node.childLeaf j).val),distillationKeyRecords bank]]

/-- A genuine native node's verdict in polynomial time. Replay the
original child pads, update them through the real CNOT bank, and apply
the strict authenticated tests to the physical reply. -/
theorem nativeDistillationNodeFeedback_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) {depth v : ℕ} (node : FourTreeNode depth)
      (secret : Bool) (π : Equiv.Perm (Positions v))
      (raw : Qubits (3*(k.resourceRows v))) (bank : List (Str × List Str)),
      4^depth ≤ bank.length →
      (∀ leaf ∈ bank, k.resourceRows v ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      let key := node.replayedKeys (k.distillationOrientation v) (terminalDistillationLeaves bank)
      let updated := mixedDistillationPadUpdate (k.distillationOrientation v)
        ((fun j => (key j).1),(fun j => (key j).2))
      f (distillationNodeFeedbackInput node secret π raw bank) =
        [((k.distillationChecks secret).map (distillationCheckAccept π k.distillationBlockOrientation raw
          updated.1 updated.2)).all id] := by
  obtain ⟨getPads,hGetPads,hg⟩ := nativeDistillationNodePads_polytime
  obtain ⟨update,hUpdate,hu⟩ := distillationPadBankUpdate_polytime
  obtain ⟨check,hCheck,hs⟩ := nativeBundleDistillationFeedback_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let headers (w : Str) := field 1 w ++ selfDelim (update (getPads (field 2 w)))
  have hHeaders : PolyTimeComputable headers := (hField 1).append
    (StringTransducers.selfDelim_polytime.comp (hUpdate.comp (hGetPads.comp (hField 2))))
  refine ⟨fun w => check (tup [field 0 w,headers w]),hCheck.comp ((hField 0).tup2 hHeaders),?_⟩
  intro k depth v node secret π raw bank hFit hRows hSmall key updated
  let token := k.code ++ [secret]
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let hdr := tup [unary (7^v),unary k.logicalWires,perm,List.ofFn raw]
  let pattern := k.distillationOrientation v
  let padInput := tup [unary (k.resourceRows v),tup (List.ofFn fun i => [pattern i]),
    input (fun j : Fin 4 => (node.childLeaf j).val),distillationKeyRecords bank]
  let w := tup [token,hdr,padInput]
  have h0 : field 0 w = token := hF 0 ![token,hdr,padInput]
  have h1 : field 1 w = hdr := hF 1 ![token,hdr,padInput]
  have h2 : field 2 w = padInput := hF 2 ![token,hdr,padInput]
  have hKey : getPads padInput = distillationPadColumnBank pattern (fun j => (key j).1) (fun j => (key j).2) :=
    hg node pattern bank hFit hRows hSmall
  have hUpd : update (getPads padInput) = tup (distillationUpdatedColumns updated.1 updated.2) := by
    rw [hKey,hu]
    rfl
  have hHdr : headers w = distillationPhysicalReportHeader π raw updated.1 updated.2 := by
    change field 1 w ++ selfDelim (update (getPads (field 2 w))) = _
    rw [h1,h2,hUpd]
    simp [hdr,perm,distillationPhysicalReportHeader,tup,List.append_assoc]
    rfl
  change check (tup [field 0 w,headers w]) = _
  rw [h0,hHdr]
  exact hs k secret π raw updated.1 updated.2

end QSampVerif.PreparationTreeKind
