import Theorems.Lem_QSampVerif_ProtocolTargetCCZOperands
import Theorems.Lem_QSampVerif_ProtocolNativeRosterKeyLookup
import Theorems.Lem_QSampVerif_CCZNativeRosterLookup

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open Distillation TriorthogonalCCZ

/-- Fresh auxiliary packets used by one target CCZ invocation. The
magic triple is provided separately by the completed Section 10 tree. -/
inductive TargetCCZAuxPacket where
  | hadamard (call : Fin 4) (endpoint : Fin 2)
  | gadget (call : Fin 3) (endpoint : GadgetEndpoint 2)
  | lower (call : Fin 3) (port : Fin 2)

namespace TargetCCZAuxPacket

def kind : TargetCCZAuxPacket → PreparationTreeKind
  | .hadamard .. => .hadamard
  | .gadget .. => .cnotPair
  | .lower .. => .zero

def jobOffset : TargetCCZAuxPacket → ℕ
  | .hadamard g _ => 1+g.val
  | .gadget g _ => 5+g.val
  | .lower g port => 8+2*g.val+port.val

def row : (p : TargetCCZAuxPacket) → Fin p.kind.logicalWires
  | .hadamard _ e => e
  | .gadget _ e => PreparationTreeKind.cnotGadgetEndpoints e
  | .lower .. => ⟨0,by change 0 < 1; decide⟩

private theorem jobOffset_lt (p : TargetCCZAuxPacket) : p.jobOffset < cczEvaluationJobs.length := by
  have hLength : cczEvaluationJobs.length = 14 := rfl
  rw [hLength]
  cases p with
  | hadamard g e => have := g.isLt; simp only [jobOffset]; omega
  | gadget g e => have := g.isLt; simp only [jobOffset]; omega
  | lower g r => have := g.isLt; have := r.isLt; simp only [jobOffset]; omega

/-- The offsets in a target injection select the original fresh
Hadamard, decorated-pair, and zero preparation jobs. -/
theorem rosterKind (p : TargetCCZAuxPacket) : cczEvaluationJobs[p.jobOffset]? = some p.kind := by
  cases p with
  | hadamard g e => fin_cases g <;> rfl
  | gadget g e => fin_cases g <;> rfl
  | lower g r => fin_cases g <;> fin_cases r <;> rfl

end TargetCCZAuxPacket

/-- A target CCZ's auxiliaries lie in its own fixed evaluation prefix,
strictly before the auxiliary jobs of its Section 10 tree. -/
theorem targetCCZAuxRosterJob (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (a b c : Fin (ambientWidth C.n (targetTicketBits lam C))) (p : TargetCCZAuxPacket)
    (h : (compiledTargetWord lam C)[i] = .ccz a b c) :
    (protocolPreparationJobs lam C)[targetInstructionRosterBase lam C i.val+p.jobOffset]? = some p.kind := by
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let n := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let nodes := cczDistillationNodes depth
  let job : RealInstr n → List PreparationTreeKind := gatePreparationJobs nodes ∘ PhysicalEmitter.gateTag
  let before := List.replicate n PreparationTreeKind.zero ++ (word.take i.val).flatMap job
  let after := (word.drop (i.val+1)).flatMap job
  have hWord : word = word.take i.val ++ word[i] :: word.drop (i.val+1) := by
    calc
      word = word.take i.val ++ word.drop i.val := (List.take_append_drop i.val word).symm
      _ = _ := congrArg (fun tail => word.take i.val ++ tail)
        (List.drop_eq_getElem_cons (show i.val < word.length from i.isLt))
  have hGate : job word[i] = cczEvaluationJobs ++ (List.replicate nodes cczDistillationNodeJobs).flatten := by
    rw [h]
    rfl
  have hJobs : protocolPreparationJobs lam C = before ++
      (cczEvaluationJobs ++ ((List.replicate nodes cczDistillationNodeJobs).flatten ++ after)) := by
    calc
      protocolPreparationJobs lam C = List.replicate n .zero ++ word.flatMap job := by
        simp only [protocolPreparationJobs,preparationJobs,List.flatMap_map,Function.comp_def,n,word,job,nodes,μ,depth]
      _ = _ := by
        nth_rw 1 [hWord]
        rw [List.flatMap_append,List.flatMap_cons,hGate]
        simp only [before,after,List.append_assoc]
  have hBase : targetInstructionRosterBase lam C i.val = before.length := by
    simp only [targetInstructionRosterBase,before,List.length_append,List.length_replicate,n,job,nodes,depth,word,μ]
  rw [hJobs,hBase,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left p.jobOffset_lt,p.rosterKind]

private theorem constantPacketField_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Read one original auxiliary packet from the exact target CCZ roster.
Its key includes the terminal lower-track CNOTs for a gadget job. -/
theorem targetCCZAuxPreparedPacket_polytime (p : TargetCCZAuxPacket) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (roster wireWords rootDigits : List Str) (tail : List (Str × List Str)) (base height : ℕ)
        (hJob : base+p.jobOffset < roster.length),
        let bank := (tup wireWords,rootDigits) :: tail
        roster[base+p.jobOffset] = distillationKeyRecords bank →
        p.row.val*(3*7^v)+(3*7^v) ≤ wireWords.length →
        4^height ≤ bank.length →
        (∀ leaf ∈ bank, p.kind.resourceRows v ≤ leaf.2.length) →
        (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
        f (tup [unary (3*7^v),unary (4^height),unary base,tup roster]) =
          tup [tup ((wireWords.drop (p.row.val*(3*7^v))).take (3*7^v)),
            nativePacketKey (nativePreparedPacketKeys p.kind v bank 0 height p.row)] := by
  obtain ⟨address,hAddress,ha⟩ := cczRosterPacketLookup_polytime
  obtain ⟨key,hKey,hk⟩ := nativeRosterPacketKey_polytime
  obtain ⟨addBase,hAddBase,hb⟩ := add (argument (0 : Fin 1)) (constant p.jobOffset)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let offset := fun _ : Str => unary p.jobOffset
  let row := fun _ : Str => unary p.row.val
  let zero := fun _ : Str => unary 0
  let kind := fun _ : Str => p.kind.code
  let absJob := addBase ∘ selfDelim ∘ field 2
  have hJobWord : PolyTimeComputable absJob := hAddBase.comp (StringTransducers.selfDelim_polytime.comp (hField 2))
  let addressInput := [field 2,offset,row,field 0,field 3]
  let addresses (w : Str) := address (tup (addressInput.map fun fn => fn w))
  have hAddresses : PolyTimeComputable addresses := by
    apply hAddress.comp
    apply tuple_polytime addressInput
    intro f hf
    simp only [addressInput,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact constantPacketField_polytime _
  let keyInput := [field 0,zero,field 1,absJob,row,field 3]
  let keys (w : Str) := key (tup [kind w,tup (keyInput.map fun fn => fn w)])
  have hKeys : PolyTimeComputable keys := by
    apply hKey.comp
    apply (constantPacketField_polytime _).tup2
    apply tuple_polytime keyInput
    intro f hf
    simp only [keyInput,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hJobWord | exact constantPacketField_polytime _
  refine ⟨fun w => tup [addresses w,keys w],hAddresses.tup2 hKeys,?_⟩
  intro v roster wireWords digits tail base height hJob bank hRoster hWireFits hBank hWidth hDigits
  let n := 3*7^v
  let a : Fin 4 → Str := ![unary n,unary (4^height),unary base,tup roster]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hAddresses' : addresses w = tup ((wireWords.drop (p.row.val*n)).take n) := by
    change address (tup [field 2 w,unary p.jobOffset,unary p.row.val,field 0 w,field 3 w]) = _
    rw [hA,hA,hA]
    exact ha roster wireWords (tup digits) (tail.map fun leaf => tup [leaf.1,tup leaf.2])
      base p.jobOffset p.row.val n hJob (by simpa only [bank,distillationKeyRecords,List.map_cons] using hRoster) hWireFits
  have hAbsolute : absJob w = unary (base+p.jobOffset) := by
    change addBase (selfDelim (field 2 w)) = _
    rw [show field 2 w = unary base from hA 2]
    simpa only [UnaryTupleArithmetic.input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Matrix.cons_val_zero] using hb ![base]
  have hKeys' : keys w = nativePacketKey (nativePreparedPacketKeys p.kind v bank 0 height p.row) := by
    change key (tup [p.kind.code,tup [field 0 w,unary 0,field 1 w,absJob w,unary p.row.val,field 3 w]]) = _
    rw [hA,hA,hAbsolute,hA]
    exact hk p.kind v roster bank 0 height ⟨base+p.jobOffset,hJob⟩ p.row hRoster
      (by simpa only [Nat.zero_add] using hBank) hWidth hDigits
  change tup [addresses w,keys w] = _
  rw [hAddresses',hKeys']

end QSampVerif
