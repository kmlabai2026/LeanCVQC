import Theorems.Lem_QSampVerif_TriorthogonalSyndromeWord
import Theorems.Lem_QSampVerif_TriorthogonalHonestNetwork
import Theorems.Lem_QSampVerif_NativeProgramEncoding
import Theorems.Lem_QSampVerif_NativeRoundSerializer
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer CCZInjection HonestSourceEval UnaryTupleArithmetic

/-- A fixed operation on one coordinate of the placed ciphertext packets. -/
structure PacketGate (roles : ℕ) where
  width : ℕ
  operands : Fin width ↪ Fin roles
  instruction : Instr width

def PacketGate.cnot {roles : ℕ} (operands : Fin 2 ↪ Fin roles) : PacketGate roles :=
  ⟨2, operands, .cnot 0 1 (by decide)⟩

def PacketGate.hadamard {roles : ℕ} (wire : Fin roles) : PacketGate roles :=
  ⟨1, ⟨fun _ => wire, fun a b _ => Subsingleton.elim a b⟩, .h 0⟩

def placedPacketColumn {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) (i : Fin n) :
    Fin roles ↪ Fin ambient :=
  ⟨fun r => place (r,i), fun _ _ h => congrArg Prod.fst (place.injective h)⟩

def PacketGate.job {roles n ambient : ℕ} (op : PacketGate roles)
    (place : Fin roles × Fin n ↪ Fin ambient) (i : Fin n) : CircuitTemplate ambient :=
  ⟨op.width, op.operands.trans (placedPacketColumn place i), [[op.instruction]]⟩

/-- The columns hold the actual original physical addresses. The same table
drives every gate operand and every measured coordinate. -/
def packetColumns {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) : Str :=
  tup (List.ofFn fun i : Fin n => wireList (List.ofFn (placedPacketColumn place i)))

private theorem packetGateRows_polytime {roles : ℕ} (op : PacketGate roles) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (packetColumns place) = tup (List.ofFn fun i => (op.job place i).input) := by
  choose field hField hF using (fun r : Fin roles => tupField_polytime r)
  let operands (w : Str) := tup (List.ofFn fun j => field (op.operands j) w)
  have hOperands : PolyTimeComputable operands := by
    have h := tuple_polytime (List.ofFn (field ∘ op.operands)) (fun f hf => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact hField (op.operands j))
    simpa only [operands, List.map_ofFn, Function.comp_def] using h
  let code := encCirc [[op.instruction]]
  let frame (w : Str) := w ++ selfDelim code
  let row (w : Str) := selfDelim (frame (selfDelim (operands w)))
  have hFrame : PolyTimeComputable frame := by
    have h : StringTransducers.rewriteBits [] (selfDelim code) (fun b => [b]) = frame := by
      funext w
      simp [StringTransducers.rewriteBits,frame]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hFrame.comp (StringTransducers.selfDelim_polytime.comp hOperands))
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨f,hf,?_⟩
  intro n ambient place
  have hAt (i : Fin n) : row (wireList (List.ofFn (placedPacketColumn place i))) = selfDelim (op.job place i).input := by
    let a (r : Fin roles) := unary (placedPacketColumn place i r).val
    have hW : wireList (List.ofFn (placedPacketColumn place i)) = tup (List.ofFn a) := by
      simp only [wireList,List.map_ofFn,Function.comp_def,a]
    have hO : operands (tup (List.ofFn a)) = wireList (List.ofFn (op.job place i).wires) := by
      simp only [operands, hF, wireList, List.map_ofFn, Function.comp_def]
      rfl
    change selfDelim (frame (selfDelim (operands (wireList (List.ofFn (placedPacketColumn place i)))))) = _
    rw [hW,hO]
    simp only [frame,code,CircuitTemplate.input,PacketGate.job,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [packetColumns,h]
  simpa only [tup,List.ofFn_eq_map,List.flatMap_map] using
    (List.flatMap_congr (l := List.finRange n) (fun i _ => hAt i))

private theorem packetGateWord_polytime {roles : ℕ} (ops : List (PacketGate roles)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (packetColumns place) = tup ((ops.flatMap fun op => List.ofFn (op.job place)).map CircuitTemplate.input) := by
  induction ops with
  | nil =>
    refine ⟨StringTransducers.rewriteBits [] [] (fun _ => []), StringTransducers.rewriteBits_polytime .., ?_⟩
    intro n ambient place
    simp [StringTransducers.rewriteBits,tup]
  | cons op ops ih =>
    obtain ⟨first,hFirst,hf⟩ := packetGateRows_polytime op
    obtain ⟨rest,hRest,hr⟩ := ih
    refine ⟨fun w => first w ++ rest w,hFirst.append hRest,?_⟩
    intro n ambient place
    simp only [hf,hr,List.flatMap_cons,List.map_append,tup,List.flatMap_append,List.map_ofFn,Function.comp_def]

private theorem packetReadout_polytime {roles : ℕ} (reads : List (Fin roles)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (packetColumns place) = wireList (reads.flatMap fun r => List.ofFn fun i : Fin n => place (r,i)) := by
  induction reads with
  | nil =>
    refine ⟨StringTransducers.rewriteBits [] [] (fun _ => []), StringTransducers.rewriteBits_polytime .., ?_⟩
    intro n ambient place
    simp [StringTransducers.rewriteBits,wireList,tup]
  | cons read reads ih =>
    obtain ⟨field,hField,hf⟩ := tupField_polytime read
    obtain ⟨first,hFirst,hMap⟩ := StackMachineComposition.TupleMap.map_polytime
      (StringTransducers.selfDelim_polytime.comp hField)
    obtain ⟨rest,hRest,hr⟩ := ih
    refine ⟨fun w => first w ++ rest w,hFirst.append hRest,?_⟩
    intro n ambient place
    have hAt (i : Fin n) : field (wireList (List.ofFn (placedPacketColumn place i))) = unary (place (read,i)).val := by
      change field (tup ((List.ofFn (placedPacketColumn place i)).map fun a => unary a.val)) = _
      rw [List.map_ofFn]
      exact hf (fun r => unary (placedPacketColumn place i r).val)
    change first (packetColumns place) ++ rest (packetColumns place) = _
    rw [hr,packetColumns,hMap]
    rw [List.ofFn_eq_map,List.flatMap_map]
    have hWord : (List.finRange n).flatMap (fun i => selfDelim (field (wireList (List.ofFn (placedPacketColumn place i))))) =
        (List.finRange n).flatMap (fun i => selfDelim (unary (place (read,i)).val)) :=
      List.flatMap_congr (fun i _ => congrArg selfDelim (hAt i))
    change ((List.finRange n).flatMap (fun i => selfDelim (field (wireList (List.ofFn (placedPacketColumn place i)))))) ++ _ = _
    rw [hWord]
    simp only [List.ofFn_eq_map,tup,List.flatMap_map,Function.comp_def,
      List.flatMap_cons,wireList,List.map_append,List.map_map,List.flatMap_append]

/-- Exactly one aligned gate group is placed before the next group. Readout
addresses are emitted packet by packet in the order the verifier expects. -/
def packetCliffordEval {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) : EvalCircuit :=
  let jobs := ops.flatMap fun op => List.ofFn (op.job place)
  ⟨ambient,singletonLayers (jobs.map CircuitTemplate.instantiated).flatten,
    reads.flatMap fun r => List.ofFn fun i : Fin n => place (r,i)⟩

theorem packetCliffordEval_reportLength {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) : (packetCliffordEval ops reads place).outW.length = reads.length*n := by
  simp [packetCliffordEval,List.length_flatMap,List.sum_replicate,Nat.mul_comm]

private theorem flattenSingletonMap {α β : Type*} (f : α → β) (l : List α) :
    (l.map fun a => [f a]).flatten = l.map f := by
  induction l with
  | nil => rfl
  | cons a tail ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]

theorem packetCliffordEval_circuit {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) :
    (packetCliffordEval ops reads place).circ = ops.flatMap fun op => List.ofFn fun i =>
      [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction] := by
  have hColumn (op : PacketGate roles) : ((List.ofFn (op.job place)).map CircuitTemplate.instantiated).flatten =
      List.ofFn fun i => [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction] := by
    simp only [List.ofFn_eq_map,List.map_map,Function.comp_def,
      CircuitTemplate.instantiated,PacketGate.job,Steane.embedCircuit,List.map_cons,List.map_nil,
      flattenSingletonMap]
  have hLayers (cs : Layered ambient) (h : ∀ l ∈ cs, l.length = 1) : singletonLayers cs = cs := by
    unfold singletonLayers
    induction cs with
    | nil => rfl
    | cons l cs ih =>
      have hl := h l List.mem_cons_self
      obtain ⟨g,hg⟩ := List.length_eq_one_iff.mp hl
      rw [hg,List.flatten_cons,List.singleton_append,List.map_cons,
        ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
  have hWords : ((ops.flatMap fun op => List.ofFn (op.job place)).map CircuitTemplate.instantiated).flatten =
      ops.flatMap fun op => List.ofFn fun i =>
        [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction] := by
    induction ops with
    | nil => rfl
    | cons op tail ih => simp only [List.flatMap_cons,List.map_append,List.flatten_append,hColumn,ih]
  change singletonLayers ((ops.flatMap fun op => List.ofFn (op.job place)).map CircuitTemplate.instantiated).flatten = _
  rw [hWords,hLayers]
  intro l hl
  obtain ⟨op,_,he⟩ := List.mem_flatMap.mp hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  rfl

theorem packetCliffordEval_sizes {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) :
    (packetCliffordEval ops reads place).circ.flatten.length = ops.length*n ∧
      (packetCliffordEval ops reads place).outW.length = reads.length*n := by
  constructor
  · rw [packetCliffordEval_circuit]
    let column (op : PacketGate roles) : Layered ambient := List.ofFn fun i =>
      [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction]
    change (ops.flatMap column).flatten.length = ops.length*n
    induction ops with
    | nil => simp only [List.flatMap_nil,List.flatten_nil,List.length_nil,Nat.zero_mul]
    | cons op tail ih =>
      simp only [List.flatMap_cons,List.flatten_append,List.length_append,ih,List.length_cons,Nat.succ_mul]
      rw [show (column op).flatten.length = n by
        simp only [column,List.ofFn_eq_map,flattenSingletonMap,List.length_map,List.length_finRange]]
      exact Nat.add_comm _ _
  · change (reads.flatMap fun r => List.ofFn fun i : Fin n => place (r,i)).length = reads.length*n
    induction reads with
    | nil => simp
    | cons r tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm _ _

theorem packetCliffordEval_polytime {roles : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (tup [unary ambient,packetColumns place]) = (packetCliffordEval ops reads place).encode := by
  obtain ⟨jobs,hJobs,hj⟩ := packetGateWord_polytime ops
  obtain ⟨compile,hCompile,hc⟩ := instantiateCircuitTemplates_polytime
  obtain ⟨report,hReport,hr⟩ := packetReadout_polytime reads
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let circ := compile ∘ jobs ∘ field 1
  let out := report ∘ field 1
  refine ⟨fun w => tup [field 0 w,circ w,out w],?_,?_⟩
  · apply tuple_polytime [field 0,circ,out]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hCompile.comp (hJobs.comp (hField 1))
    · exact hReport.comp (hField 1)
  intro n ambient place
  let w := tup [unary ambient,packetColumns place]
  change tup [field 0 w,compile (jobs (field 1 w)),report (field 1 w)] = _
  rw [show field 0 w = unary ambient from hF 0 ![unary ambient,packetColumns place],
    show field 1 w = packetColumns place from hF 1 ![unary ambient,packetColumns place],hj,hc,hr]
  rfl

def syndromeXReadSites : List (Fin 78) :=
  (List.finRange 3).flatMap fun r => List.ofFn (syndromeXSite r)

def syndromeZReadSites : List (Fin 78) :=
  (List.finRange 3).flatMap fun r => List.ofFn (syndromeZSite r)

/-- The literal syndrome CNOTs precede all X basis rotations. The raw report
contains the nine X ancilla packets followed by the 27 Z ancilla packets. -/
def nativeSyndromeGateWord : List (PacketGate 78) :=
  syndromeCNOTWord.map PacketGate.cnot ++ syndromeXReadSites.map PacketGate.hadamard

set_option maxRecDepth 70000 in
set_option maxHeartbeats 5000000 in
theorem nativeSyndromeGateWord_length : nativeSyndromeGateWord.length = 195 := by decide

set_option maxRecDepth 70000 in
set_option maxHeartbeats 5000000 in
theorem outerDecoderWord_length : (threeBlockCNOTWord outerDecoderGates).length = 177 := by decide

def nativeSyndromeEval {n ambient : ℕ} (place : Fin 78 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval nativeSyndromeGateWord (syndromeXReadSites ++ syndromeZReadSites) place

theorem nativeSyndromeEval_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 78 × Fin n ↪ Fin ambient),
      f (tup [unary ambient,packetColumns place]) = (nativeSyndromeEval place).encode :=
  packetCliffordEval_polytime _ _

/-- The outer CNOT decoder is a gate-only command. The later authenticated
Hadamards keep their separate Bell measurement rounds. -/
def nativeOuterDecoderEval {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval ((threeBlockCNOTWord outerDecoderGates).map PacketGate.cnot) [] place

theorem nativeOuterDecoderEval_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient),
      f (tup [unary ambient,packetColumns place]) = (nativeOuterDecoderEval place).encode :=
  packetCliffordEval_polytime _ _

/-- The node begins with the actual reversed CNOT word on its fresh data
packets before any of the fourteen injected CCZ uses. -/
def nativeOuterEncoderEval {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval ((threeBlockCNOTWord outerEncoderGates).map PacketGate.cnot) [] place

theorem outerEncoderWord_length : (threeBlockCNOTWord outerEncoderGates).length = 177 := by
  have hCount (gs : List OuterCnot) : (threeBlockCNOTWord gs).length = 3*gs.length := by
    simp [threeBlockCNOTWord,Nat.succ_mul]
    omega
  rw [hCount,outerEncoderGates,List.length_reverse,← hCount,outerDecoderWord_length]

theorem packetCliffordEval_gateLength {roles n ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin n ↪ Fin ambient) : (packetCliffordEval ops reads place).circ.flatten.length = ops.length*n := by
  rw [packetCliffordEval_circuit]
  let word (op : PacketGate roles) : List (List (Instr ambient)) := List.ofFn fun i =>
    [Steane.embedInstr (op.operands.trans (placedPacketColumn place i)) op.instruction]
  change (ops.flatMap word).flatten.length = ops.length*n
  have hWord (op : PacketGate roles) : (word op).flatten.length = n := by
    unfold word
    rw [List.length_flatten,List.ofFn_eq_map,List.map_map]
    simp [Function.comp_def,List.sum_replicate]
  induction ops with
  | nil => simp only [List.flatMap_nil,List.flatten_nil,List.length_nil,zero_mul]
  | cons op rest ih =>
    rw [List.flatMap_cons,List.flatten_append,List.length_append,ih,hWord,List.length_cons,Nat.succ_mul,Nat.add_comm]

end QSampVerif.TriorthogonalCCZ
