import Theorems.Lem_QSampVerif_DistillationTreePads
import Theorems.Lem_QSampVerif_NativeRoundSerializer
import Theorems.Lem_QSampVerif_TupleSharedHeader
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic
import Theorems.Lem_QSampVerif_FiniteStateReadout
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval UnaryTupleArithmetic

/-- Physical placement of copy `j` at an aligned coordinate. -/
def fourCopyColumn {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) : Fin 4 ↪ Fin ambient :=
  ⟨fun j => place (j,i), fun _ _ h => congrArg Prod.fst (place.injective h)⟩

/-- The report contains copies two, three, and four in copy-major order. -/
def fourCopyReadout {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) : Fin (3*n) ↪ Fin ambient where
  toFun i := let q := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i; place (q.1.succ,q.2)
  inj' := by
    intro a b h
    apply (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm.injective
    have he := place.injective h
    exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst he)) (congrArg (fun q : Fin 4 × Fin n => q.2) he)

private def distillationCNOTTemplate (rotate : Bool) : Layered 4 :=
  [if rotate then reverseControlsWord else word]

private def distillationReadTemplate (inX : Bool) : Layered 1 :=
  if inX then [[.h 0]] else []

private def oneWire {ambient : ℕ} (i : Fin ambient) : Fin 1 ↪ Fin ambient :=
  ⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩

/-- The aligned CNOT gates execute before the Hadamards that implement
X-basis measurements of the consumed copies. The live copy is unmeasured. -/
def nativeDistillationJobs {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) :
    List (CircuitTemplate ambient) :=
  (List.ofFn fun i => ⟨4,fourCopyColumn place i,distillationCNOTTemplate (pattern i)⟩) ++
  (List.ofFn fun i => ⟨1,oneWire (fourCopyReadout place i),distillationReadTemplate (measuredPattern pattern i)⟩)

def nativeDistillationRound {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) : RoundStep ambient where
  inW := []
  circ := singletonLayers ((nativeDistillationJobs pattern place).map CircuitTemplate.instantiated).flatten
  outW := List.ofFn (fourCopyReadout place)

theorem nativeDistillationRound_valid {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) :
    let s := nativeDistillationRound pattern place
    s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ, LayerOk l := by
  intro s
  refine ⟨List.nodup_nil,?_,?_⟩
  · exact List.nodup_ofFn.mpr (fourCopyReadout place).injective
  · intro l hl
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hl
    simp [LayerOk]

private theorem templateList_gate_bound {ambient : ℕ} (jobs : List (CircuitTemplate ambient)) (k : ℕ)
    (h : ∀ j ∈ jobs, j.instantiated.flatten.length ≤ k) :
    ((jobs.map CircuitTemplate.instantiated).flatten).flatten.length ≤ jobs.length*k := by
  induction jobs with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.length_append,List.length_cons,Nat.succ_mul]
    have hj := h j List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

/-- One node uses exactly three transversal CNOTs per coordinate,
with at most one basis rotation per measured wire. -/
theorem nativeDistillationRound_bounds {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) :
    (nativeDistillationRound pattern place).circ.flatten.length ≤ 6*n ∧
      (nativeDistillationRound pattern place).outW.length = 3*n := by
  let gates := List.ofFn fun i => (⟨4,fourCopyColumn place i,distillationCNOTTemplate (pattern i)⟩ : CircuitTemplate ambient)
  let reads := List.ofFn fun i => (⟨1,oneWire (fourCopyReadout place i),distillationReadTemplate (measuredPattern pattern i)⟩ :
    CircuitTemplate ambient)
  have hg (j : CircuitTemplate ambient) (hj : j ∈ gates) : j.instantiated.flatten.length ≤ 3 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    cases h : pattern i <;> simp [CircuitTemplate.instantiated,Steane.embedCircuit,distillationCNOTTemplate,word,reverseControlsWord]
  have hr (j : CircuitTemplate ambient) (hj : j ∈ reads) : j.instantiated.flatten.length ≤ 1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    cases h : measuredPattern pattern i <;> simp [CircuitTemplate.instantiated,Steane.embedCircuit,distillationReadTemplate]
  refine ⟨?_,List.length_ofFn⟩
  have hGate : ((gates.map CircuitTemplate.instantiated).flatten).flatten.length ≤ n*3 := by
    simpa only [gates,List.length_ofFn] using templateList_gate_bound gates 3 hg
  have hRead : ((reads.map CircuitTemplate.instantiated).flatten).flatten.length ≤ 3*n*1 := by
    simpa only [reads,List.length_ofFn] using templateList_gate_bound reads 1 hr
  change (singletonLayers ((((gates++reads).map CircuitTemplate.instantiated).flatten))).flatten.length ≤ _
  rw [show ∀ c : Layered ambient, (singletonLayers c).flatten = c.flatten from fun c => by
    simpa only [singletonLayers,List.flatMap] using List.flatMap_singleton' c.flatten]
  rw [List.map_append,List.flatten_append,List.flatten_append,List.length_append]
  omega

/-- Public operands for the three transversal CNOTs at each coordinate. -/
def distillationGateColumnWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) : Str :=
  tup (List.ofFn fun i => tup [wireList (List.ofFn (fourCopyColumn place i)),[pattern i]])

/-- Public wire and basis records in the chronological report order. -/
def distillationReadColumnWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) : Str :=
  tup (List.ofFn fun i => tup [unary (fourCopyReadout place i).val,[measuredPattern pattern i]])

private theorem distillationTemplateChoice_polytime (c : Bool → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ b : Bool, f [b] = c b := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => c (w.getD 0 false))
  refine ⟨f,hf,?_⟩
  intro b
  rw [h _ (by simp)]
  rfl

private theorem gateTemplateRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (distillationGateColumnWord pattern place) = tup (List.ofFn fun i =>
        CircuitTemplate.input (⟨4,fourCopyColumn place i,distillationCNOTTemplate (pattern i)⟩ : CircuitTemplate ambient)) := by
  obtain ⟨pick,hPick,hp⟩ := distillationTemplateChoice_polytime (encCirc ∘ distillationCNOTTemplate)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let job (w : Str) := tup [field 0 w,pick (field 1 w)]
  have hJob : PolyTimeComputable job := (hField 0).tup2 (hPick.comp (hField 1))
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hJob)
  refine ⟨f,hf,?_⟩
  intro n ambient pattern place
  let code (i : Fin n) := tup [wireList (List.ofFn (fourCopyColumn place i)),[pattern i]]
  let result (i : Fin n) := CircuitTemplate.input
    (⟨4,fourCopyColumn place i,distillationCNOTTemplate (pattern i)⟩ : CircuitTemplate ambient)
  have hRow (i : Fin n) : job (code i) = result i := by
    let wires := wireList (List.ofFn (fourCopyColumn place i))
    change tup [field 0 (code i),pick (field 1 (code i))] = _
    rw [show field 0 (code i) = wires from hF 0 ![wires,[pattern i]],
      show field 1 (code i) = [pattern i] from hF 1 ![wires,[pattern i]],hp]
    rfl
  change f (tup (List.ofFn code)) = tup (List.ofFn result)
  rw [h]
  change (List.ofFn code).flatMap (fun w => selfDelim (job w)) = _
  rw [← List.flatMap_map, List.map_ofFn, show job ∘ code = result from funext hRow]
  rfl

private theorem readTemplateRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (distillationReadColumnWord pattern place) = tup (List.ofFn fun i =>
        CircuitTemplate.input (⟨1,oneWire (fourCopyReadout place i),distillationReadTemplate (measuredPattern pattern i)⟩ :
          CircuitTemplate ambient)) := by
  obtain ⟨pick,hPick,hp⟩ := distillationTemplateChoice_polytime (encCirc ∘ distillationReadTemplate)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let job (w : Str) := tup [selfDelim (field 0 w),pick (field 1 w)]
  have hJob : PolyTimeComputable job := (StringTransducers.selfDelim_polytime.comp (hField 0)).tup2 (hPick.comp (hField 1))
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hJob)
  refine ⟨f,hf,?_⟩
  intro n ambient pattern place
  let code (i : Fin (3*n)) := tup [unary (fourCopyReadout place i).val,[measuredPattern pattern i]]
  let result (i : Fin (3*n)) := CircuitTemplate.input
    (⟨1,oneWire (fourCopyReadout place i),distillationReadTemplate (measuredPattern pattern i)⟩ : CircuitTemplate ambient)
  have hRow (i : Fin (3*n)) : job (code i) = result i := by
    let wire := unary (fourCopyReadout place i).val
    let bits := [measuredPattern pattern i]
    change tup [selfDelim (field 0 (code i)),pick (field 1 (code i))] = _
    rw [show field 0 (code i) = wire from hF 0 ![wire,bits],show field 1 (code i) = bits from hF 1 ![wire,bits],hp]
    simp only [result,CircuitTemplate.input,wireList,List.ofFn_succ,List.ofFn_zero,oneWire,
      Function.comp_def,tup,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  change f (tup (List.ofFn code)) = tup (List.ofFn result)
  rw [h]
  change (List.ofFn code).flatMap (fun w => selfDelim (job w)) = _
  rw [← List.flatMap_map,List.map_ofFn,show job ∘ code = result from funext hRow]
  rfl

/-- Compile the native four-to-one measurement circuit from the same
public column and basis tables that determine its consumed coordinates. -/
theorem nativeDistillationRoundCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (tup [distillationGateColumnWord pattern place,distillationReadColumnWord pattern place]) =
        encCirc (nativeDistillationRound pattern place).circ := by
  obtain ⟨gate,hGate,hg⟩ := gateTemplateRows_polytime
  obtain ⟨read,hRead,hr⟩ := readTemplateRows_polytime
  obtain ⟨render,hRender,h⟩ := instantiateCircuitTemplates_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  refine ⟨fun w => render (gate (field 0 w) ++ read (field 1 w)),hRender.comp ((hGate.comp (hField 0)).append (hRead.comp (hField 1))),?_⟩
  intro n ambient pattern place
  let a : Fin 2 → Str := ![distillationGateColumnWord pattern place,distillationReadColumnWord pattern place]
  let w := tup (List.ofFn a)
  have h0 : field 0 w = distillationGateColumnWord pattern place := hF 0 a
  have h1 : field 1 w = distillationReadColumnWord pattern place := hF 1 a
  change render (gate (field 0 w) ++ read (field 1 w)) = _
  rw [h0,h1,hg,hr]
  have hWord : tup ((nativeDistillationJobs pattern place).map CircuitTemplate.input) =
      tup (List.ofFn fun i => CircuitTemplate.input
        (⟨4,fourCopyColumn place i,distillationCNOTTemplate (pattern i)⟩ : CircuitTemplate ambient)) ++
      tup (List.ofFn fun i => CircuitTemplate.input
        (⟨1,oneWire (fourCopyReadout place i),distillationReadTemplate (measuredPattern pattern i)⟩ : CircuitTemplate ambient)) := by
    simp only [nativeDistillationJobs,List.map_append,List.map_ofFn,tup,List.flatMap_append,Function.comp_def]
  rw [← hWord,h]
  rfl

end QSampVerif.Distillation
