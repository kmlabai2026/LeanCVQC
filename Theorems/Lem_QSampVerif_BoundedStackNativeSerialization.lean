import Theorems.Lem_QSampVerif_BoundedStackNativeIndices
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 QAlgorithms.Complexity
open NativeRoundSerializer UnaryTupleArithmetic

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

private abbrev nFields (cap : ℕ) := fieldCount Γ Λ σ cap

private def lookupJobs (M : Λ → Stmt Γ Λ σ) (cap : ℕ) (i : Fin (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)) :
    List (CircuitTemplate (nativeStepWidth M cap)) :=
  NativeTemplateStream.jobs
    ((NativeProgramInterpreter.lookupRowEmbedding _ _ i).trans (nativeStepLayout M cap).lookup)
    ((NativeParallelLookup.lookupCodes (bitTable M cap i)).map NativeProgramInterpreter.lookupRowTemplate)

private abbrev LookupRow (Γ : K → Type) (Λ σ : Type) [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)] :=
  Σ cap : ℕ, Fin (fieldCount Γ Λ σ cap)

private def rowArgs (d : LookupRow Γ Λ σ) : Fin 2 → ℕ := ![d.1, d.2.val]

private theorem input_pair (a b : ℕ) : input ![a, b] = tup [unary a, unary b] := rfl

private theorem lookupJobRow_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap (i : Fin (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)),
      f (tup [unary cap, unary i.val]) = tup ((lookupJobs M cap i).map CircuitTemplate.input) := by
  let arity := lookupArity M
  let wires (d : LookupRow Γ Λ σ) :=
    (NativeProgramInterpreter.lookupRowEmbedding _ arity d.2).trans (nativeStepLayout M d.1).lookup
  let n := fun a : Fin 2 → ℕ => nFields (Γ := Γ) (Λ := Λ) (σ := σ) (a 0)
  let value := fun (j : Fin (NativeProgramInterpreter.width 1 1 arity)) a =>
    n a + NativeProgramInterpreter.lookupRowWire (n a) arity (a 1) j.val
  have hCap : HasProgram (fun a : Fin 2 → ℕ => a 0) := argument 0
  have hI : HasProgram (fun a : Fin 2 → ℕ => a 1) := argument 1
  have hn : HasProgram n := fieldCount_hasProgram hCap
  have hValue : ∀ j, HasProgram (value j) := by
    intro j
    simp only [value, NativeProgramInterpreter.lookupRowWire]
    by_cases h0 : j.val = 0
    · simp only [if_pos h0]
      exact add hn hI
    · simp only [if_neg h0]
      by_cases hj : j.val < 1 + arity
      · simp only [if_pos hj]
        exact add hn (add (add hn (mul hI (constant _))) (constant _))
      · simp only [if_neg hj]
        exact add hn (add (add hn (mul hn (constant _))) (constant _))
  let templates (i : Fin (tableClassCount M)) :=
    let c := (tableClassIndex M).symm i
    (NativeParallelLookup.lookupCodes (classBitTable M c.1 c.2)).map NativeProgramInterpreter.lookupRowTemplate
  obtain ⟨f, hf, hSpec⟩ := NativeTemplateStream.jobs_polytime (rowArgs (Γ := Γ) (Λ := Λ) (σ := σ))
    wires value hValue (fun _ _ => rfl) templates (tableClassNumber_hasProgram M hCap hI)
    (fun d => tableClassNumber_bound M d.1 d.2)
  refine ⟨f, hf, fun cap i => ?_⟩
  have h := hSpec ⟨cap, i⟩
  change f (tup [unary cap, unary i.val]) = _ at h
  unfold lookupJobs
  rw [bitTable_eq_classNumber M cap i]
  exact h

private theorem gatherSizeInput_polytime {size : (Fin 1 → ℕ) → ℕ} (hSize : HasProgram size) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = tup [unary cap, unary (size ![cap])] := by
  obtain ⟨n, hn, hnSpec⟩ := hSize
  let count := n ∘ selfDelim
  have hCount : PolyTimeComputable count := hn.comp StringTransducers.selfDelim_polytime
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [id w, count w], hId.tup2 hCount, fun cap => ?_⟩
  have hInput : input ![cap] = selfDelim (unary cap) := by simp [input, tup, List.ofFn_succ]
  change tup [unary cap, n (selfDelim (unary cap))] = _
  rw [← hInput, hnSpec]

private theorem familyRows_polytime {width : ℕ → ℕ} {count : ℕ → ℕ}
    (hCount : HasProgram (fun a : Fin 1 → ℕ => count (a 0)))
    (jobs : ∀ cap, Fin (count cap) → List (CircuitTemplate (width cap)))
    (hRow : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap i, f (tup [unary cap, unary i.val]) =
      tup ((jobs cap i).map CircuitTemplate.input)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap,
      f (unary cap) = tup (((List.finRange (count cap)).flatMap (jobs cap)).map CircuitTemplate.input) := by
  obtain ⟨row, hRow, hSpec⟩ := hRow
  obtain ⟨emit, hEmit, hEmitted⟩ := NativeTemplateStream.indexedRows_polytime hRow
  obtain ⟨size, hSize, hSizeSpec⟩ := gatherSizeInput_polytime hCount
  refine ⟨emit ∘ size, hEmit.comp hSize, fun cap => ?_⟩
  change emit (size (unary cap)) = _
  rw [hSizeSpec, hEmitted, ← TicketRows.finRange_values, List.flatMap_map, List.map_flatMap, tup, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  exact hSpec cap i

/-- Exact fixed-template stream for the truth table stage of a bounded native transition. -/
theorem lookupJobs_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap,
      f (unary cap) = tup (((List.finRange (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)).flatMap
        (lookupJobs M cap)).map CircuitTemplate.input) :=
  familyRows_polytime (fieldCount_hasProgram (argument 0)) (lookupJobs M) (lookupJobRow_polytime M)

private abbrev GatherRow (M : Λ → Stmt Γ Λ σ) :=
  Σ cap : ℕ, Fin (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)

private def gatherWires (M : Λ → Stmt Γ Λ σ) (d : GatherRow M) : Fin 2 ↪ Fin (nativeStepWidth M d.1) :=
  let L := (nativeStepLayout M d.1).gather
  let s := (L.route d.2).getD ⟨0, by
    have hi := d.2.isLt
    apply Nat.pos_of_ne_zero
    intro hz
    change d.2.val < fieldCount Γ Λ σ d.1 * lookupArity M at hi
    rw [hz, Nat.zero_mul] at hi
    exact Nat.not_lt_zero _ hi⟩
  NativeWireGather.pairEmbedding (L.input s) (L.output d.2) (L.disjoint s d.2)

private def gatherJobs (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (s : Fin (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)) :
    List (CircuitTemplate (nativeStepWidth M cap)) :=
  NativeTemplateStream.jobs (gatherWires M ⟨cap, s⟩)
    (if ((nativeStepLayout M cap).gather.route s).isSome then [NativeWireGather.copyTemplate] else [])

private def gatherClass (M : Λ → Stmt Γ Λ σ) (cap slot : ℕ) : ℕ :=
  let i := slot / lookupArity M
  let j := slot % lookupArity M
  if j < fieldHeader Λ σ then 1 else if routePosition M i j < cap then 1 else 0

private def gatherInputNumber (M : Λ → Stmt Γ Λ σ) (cap slot : ℕ) : ℕ :=
  let i := slot / lookupArity M
  let j := slot % lookupArity M
  if j < fieldHeader Λ σ then j
  else
    let pos := routePosition M i j
    if pos < cap then kindNumber Γ Λ σ j + cellStride Γ * pos else 0

omit [DecidableEq K] in
private theorem gatherRoute_number (M : Λ → Stmt Γ Λ σ) (d : GatherRow M) :
    ((nativeStepLayout M d.1).gather.route d.2).map Fin.val =
      routeNumber M d.1 (d.2.val / lookupArity M) (d.2.val % lookupArity M) :=
  bitRoute_eq_number M d.1 (finProdFinEquiv.symm d.2).1 (finProdFinEquiv.symm d.2).2

omit [DecidableEq K] in
private theorem gatherClass_eq (M : Λ → Stmt Γ Λ σ) (d : GatherRow M) :
    gatherClass M d.1 d.2.val = if ((nativeStepLayout M d.1).gather.route d.2).isSome then 1 else 0 := by
  have ho : ((nativeStepLayout M d.1).gather.route d.2).isSome =
      (((nativeStepLayout M d.1).gather.route d.2).map Fin.val).isSome := Option.isSome_map.symm
  rw [ho, gatherRoute_number]
  by_cases hj : d.2.val % lookupArity M < fieldHeader Λ σ
  · simp [gatherClass, routeNumber, hj]
  · by_cases hp : routePosition M (d.2.val / lookupArity M) (d.2.val % lookupArity M) < d.1 <;>
      simp [gatherClass, routeNumber, hj, hp]

omit [DecidableEq K] in
private theorem gatherOutput_number (M : Λ → Stmt Γ Λ σ) (d : GatherRow M) :
    ((nativeStepLayout M d.1).gather.output d.2).val =
      nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1 + nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1 + d.2.val := by
  let n := nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1
  let r : Fin n × Fin (lookupArity M) := finProdFinEquiv.symm d.2
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply d.2)
  change r.2.val + lookupArity M * r.1.val = d.2.val at h
  change n + (n + r.1.val * lookupArity M + r.2.val) = n + n + d.2.val
  rw [Nat.mul_comm r.1.val]
  omega

omit [DecidableEq K] in
private theorem gatherWires_number (M : Λ → Stmt Γ Λ σ) (d : GatherRow M) (j : Fin 2) :
    (gatherWires M d j).val =
      if j = 0 then gatherInputNumber M d.1 d.2.val
      else nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1 + nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1 + d.2.val := by
  by_cases hZero : j = 0
  · rw [if_pos hZero]
    subst j
    let r := (nativeStepLayout M d.1).gather.route d.2
    have hGet (s : Fin (nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1)) (hs : s.val = 0) :
        (r.getD s).val = (r.map Fin.val).getD 0 := by cases r <;> simp [hs]
    have hVal : (gatherWires M d 0).val = (r.map Fin.val).getD 0 := hGet _ rfl
    rw [hVal, gatherRoute_number]
    by_cases hj : d.2.val % lookupArity M < fieldHeader Λ σ
    · simp [routeNumber, gatherInputNumber, hj]
    · by_cases hp : routePosition M (d.2.val / lookupArity M) (d.2.val % lookupArity M) < d.1 <;>
        simp [routeNumber, gatherInputNumber, hj, hp]
  · rw [if_neg hZero, ← gatherOutput_number M d]
    change (if j = 0 then _ else (nativeStepLayout M d.1).gather.output d.2).val = _
    rw [if_neg hZero]

omit [DecidableEq K] in
private theorem gatherJobRow_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap
      (s : Fin (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)),
      f (tup [unary cap, unary s.val]) = tup ((gatherJobs M cap s).map CircuitTemplate.input) := by
  let D := GatherRow M
  let args (d : D) : Fin 2 → ℕ := ![d.1, d.2.val]
  let n (a : Fin 2 → ℕ) := nFields (Γ := Γ) (Λ := Λ) (σ := σ) (a 0)
  let value (j : Fin 2) (a : Fin 2 → ℕ) :=
    if j = 0 then gatherInputNumber M (a 0) (a 1) else n a + n a + a 1
  have hCap : HasProgram (fun a : Fin 2 → ℕ => a 0) := argument 0
  have hSlot : HasProgram (fun a : Fin 2 → ℕ => a 1) := argument 1
  have hn : HasProgram n := fieldCount_hasProgram hCap
  have hi := UnaryFixedDivision.div hSlot (lookupArity M)
  have hj := UnaryFixedDivision.mod hSlot (lookupArity M)
  have hpos := routePosition_hasProgram M hi hj
  have hValue : ∀ j, HasProgram (value j) := by
    intro j
    by_cases hz : j = 0
    · simp only [value, if_pos hz]
      exact ifLt hj (constant _) hj
        (ifLt hpos hCap (add (kindNumber_hasProgram hj) (mul (constant _) hpos)) (constant 0))
    · simp only [value, if_neg hz]
      exact add (add hn hn) hSlot
  have hClass : HasProgram (fun a => gatherClass M (a 0) (a 1)) :=
    ifLt hj (constant _) (constant 1) (ifLt hpos hCap (constant 1) (constant 0))
  have hBound (d : D) : gatherClass M (args d 0) (args d 1) < 2 := by
    change gatherClass M d.1 d.2.val < 2
    rw [gatherClass_eq]
    split <;> omega
  let table (i : Fin 2) : List (Layered 2) := if i.val = 0 then [] else [NativeWireGather.copyTemplate]
  obtain ⟨f, hf, hs⟩ := NativeTemplateStream.jobs_polytime args (gatherWires M) value hValue
    (fun d j => (gatherWires_number M d j).symm) table hClass hBound
  refine ⟨f, hf, fun cap s => ?_⟩
  have h := hs ⟨cap, s⟩
  change f (tup [unary cap, unary s.val]) =
    tup ((NativeTemplateStream.jobs (gatherWires M ⟨cap, s⟩)
      (table ⟨gatherClass M cap s.val, _⟩)).map CircuitTemplate.input) at h
  rw [gatherJobs, h]
  congr 3
  change (if gatherClass M cap s.val = 0 then [] else [NativeWireGather.copyTemplate]) = _
  rw [gatherClass_eq M ⟨cap, s⟩]
  split <;> simp_all

omit [DecidableEq K] in
private theorem gatherJobs_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap,
      f (unary cap) = tup (((List.finRange (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)).flatMap
        (gatherJobs M cap)).map CircuitTemplate.input) := by
  let count := fun cap => nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M
  have hCount : HasProgram (fun a : Fin 1 → ℕ => count (a 0)) :=
    mul (fieldCount_hasProgram (Γ := Γ) (Λ := Λ) (σ := σ) (argument 0)) (constant (lookupArity M))
  exact familyRows_polytime (width := nativeStepWidth M) (count := count) hCount
    (gatherJobs M) (gatherJobRow_polytime M)

private theorem embedCircuit_comp {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (v : Layered a) :
    Steane.embedCircuit f (Steane.embedCircuit e v) = Steane.embedCircuit (e.trans f) v := by
  simp only [Steane.embedCircuit, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro layer _
  apply List.map_congr_left
  intro instr _
  cases instr <;> rfl

private theorem embedCircuit_flatMap {n m : ℕ} {α : Type} (e : Fin n ↪ Fin m)
    (xs : List α) (f : α → Layered n) :
    Steane.embedCircuit e (xs.flatMap f) = xs.flatMap (fun i => Steane.embedCircuit e (f i)) := by
  exact List.map_flatMap

private theorem parallelJobs_eq_circuit {m n bits : ℕ}
    (e : Fin (NativeProgramInterpreter.width n n bits) ↪ Fin m)
    (f : Fin n → (Fin bits → Bool) → Bool) :
    ((List.finRange n).flatMap (fun i => NativeTemplateStream.jobs
      ((NativeProgramInterpreter.lookupRowEmbedding n bits i).trans e)
      ((NativeParallelLookup.lookupCodes (f i)).map NativeProgramInterpreter.lookupRowTemplate))).flatMap
      CircuitTemplate.instantiated = Steane.embedCircuit e (NativeParallelLookup.circuit f) := by
  rw [NativeParallelLookup.circuit_eq_templates, embedCircuit_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  rw [embedCircuit_flatMap]
  simp only [NativeTemplateStream.jobs, List.map_map, List.flatMap_map, Function.comp_def,
    CircuitTemplate.instantiated]
  apply List.flatMap_congr
  intro code hCode
  exact (embedCircuit_comp (NativeProgramInterpreter.lookupRowEmbedding n bits i) e
    (NativeProgramInterpreter.lookupRowTemplate code)).symm

private theorem lookupJobs_eq_circuit (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    ((List.finRange (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)).flatMap (lookupJobs M cap)).flatMap
      CircuitTemplate.instantiated =
      Steane.embedCircuit (nativeStepLayout M cap).lookup (NativeParallelLookup.circuit (bitTable M cap)) :=
  parallelJobs_eq_circuit (nativeStepLayout M cap).lookup (bitTable M cap)

omit [DecidableEq K] in
private theorem gatherJobs_eq_circuit (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    ((List.finRange (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)).flatMap
        (gatherJobs M cap)).flatMap CircuitTemplate.instantiated =
      NativeWireGather.circuit (nativeStepLayout M cap).gather := by
  rw [NativeWireGather.circuit_eq_templates, List.flatMap_assoc]
  apply List.flatMap_congr
  intro s hs
  unfold gatherJobs NativeTemplateStream.jobs
  cases h : (nativeStepLayout M cap).gather.route s <;>
    simp [h, CircuitTemplate.instantiated, gatherWires, NativeWireGather.copyTemplate_embed]

/-- The existing bounded native transition circuit is uniformly serializable. -/
theorem nativeStep_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap,
      f (unary cap) = encCirc (singletonLayers (nativeStep M cap)) := by
  obtain ⟨g, hg, hGather⟩ := gatherJobs_polytime M
  obtain ⟨l, hl, hLookup⟩ := lookupJobs_polytime M
  obtain ⟨build, hBuild, hSpec⟩ := instantiateCircuitTemplates_polytime
  refine ⟨build ∘ (fun w => g w ++ l w ++ g w), hBuild.comp ((hg.append hl).append hg), fun cap => ?_⟩
  let a := (List.finRange (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)).flatMap (gatherJobs M cap)
  let b := (List.finRange (nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)).flatMap (lookupJobs M cap)
  dsimp only [Function.comp_apply]
  rw [hGather, hLookup]
  have hTuple : tup (a.map CircuitTemplate.input) ++ tup (b.map CircuitTemplate.input) ++
      tup (a.map CircuitTemplate.input) = tup ((a ++ b ++ a).map CircuitTemplate.input) := by
    simp only [List.map_append, tup, List.flatMap_append]
  change build (tup (a.map CircuitTemplate.input) ++ tup (b.map CircuitTemplate.input) ++
    tup (a.map CircuitTemplate.input)) = _
  rw [hTuple, hSpec]
  change encCirc (singletonLayers ((a ++ b ++ a).flatMap CircuitTemplate.instantiated)) = _
  rw [List.flatMap_append, List.flatMap_append, gatherJobs_eq_circuit, lookupJobs_eq_circuit]
  rfl

end

end QSampVerif.BoundedStackExecution
