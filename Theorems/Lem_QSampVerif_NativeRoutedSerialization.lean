import Theorems.Lem_QSampVerif_BoundedStackNativeSerialization

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.NativeRoutedSerialization

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic
open BoundedStackExecution (familyRows_polytime parallelJobs_eq_circuit)

noncomputable section

/-- A fixed-arity native routed lookup parameterized by a unary capacity. -/
structure Family (inputs outputs : ℕ → ℕ) (bits : ℕ) where
  route : ∀ cap, Fin (outputs cap) → Fin bits → Option (Fin (inputs cap))
  table : ∀ cap, Fin (outputs cap) → (Fin bits → Bool) → Bool

variable {inputs outputs : ℕ → ℕ} {bits : ℕ}

abbrev Family.width (_ : Family inputs outputs bits) (cap : ℕ) :=
  inputs cap + NativeProgramInterpreter.width (outputs cap) (outputs cap) bits

abbrev Family.layout (F : Family inputs outputs bits) (cap : ℕ) := NativeRoutedLookup.onBanks (F.route cap)

def Family.circuit (F : Family inputs outputs bits) (cap : ℕ) : Layered (F.width cap) :=
  NativeRoutedLookup.circuit (F.layout cap) (F.table cap)

private def lookupJobs (F : Family inputs outputs bits) (cap : ℕ) (o : Fin (outputs cap)) :
    List (CircuitTemplate (F.width cap)) :=
  NativeTemplateStream.jobs
    ((NativeProgramInterpreter.lookupRowEmbedding (outputs cap) bits o).trans (F.layout cap).lookup)
    ((NativeParallelLookup.lookupCodes (F.table cap o)).map NativeProgramInterpreter.lookupRowTemplate)

private theorem lookupRows_polytime (F : Family inputs outputs bits)
    (hIn : HasProgram (fun a : Fin 2 → ℕ => inputs (a 0)))
    (hOut : HasProgram (fun a : Fin 2 → ℕ => outputs (a 0)))
    {classes : ℕ} (table : Fin classes → (Fin bits → Bool) → Bool)
    (code : ℕ → ℕ → ℕ) (hCode : HasProgram (fun a : Fin 2 → ℕ => code (a 0) (a 1)))
    (hBound : ∀ cap (o : Fin (outputs cap)), code cap o.val < classes)
    (hTable : ∀ cap (o : Fin (outputs cap)), F.table cap o = table ⟨code cap o.val, hBound cap o⟩) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap o, f (tup [unary cap, unary o.val]) =
      tup ((lookupJobs F cap o).map CircuitTemplate.input) := by
  let D := Σ cap : ℕ, Fin (outputs cap)
  let arg (d : D) : Fin 2 → ℕ := ![d.1, d.2.val]
  let wires (d : D) :=
    (NativeProgramInterpreter.lookupRowEmbedding (outputs d.1) bits d.2).trans (F.layout d.1).lookup
  let value (j : Fin (NativeProgramInterpreter.width 1 1 bits)) (a : Fin 2 → ℕ) :=
    inputs (a 0) + NativeProgramInterpreter.lookupRowWire (outputs (a 0)) bits (a 1) j.val
  have ho : HasProgram (fun a : Fin 2 → ℕ => a 1) := argument 1
  have hValue (j : Fin (NativeProgramInterpreter.width 1 1 bits)) : HasProgram (value j) := by
    by_cases h0 : j.val = 0
    · simp only [value, NativeProgramInterpreter.lookupRowWire, if_pos h0]
      exact add hIn ho
    · simp only [value, NativeProgramInterpreter.lookupRowWire, if_neg h0]
      by_cases hj : j.val < 1 + bits
      · simp only [if_pos hj]
        exact add hIn (add (add hOut (mul ho (constant _))) (constant _))
      · simp only [if_neg hj]
        exact add hIn (add (add hOut (mul hOut (constant _))) (constant _))
  let templates (i : Fin classes) :=
    (NativeParallelLookup.lookupCodes (table i)).map NativeProgramInterpreter.lookupRowTemplate
  obtain ⟨f, hf, hs⟩ := NativeTemplateStream.jobs_polytime arg wires value hValue (fun _ _ => rfl)
    templates hCode (fun d => hBound d.1 d.2)
  refine ⟨f, hf, fun cap o => ?_⟩
  have he := hs ⟨cap, o⟩
  change f (tup [unary cap, unary o.val]) = _ at he
  unfold lookupJobs
  rw [hTable]
  exact he

private theorem gatherDestination (F : Family inputs outputs bits) (cap : ℕ)
    (j : Fin (outputs cap * bits)) :
    ((F.layout cap).gather.output j).val = inputs cap + outputs cap + j.val := by
  let pair : Fin (outputs cap) × Fin bits := finProdFinEquiv.symm j
  have hPair := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  change pair.2.val + bits * pair.1.val = j.val at hPair
  change inputs cap + (outputs cap + pair.1.val * bits + pair.2.val) = inputs cap + outputs cap + j.val
  rw [Nat.mul_comm pair.1.val]
  omega

private def gatherWirePlacement (F : Family inputs outputs bits) (cap : ℕ)
    (j : Fin (outputs cap * bits)) : Fin 2 ↪ Fin (F.width cap) :=
  let L := (F.layout cap).gather
  let zeroWire : Fin (F.width cap) := ⟨0, by
    change 0 < inputs cap + (outputs cap + outputs cap * bits + bits + 5)
    omega⟩
  let source := (L.route j).map L.input |>.getD zeroWire
  NativeWireGather.pairEmbedding source (L.output j) (by
    change ((L.route j).map L.input).getD zeroWire ≠ L.output j
    cases h : L.route j with
    | none =>
      have hout : outputs cap ≠ 0 := by
        intro hz
        have hlt := j.isLt
        have hw : outputs cap * bits = 0 := by simp [hz]
        omega
      simp only [h, Option.map_none, Option.getD_none]
      intro he
      have hVal := congrArg Fin.val he
      change 0 = ((F.layout cap).gather.output j).val at hVal
      rw [gatherDestination] at hVal
      omega
    | some i => simpa only [h, Option.map_some, Option.getD_some] using L.disjoint i j)

private def gatherJobs (F : Family inputs outputs bits) (cap : ℕ) (j : Fin (outputs cap * bits)) :
    List (CircuitTemplate (F.width cap)) :=
  NativeTemplateStream.jobs (gatherWirePlacement F cap j)
    (if ((F.layout cap).gather.route j).isSome then [NativeWireGather.copyTemplate] else [])

private theorem gatherRows_polytime (F : Family inputs outputs bits)
    (hIn : HasProgram (fun a : Fin 2 → ℕ => inputs (a 0)))
    (hOut : HasProgram (fun a : Fin 2 → ℕ => outputs (a 0)))
    (source enabled : ℕ → ℕ → ℕ)
    (hSource : HasProgram (fun a : Fin 2 → ℕ => source (a 0) (a 1)))
    (hEnabled : HasProgram (fun a : Fin 2 → ℕ => enabled (a 0) (a 1)))
    (hs : ∀ cap (j : Fin (outputs cap * bits)),
      source cap j.val = (((F.layout cap).gather.route j).map Fin.val).getD 0)
    (he : ∀ cap (j : Fin (outputs cap * bits)),
      enabled cap j.val = if ((F.layout cap).gather.route j).isSome then 1 else 0) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap j, f (tup [unary cap, unary j.val]) =
      tup ((gatherJobs F cap j).map CircuitTemplate.input) := by
  let D := Σ cap : ℕ, Fin (outputs cap * bits)
  let arg (d : D) : Fin 2 → ℕ := ![d.1, d.2.val]
  let wire (i : Fin 2) (a : Fin 2 → ℕ) :=
    if i = 0 then source (a 0) (a 1) else inputs (a 0) + outputs (a 0) + a 1
  have hWire (i : Fin 2) : HasProgram (wire i) := by
    by_cases h : i = 0
    · simpa only [wire, if_pos h] using hSource
    · simpa only [wire, if_neg h] using add (add hIn hOut) (argument 1)
  have hPlacement (d : D) (i : Fin 2) : wire i (arg d) = (gatherWirePlacement F d.1 d.2 i).val := by
    by_cases h : i = 0
    · subst i
      have hh := hs d.1 d.2
      change source d.1 d.2.val = _
      rw [hh]
      let r := (F.layout d.1).gather.route d.2
      change (r.map Fin.val).getD 0 =
        ((r.map (F.layout d.1).gather.input).getD ⟨0, by
          change 0 < inputs d.1 + (outputs d.1 + outputs d.1 * bits + bits + 5)
          omega⟩).val
      cases r <;> rfl
    · simp only [wire, if_neg h]
      change inputs d.1 + outputs d.1 + d.2.val = (if i = 0 then _ else (F.layout d.1).gather.output d.2).val
      rw [if_neg h, gatherDestination]
  let templates (i : Fin 2) : List (Layered 2) := if i.val = 0 then [] else [NativeWireGather.copyTemplate]
  have hBound (d : D) : enabled (arg d 0) (arg d 1) < 2 := by
    change enabled d.1 d.2.val < 2
    rw [he]
    split <;> omega
  obtain ⟨f, hf, h⟩ := NativeTemplateStream.jobs_polytime arg (fun d => gatherWirePlacement F d.1 d.2)
    wire hWire hPlacement templates hEnabled hBound
  refine ⟨f, hf, fun cap j => ?_⟩
  have hr := h ⟨cap, j⟩
  change f (tup [unary cap, unary j.val]) = _ at hr
  rw [hr, gatherJobs]
  congr 3
  change (if enabled cap j.val = 0 then [] else [NativeWireGather.copyTemplate]) = _
  rw [he]
  split <;> simp_all

private theorem lookupJobs_circuit (F : Family inputs outputs bits) (cap : ℕ) :
    ((List.finRange (outputs cap)).flatMap (lookupJobs F cap)).flatMap CircuitTemplate.instantiated =
      Steane.embedCircuit (F.layout cap).lookup (NativeParallelLookup.circuit (F.table cap)) :=
  parallelJobs_eq_circuit (F.layout cap).lookup (F.table cap)

private theorem gatherJobs_circuit (F : Family inputs outputs bits) (cap : ℕ) :
    ((List.finRange (outputs cap * bits)).flatMap (gatherJobs F cap)).flatMap CircuitTemplate.instantiated =
      NativeWireGather.circuit (F.layout cap).gather := by
  rw [NativeWireGather.circuit_eq_templates, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  unfold gatherJobs NativeTemplateStream.jobs
  cases he : (F.layout cap).gather.route j <;>
    simp [he, CircuitTemplate.instantiated, gatherWirePlacement, NativeWireGather.copyTemplate_embed]

/-- Serialize the actual routed lookup given polynomial-time arithmetic for
the wire dimensions, finite truth-table index, and optional gather addresses. -/
theorem Family.circuit_polytime (F : Family inputs outputs bits)
    (hIn : HasProgram (fun a : Fin 2 → ℕ => inputs (a 0)))
    (hOut : HasProgram (fun a : Fin 2 → ℕ => outputs (a 0)))
    (hCount : HasProgram (fun a : Fin 1 → ℕ => outputs (a 0)))
    {classes : ℕ} (table : Fin classes → (Fin bits → Bool) → Bool)
    (code : ℕ → ℕ → ℕ) (hCode : HasProgram (fun a : Fin 2 → ℕ => code (a 0) (a 1)))
    (hBound : ∀ cap (o : Fin (outputs cap)), code cap o.val < classes)
    (hTable : ∀ cap (o : Fin (outputs cap)), F.table cap o = table ⟨code cap o.val, hBound cap o⟩)
    (source enabled : ℕ → ℕ → ℕ)
    (hSource : HasProgram (fun a : Fin 2 → ℕ => source (a 0) (a 1)))
    (hEnabled : HasProgram (fun a : Fin 2 → ℕ => enabled (a 0) (a 1)))
    (hs : ∀ cap (j : Fin (outputs cap * bits)),
      source cap j.val = (((F.layout cap).gather.route j).map Fin.val).getD 0)
    (he : ∀ cap (j : Fin (outputs cap * bits)),
      enabled cap j.val = if ((F.layout cap).gather.route j).isSome then 1 else 0) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = encCirc (singletonLayers (F.circuit cap)) := by
  obtain ⟨g, hg, hG⟩ := familyRows_polytime (width := F.width) (count := fun cap => outputs cap * bits)
    (mul hCount (constant bits)) (gatherJobs F) (gatherRows_polytime F hIn hOut source enabled hSource hEnabled hs he)
  obtain ⟨l, hl, hL⟩ := familyRows_polytime (width := F.width) (count := outputs)
    hCount (lookupJobs F) (lookupRows_polytime F hIn hOut table code hCode hBound hTable)
  obtain ⟨build, hBuild, hSpec⟩ := instantiateCircuitTemplates_polytime
  refine ⟨build ∘ (fun w => g w ++ l w ++ g w), hBuild.comp ((hg.append hl).append hg), fun cap => ?_⟩
  let a := (List.finRange (outputs cap * bits)).flatMap (gatherJobs F cap)
  let b := (List.finRange (outputs cap)).flatMap (lookupJobs F cap)
  dsimp only [Function.comp_apply]
  rw [hG, hL]
  have ht : tup (a.map CircuitTemplate.input) ++ tup (b.map CircuitTemplate.input) ++
      tup (a.map CircuitTemplate.input) = tup ((a ++ b ++ a).map CircuitTemplate.input) := by
    simp only [List.map_append, tup, List.flatMap_append]
  change build (tup (a.map CircuitTemplate.input) ++ tup (b.map CircuitTemplate.input) ++
    tup (a.map CircuitTemplate.input)) = _
  rw [ht, hSpec]
  change encCirc (singletonLayers ((a ++ b ++ a).flatMap CircuitTemplate.instantiated)) = _
  rw [List.flatMap_append, List.flatMap_append, gatherJobs_circuit, lookupJobs_circuit]
  rfl

end

end QSampVerif.NativeRoutedSerialization
