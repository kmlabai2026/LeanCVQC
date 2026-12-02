import Theorems.Lem_QSampVerif_NativeProgrammableReadout
import Theorems.Lem_QSampVerif_NativeInterpreterGeometry

set_option autoImplicit false

namespace QSampVerif.NativeProgrammableReadout

open QAlgorithms.Complexity NativeProgramInterpreter NativeLiteralSerialization
open UnaryTupleArithmetic NativeRoundSerializer

noncomputable section

private abbrev Task := Σ n : ℕ, Σ reports : ℕ, Fin reports × Fin n

private def args (d : Task) : Fin 4 → ℕ := ![d.1, d.2.1, d.2.2.1.val, d.2.2.2.val]

private theorem literal_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n reports (s : Fin reports) (i : Fin n),
      f (input ![n, reports, s.val, i.val]) =
        encCirc (NativeLiteralMatch.circuit (layout (row s i))) := by
  let readout (d : Task) := row d.2.2.1 d.2.2.2
  let sign (a : Fin 5 → ℕ) := if a 4 < a 3 then 0 else if a 3 < a 4 then 0 else 1
  have hSign : HasProgram sign :=
    ifLt (argument 4) (argument 3) (constant 0)
      (ifLt (argument 3) (argument 4) (constant 0) (constant 1))
  have hSpec (d : Task) (b : Fin (args d 0)) :
      sign (Fin.snoc (args d) b.val) = if (readout d).code b then 1 else 0 := by
    change (if b.val < d.2.2.2.val then 0 else if d.2.2.2.val < b.val then 0 else 1) =
      if address (some d.2.2.2) b then 1 else 0
    by_cases h : d.2.2.2 = b
    · simp [address, h]
    · have hn : d.2.2.2.val ≠ b.val := fun h' => h (Fin.ext h')
      have hs : (some d.2.2.2 : Option (Fin (args d 0))) ≠ some b := fun he => h (Option.some.inj he)
      have hb : address (some d.2.2.2) b = false := by
        apply Bool.eq_false_of_not_eq_true
        intro ht
        exact hs (of_decide_eq_true ht)
      simp only [hb, Bool.false_eq_true, if_false]
      rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
      · rw [if_neg (by omega), if_pos hlt]
      · rw [if_pos hgt]
  obtain ⟨f, hf, h⟩ := literalCircuit_polytime args
    (fun a => a 0 + a 1) (fun a => a 1) (fun a => a 0) (fun a => a 2)
    (add (argument 0) (argument 1)) (argument 1) (argument 0) (argument 2)
    readout (fun _ => rfl) sign hSign hSpec
  exact ⟨f, hf, fun n reports s i => h ⟨n, reports, s, i⟩⟩

private def toffoliTemplate : Layered 3 :=
  [NativeControlledGates.toffoli 0 1 2 (by decide) (by decide) (by decide)]

private def toffoliWires {n reports : ℕ} (s : Fin reports) (i : Fin n) :
    Fin 3 ↪ Fin (width n reports) :=
  let flag := selectionWire (n + reports) reports n
  let a := dataWire (n + reports) reports n (Fin.castAdd reports i)
  let b := report n reports s
  ⟨![flag, a, b], by
    rw [← List.nodup_ofFn]
    change [flag, a, b].Nodup
    have hA : flag ≠ a := by
      intro h
      have hv := congrArg Fin.val h
      have hi := i.isLt
      change n + reports + reports * n = i.val at hv
      omega
    have hB : flag ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      have hs := s.isLt
      change n + reports + reports * n = n + s.val at hv
      omega
    have hAB : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      have hi := i.isLt
      change i.val = n + s.val at hv
      omega
    simp [hA, hB, hAB]⟩

private theorem controlled_eq {n reports : ℕ} (s : Fin reports) (i : Fin n) :
    singletonLayers [NativeLiteralMatch.controlledPart (instantiate (row s i))] =
      singletonLayers (Steane.embedCircuit (toffoliWires s i) toffoliTemplate) := rfl

private theorem controlled_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n reports (s : Fin reports) (i : Fin n),
      f (input ![n, reports, s.val, i.val]) =
        encCirc (singletonLayers [NativeLiteralMatch.controlledPart (instantiate (row s i))]) := by
  let ws (d : Task) := toffoliWires d.2.2.1 d.2.2.2
  let vals (j : Fin 3) (a : Fin 4 → ℕ) :=
    ![a 0 + a 1 + a 1 * a 0, a 3, a 0 + a 2] j
  have hW : WirePrograms args ws := by
    refine ⟨vals, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact add (add (argument 0) (argument 1)) (mul (argument 1) (argument 0))
      · exact argument 3
      · exact add (argument 0) (argument 2)
    · intro d j
      fin_cases j <;> rfl
  obtain ⟨f, hf, h⟩ := nativeTemplate_polytime hW toffoliTemplate
  refine ⟨f, hf, fun n reports s i => ?_⟩
  exact (h ⟨n, reports, s, i⟩).trans (congrArg encCirc (controlled_eq s i).symm)

private def rowParts {n reports : ℕ} (s : Fin reports) (i : Fin n) : List (Layered (width n reports)) :=
  let g := instantiate (row s i)
  [NativeLiteralMatch.circuit g.layout, singletonLayers [NativeLiteralMatch.controlledPart g],
    NativeLiteralMatch.circuit g.layout]

private theorem rowParts_flat {n reports : ℕ} (s : Fin reports) (i : Fin n) :
    (rowParts s i).flatten = NativeLiteralMatch.matchedCircuit (instantiate (row s i)) := by
  simp [rowParts, NativeLiteralMatch.matchedCircuit, List.append_assoc]

private theorem snoc_pair (n reports s : ℕ) : Fin.snoc (![n, reports] : Fin 2 → ℕ) s = ![n, reports, s] := by
  funext j
  fin_cases j <;> rfl

private theorem snoc_triple (n reports s i : ℕ) :
    Fin.snoc (![n, reports, s] : Fin 3 → ℕ) i = ![n, reports, s, i] := by
  funext j
  fin_cases j <;> rfl

/-- The programmable quantum readout table has uniform native serialization
for every data width and number of padded reports. -/
theorem circuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n reports,
      f (input ![n, reports]) = encCirc (singletonLayers (circuit n reports)) := by
  obtain ⟨literal, hLiteral, hl⟩ := literal_polytime
  obtain ⟨control, hControl, hc⟩ := controlled_polytime
  let row := fun w => tup [literal w, control w, literal w]
  have hRow : PolyTimeComputable row := by
    have h := tuple_polytime [literal, control, literal] (by
      intro f hf
      simp at hf
      rcases hf with rfl | rfl | rfl
      · exact hLiteral
      · exact hControl
      · exact hLiteral)
    exact h
  obtain ⟨one, hOne, ho⟩ := NativeTemplateStream.indexedTupleRows_polytime hRow (argument (k := 3) 0)
  obtain ⟨all, hAll, ha⟩ := NativeTemplateStream.indexedTupleRows_polytime hOne (argument (k := 2) 1)
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ all, hJoin.comp hAll, fun n reports => ?_⟩
  let parts := (List.finRange reports).flatMap fun s => (List.finRange n).flatMap (rowParts s)
  have hOneExact (s : Fin reports) :
      one (input ![n, reports, s.val]) = tup (((List.finRange n).flatMap (rowParts s)).map encCirc) := by
    rw [ho]
    change (List.range n).flatMap _ = _
    rw [← TicketRows.finRange_values, List.flatMap_map, List.map_flatMap, tup, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i _
    rw [snoc_triple]
    unfold row rowParts
    rw [hl n reports s i, hc n reports s i]
    rfl
  have hExact : all (input ![n, reports]) = tup (parts.map encCirc) := by
    rw [ha]
    change (List.range reports).flatMap _ = _
    rw [← TicketRows.finRange_values, List.flatMap_map]
    simp only [parts, List.map_flatMap, tup, List.flatMap_assoc]
    apply List.flatMap_congr
    intro s _
    rw [snoc_pair, hOneExact]
    simp only [tup, List.map_flatMap, List.flatMap_assoc]
  change join (all (input ![n, reports])) = _
  rw [hExact, hj]
  have hFlat : parts.flatten = circuit n reports := by
    unfold circuit table NativeProgramInterpreter.circuit NativeLiteralMatch.tableCircuit
    simp only [parts, ← List.flatMap_id, List.flatMap_assoc, List.map_flatMap, List.map_map, Function.comp_def,
      List.flatMap_map]
    apply List.flatMap_congr
    intro s _
    apply List.flatMap_congr
    intro i _
    simpa only [List.flatMap_id] using rowParts_flat s i
  rw [hFlat]

end

end QSampVerif.NativeProgrammableReadout
