import Theorems.Lem_QSampVerif_MBQCPlacedSchedule

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Matrix Classical

noncomputable section

private theorem flatten_embed {a b : ℕ} (e : Fin a ↪ Fin b) (c : Layered a) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons layer c ih =>
    change (layer.map (Steane.embedInstr e)) ++ (Steane.embedCircuit e c).flatten =
      (layer ++ c.flatten).map (Steane.embedInstr e)
    rw [ih, List.map_append]

private theorem flatten_singletons {a : ℕ} (c : Layered a) : (singletonLayers c).flatten = c.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten

private theorem embedInstr_trans {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (g : Instr a) :
    Steane.embedInstr f (Steane.embedInstr e g) = Steane.embedInstr (e.trans f) g := by
  cases g <;> rfl

/-- Placing a singleton-layer schedule twice is the single composed
placement, including its input and report wires. -/
theorem remapStep_trans {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (step : RoundStep a) :
    remapStep f (remapStep e step) = remapStep (e.trans f) step := by
  have hCirc : singletonLayers (Steane.embedCircuit f (singletonLayers (Steane.embedCircuit e step.circ))) =
      singletonLayers (Steane.embedCircuit (e.trans f) step.circ) := by
    change ((Steane.embedCircuit f (singletonLayers (Steane.embedCircuit e step.circ))).flatten.map fun g => [g]) =
      ((Steane.embedCircuit (e.trans f) step.circ).flatten.map fun g => [g])
    apply congrArg (fun word : List (Instr c) => word.map fun g => [g])
    rw [flatten_embed, flatten_singletons, flatten_embed, flatten_embed, List.map_map]
    apply List.map_congr_left
    intro g _
    exact embedInstr_trans e f g
  rcases step with ⟨inputs, c, outputs⟩
  simp only [remapStep, List.map_map]
  simpa only [Function.Embedding.coe_trans] using congrArg
    (fun circ => (⟨inputs.map (e.trans f), circ, outputs.map (e.trans f)⟩ : RoundStep _)) hCirc

theorem mbqcSplitPlacement_val {n : ℕ} (area data work : ℕ)
    (hData : data + area ≤ work) (hWork : work + area * 7 ≤ n) (i : Fin (area + area * 7)) :
    (mbqcSplitPlacement area data work hData hWork i).val =
      if i.val < area then data + i.val else work + (i.val - area) := rfl

private theorem splitPlacement_trans {n total : ℕ} (base work : ℕ)
    (hd : base + total ≤ work) (hw : work + total * 7 ≤ n)
    (area data scratch : ℕ) (hData : data + area ≤ total) (hScratch : scratch + area * 7 ≤ total * 7) :
    let full := mbqcSplitPlacement total base work hd hw
    let part := mbqcSplitPlacement (n := total + total * 7) area data (total + scratch) (by omega) (by omega)
    let placed := mbqcSplitPlacement (n := n) area (base + data) (work + scratch) (by omega) (by omega)
    part.trans full = placed := by
  dsimp only
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  simp only [Function.Embedding.trans_apply, mbqcSplitPlacement_val]
  by_cases hi : i.val < area
  · simp only [hi, if_true]
    rw [if_pos (by omega), Nat.add_assoc]
  · simp only [hi, if_false]
    rw [if_neg (by omega), show total + scratch + (i.val - area) - total = scratch + (i.val - area) by omega,
      Nat.add_assoc]

private theorem placedMBQCSteps_congr {n data data' work work' : ℕ} (copies : List MBQCDimensions)
    (hData : data + mbqcVertexCount copies ≤ work) (hWork : work + mbqcVertexCount copies * 7 ≤ n)
    (hData' : data' + mbqcVertexCount copies ≤ work') (hWork' : work' + mbqcVertexCount copies * 7 ≤ n)
    (hd : data = data') (hw : work = work') :
    placedMBQCSteps data work copies hData hWork = placedMBQCSteps data' work' copies hData' hWork' := by
  subst data'
  subst work'
  rfl

/-- Local placement into one shared compact data-and-scratch layout
followed by the common physical embedding gives the literal schedules
used by the honest prover. -/
theorem placedMBQCSteps_compact_remap {n total : ℕ} (base work : ℕ)
    (hd : base + total ≤ work) (hw : work + total * 7 ≤ n)
    (data scratch : ℕ) (copies : List MBQCDimensions)
    (hData : data + mbqcVertexCount copies ≤ total)
    (hScratch : scratch + mbqcVertexCount copies * 7 ≤ total * 7) :
    let E := mbqcSplitPlacement total base work hd hw
    let compact := placedMBQCSteps (n := total + total * 7) data (total + scratch) copies (by omega) (by omega)
    let placed := placedMBQCSteps (n := n) (base + data) (work + scratch) copies (by omega) (by omega)
    placed = (compact.1.map (remapStep E), compact.2.map (remapStep E)) := by
  induction copies generalizing data scratch with
  | nil => rfl
  | cons d copies ih =>
    let v := d.vertices
    let grid := MBQCQuantumGrid.affine d.1 d.2
    let E := mbqcSplitPlacement total base work hd hw
    let fresh := mbqcVertexCount copies
    have hD : data + v ≤ total := by simp only [mbqcVertexCount_cons] at hData; omega
    have hS : scratch + v * 7 ≤ total * 7 := by simp only [mbqcVertexCount_cons, Nat.add_mul] at hScratch; omega
    have hD' : (data + v) + fresh ≤ total := by simpa only [mbqcVertexCount_cons, Nat.add_assoc] using hData
    have hS' : (scratch + v * 7) + fresh * 7 ≤ total * 7 := by
      simpa only [mbqcVertexCount_cons, Nat.add_mul, Nat.add_assoc] using hScratch
    let part := mbqcSplitPlacement (n := total + total * 7) v data (total + scratch) (by omega) (by omega)
    let image := mbqcSplitPlacement (n := n) v (base + data) (work + scratch) (by omega) (by omega)
    let localTail := placedMBQCSteps (n := total + total * 7) (data + v) (total + (scratch + v * 7)) copies
      (by omega) (by omega)
    let imageTail := placedMBQCSteps (n := n) (base + (data + v)) (work + (scratch + v * 7)) copies
      (by omega) (by omega)
    have hPart : part.trans E = image := splitPlacement_trans base work hd hw v data scratch hD hS
    have hTail : imageTail = (localTail.1.map (remapStep E), localTail.2.map (remapStep E)) :=
      ih (data + v) (scratch + v * 7) hD' hS'
    have hMap (steps : List (RoundStep (v + v*7))) :
        (steps.map (remapStep part)).map (remapStep E) = steps.map (remapStep image) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s _
      exact (remapStep_trans part E s).trans (congrArg (fun e => remapStep e s) hPart)
    dsimp only [placedMBQCSteps]
    have hCompact :
        placedMBQCSteps (n := total + total * 7) (data + v) (total + scratch + v * 7) copies
          (by omega) (by omega) = localTail := by
      exact placedMBQCSteps_congr copies _ _ _ _ rfl (Nat.add_assoc ..)
    have hPlaced :
        placedMBQCSteps (n := n) (base + data + v) (work + scratch + v * 7) copies
          (by omega) (by omega) = imageTail := by
      exact placedMBQCSteps_congr copies _ _ _ _ (Nat.add_assoc ..) (Nat.add_assoc ..)
    change (grid.schedule.map (remapStep image) ++
        (placedMBQCSteps (n := n) (base + data + v) (work + scratch + v * 7) copies (by omega) (by omega)).1,
      grid.downgradeSchedule.map (remapStep image) ++
        (placedMBQCSteps (n := n) (base + data + v) (work + scratch + v * 7) copies (by omega) (by omega)).2) =
      ((grid.schedule.map (remapStep part) ++
        (placedMBQCSteps (n := total + total * 7) (data + v) (total + scratch + v * 7) copies (by omega) (by omega)).1).map
          (remapStep E),
       (grid.downgradeSchedule.map (remapStep part) ++
        (placedMBQCSteps (n := total + total * 7) (data + v) (total + scratch + v * 7) copies (by omega) (by omega)).2).map
          (remapStep E))
    rw [hCompact, hPlaced, hTail]
    simp only [List.map_append]
    exact Prod.ext (congrArg (· ++ _) (hMap grid.schedule).symm)
      (congrArg (· ++ _) (hMap grid.downgradeSchedule).symm)

/-- Run all copies in a single compact layout with the active
computation vertices first and their unused scratch immediately after. -/
abbrev compactMBQCProver (copies : List MBQCDimensions) : Prover :=
  let total := mbqcVertexCount copies
  let n := total + total * 7
  let p := placedMBQCSteps (n := n) 0 total copies (by simp [total]) (Nat.le_refl n)
  ⟨n, p.1 ++ p.2⟩

/-- The whole placed continuation is a single embedding of the compact
schedule, even though its rounds were serialized as separate copy sweeps. -/
theorem placedMBQCSteps_full_remap {n : ℕ} (base work : ℕ) (copies : List MBQCDimensions)
    (hd : base + mbqcVertexCount copies ≤ work) (hw : work + mbqcVertexCount copies * 7 ≤ n) :
    let E := mbqcSplitPlacement (mbqcVertexCount copies) base work hd hw
    let placed := placedMBQCSteps (n := n) base work copies hd hw
    placed.1 ++ placed.2 = (compactMBQCProver copies).steps.map (remapStep E) := by
  let total := mbqcVertexCount copies
  let E := mbqcSplitPlacement total base work hd hw
  let placed := placedMBQCSteps (n := n) base work copies hd hw
  let small := placedMBQCSteps (n := total + total * 7) 0 total copies (by simp [total]) (Nat.le_refl _)
  have he : placed = (small.1.map (remapStep E), small.2.map (remapStep E)) := by
    have h := placedMBQCSteps_compact_remap base work hd hw 0 0 copies (by simp) (by simp)
    simpa only [Nat.add_zero] using h
  change placed.1 ++ placed.2 = (small.1 ++ small.2).map (remapStep E)
  rw [he]
  exact (List.map_append ..).symm


end

end QSampVerif.HNTest.NativeMeasurement
