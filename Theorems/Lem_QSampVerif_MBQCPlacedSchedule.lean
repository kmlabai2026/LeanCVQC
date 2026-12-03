import Theorems.Lem_QSampVerif_MBQCLayouts
import Theorems.Lem_QSampVerif_MBQCTerminalEncoding
import Theorems.Lem_QSampVerif_MBQCSplitBanks

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval

def mbqcVertexCount (copies : List MBQCDimensions) : ℕ := (copies.map MBQCDimensions.vertices).sum

@[simp] theorem mbqcVertexCount_cons (d : MBQCDimensions) (ds : List MBQCDimensions) :
    mbqcVertexCount (d::ds) = d.vertices+mbqcVertexCount ds := rfl

private theorem placedBounds {n data work : ℕ} (d : MBQCDimensions) (ds : List MBQCDimensions)
    (hData : data+mbqcVertexCount (d::ds) ≤ work) (hWork : work+mbqcVertexCount (d::ds)*7 ≤ n) :
    data+d.vertices ≤ work ∧ work+d.vertices*7 ≤ n ∧
      data+d.vertices+mbqcVertexCount ds ≤ work+d.vertices*7 ∧
      work+d.vertices*7+mbqcVertexCount ds*7 ≤ n := by
  rw [mbqcVertexCount_cons] at hData hWork
  rw [Nat.add_mul] at hWork
  omega

/-- All honest edge sweeps precede the terminal Pauli conversions, with
each pass in copy order. The data bank is contiguous across copies, and
the prover takes the scratch coordinates from a separate public bank. -/
def placedMBQCSteps {n : ℕ} (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) :
    List (RoundStep n) × List (RoundStep n) :=
  match copies with
  | [] => ([],[])
  | d :: ds =>
    let grid := MBQCQuantumGrid.affine d.1 d.2
    let h := placedBounds d ds hData hWork
    let e := mbqcSplitPlacement d.vertices data work h.1 h.2.1
    let tail := placedMBQCSteps (data+d.vertices) (work+d.vertices*7) ds h.2.2.1 h.2.2.2
    (grid.schedule.map (remapStep e) ++ tail.1,grid.downgradeSchedule.map (remapStep e) ++ tail.2)

theorem placedMBQCSteps_length {n : ℕ} (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) :
    (placedMBQCSteps data work copies hData hWork).1.length = (copies.map MBQCDimensions.edgeRounds).sum ∧
      (placedMBQCSteps data work copies hData hWork).2.length = (copies.map MBQCDimensions.terminalRounds).sum := by
  induction copies generalizing data work with
  | nil => simp [placedMBQCSteps]
  | cons d ds ih =>
    let h := placedBounds d ds hData hWork
    have hTail := ih (data+d.vertices) (work+d.vertices*7) h.2.2.1 h.2.2.2
    simp only [placedMBQCSteps,List.length_append,List.map_cons,List.sum_cons,hTail.1,hTail.2]
    dsimp only [MBQCDimensions.vertices,MBQCQuantumGrid.width]
    constructor
    · rw [List.length_map]
      exact congrArg (fun m => m + (ds.map MBQCDimensions.edgeRounds).sum)
        ((MBQCQuantumGrid.affine d.1 d.2).schedule_length)
    · rw [List.length_map]
      exact congrArg (fun m => m + (ds.map MBQCDimensions.terminalRounds).sum)
        ((MBQCQuantumGrid.affine d.1 d.2).downgradeSchedule_count)

private theorem remapStep_preserves_valid {n m : ℕ} (e : Fin n ↪ Fin m) (s : RoundStep n)
    (hi : s.inW.Nodup) (ho : s.outW.Nodup) :
    (remapStep e s).inW.Nodup ∧ (remapStep e s).outW.Nodup ∧ ∀ l ∈ (remapStep e s).circ, LayerOk l :=
  ⟨hi.map e.injective,ho.map e.injective,singletonLayers_layerOk _⟩

theorem placedMBQCSteps_valid {n : ℕ} (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) (step : RoundStep n)
    (hs : step ∈ (placedMBQCSteps data work copies hData hWork).1 ++ (placedMBQCSteps data work copies hData hWork).2) :
    step.inW.Nodup ∧ step.outW.Nodup ∧ ∀ l ∈ step.circ, LayerOk l := by
  induction copies generalizing data work with
  | nil => simp [placedMBQCSteps] at hs
  | cons d ds ih =>
    let grid := MBQCQuantumGrid.affine d.1 d.2
    let h := placedBounds d ds hData hWork
    let e := mbqcSplitPlacement d.vertices data work h.1 h.2.1
    let tail := placedMBQCSteps (data+d.vertices) (work+d.vertices*7) ds h.2.2.1 h.2.2.2
    change step ∈ (grid.schedule.map (remapStep e) ++ tail.1) ++ (grid.downgradeSchedule.map (remapStep e) ++ tail.2) at hs
    simp only [List.mem_append] at hs
    rcases hs with (he | ht) | hd | ht
    · obtain ⟨s,hm,rfl⟩ := List.mem_map.mp he
      have hg := grid.schedule_valid s hm
      exact remapStep_preserves_valid e s hg.1 hg.2.1
    · exact ih _ _ h.2.2.1 h.2.2.2 (List.mem_append_left _ ht)
    · obtain ⟨s,hm,rfl⟩ := List.mem_map.mp hd
      have hg := grid.downgradeSchedule_valid s hm
      exact remapStep_preserves_valid e s hg.1 hg.2.1
    · exact ih _ _ h.2.2.1 h.2.2.2 (List.mem_append_right _ ht)

/-- Place a whole serialized schedule on the same certified wire map,
including the original measurement ports and input-message order. -/
theorem remapMBQCRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (steps : List (RoundStep n)),
      f (tup [wireList (List.ofFn e),tup (steps.map roundCode)]) =
        tup ((steps.map (remapStep e)).map roundCode) := by
  obtain ⟨shift,hShift,hs⟩ := remapRoundCode_polytime
  obtain ⟨headers,hHeaders,hh⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨run,hRun,hr⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hShift)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let pack (w : Str) := selfDelim (field 0 w) ++ field 1 w
  have hPack : PolyTimeComputable pack := (StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1)
  refine ⟨run ∘ headers ∘ pack,hRun.comp (hHeaders.comp hPack),?_⟩
  intro n m e steps
  let a : Fin 2 → Str := ![wireList (List.ofFn e),tup (steps.map roundCode)]
  let w := tup (List.ofFn a)
  have h₀ : field 0 w = wireList (List.ofFn e) := hF 0 a
  have h₁ : field 1 w = tup (steps.map roundCode) := hF 1 a
  change run (headers (selfDelim (field 0 w) ++ field 1 w)) = _
  rw [h₀,h₁,hh,hr]
  have hStep (s : RoundStep n) : shift (tup [wireList (List.ofFn e),roundCode s]) = roundCode (remapStep e s) := hs e s
  simp only [List.flatMap_map,List.map_map,Function.comp_def,hStep]
  simp only [tup,List.flatMap_map]

end QSampVerif
