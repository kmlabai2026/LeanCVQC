import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement
import Theorems.Lem_QSampVerif_NativeSourceTapeInitialize
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Extending the live chart and allocating a local tape block commute.
The earlier attempts therefore occupy the same physical addresses at
the selected cutoff and at the end of the full source schedule. -/
theorem nativeSourceTapeSlicePlacement_comp_chart {n m size tape : ℕ} (chart : Fin n ↪ Fin m)
    (slot : Fin size ↪ Fin tape) :
    (nativeSourceTapeSlicePlacement n slot).trans (sourceTapeChartPlacement chart tape) =
      (sourceTapeChartPlacement chart size).trans (nativeSourceTapeSlicePlacement m slot) := by
  apply Function.Embedding.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change sourceTapeChartPlacement chart tape (nativeSourceTapeSlicePlacement n slot (coreWire n size j)) =
      nativeSourceTapeSlicePlacement m slot (sourceTapeChartPlacement chart size (coreWire n size j))
    rw [nativeSourceTapeSlicePlacement_core,sourceTapeChartPlacement_data,sourceTapeChartPlacement_data,nativeSourceTapeSlicePlacement_core]
  · intro j
    change sourceTapeChartPlacement chart tape (nativeSourceTapeSlicePlacement n slot (packetWire n size j)) =
      nativeSourceTapeSlicePlacement m slot (sourceTapeChartPlacement chart size (packetWire n size j))
    rw [nativeSourceTapeSlicePlacement_packet,sourceTapeChartPlacement_history,sourceTapeChartPlacement_history,nativeSourceTapeSlicePlacement_packet]

/-- A fixed advice stage compiled at its original time agrees exactly
with its placement on the larger chart after the selected response. -/
theorem NativeSourceLocalCall.placed_circuit_grow {before after n m size tape : ℕ}
    (T : NativeSourceLocalCall before after size) (early : Fin after ↪ Fin n) (late : Fin n ↪ Fin m)
    (slot : Fin size ↪ Fin tape) :
    Steane.embedCircuit (sourceTapeChartPlacement late tape) (T.placed early slot).circuit =
      (T.placed (early.trans late) slot).circuit := by
  change Steane.embedCircuit (sourceTapeChartPlacement late tape)
    (Steane.embedCircuit (nativeSourceTapeSlicePlacement n slot) (Steane.embedCircuit (sourceTapeChartPlacement early size) T.circuit)) =
    Steane.embedCircuit (nativeSourceTapeSlicePlacement m slot) (Steane.embedCircuit (sourceTapeChartPlacement (early.trans late) size) T.circuit)
  rw [native_embedCircuit_trans (nativeSourceTapeSlicePlacement n slot) (sourceTapeChartPlacement late tape),
    nativeSourceTapeSlicePlacement_comp_chart,
    ← native_embedCircuit_trans (sourceTapeChartPlacement late size) (nativeSourceTapeSlicePlacement m slot),
    native_embedCircuit_trans (sourceTapeChartPlacement early size) (sourceTapeChartPlacement late size),sourceTapeChartPlacement_comp]

/-- The tape initialization follows the same protected coordinates
when the comparison grows the live source chart. -/
theorem nativeSourceTapeInitialize_grow {n m tape : ℕ} (chart : Fin n ↪ Fin m) (a : Qubits tape) :
    Steane.embedCircuit (sourceTapeChartPlacement chart tape) (nativeSourceTapeInitialize (n := n) a) =
      nativeSourceTapeInitialize (n := m) a := by
  rw [nativeSourceTapeInitialize,nativeSourceTapeInitialize,native_embedCircuit_trans]
  congr 1
  exact Function.Embedding.ext fun j => sourceTapeChartPlacement_history chart j

/-- Compile the exact original prefix on the live chart at the chosen
cut, including the one common private tape initialization. -/
noncomputable def nativeSourceTapeOrderedPrefix {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m) (a : Qubits tape) : Layered (m+tape) :=
  nativeSourceTapeInitialize a ++ (List.finRange cut.val).flatMap (fun j =>
    let i := Fin.castLE cut.isLt.le j
    ((T i).placed (chart j) (slot i)).circuit)

/-- The selected circuit's prefix is exactly the prefix of the already
placed native schedule. Growing to the final chart changes addresses
in the expected way and leaves the ordered protected tape intact. -/
theorem nativeSourceTapeOrderedPrefix_embed {N m final tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (early : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m)
    (late : ∀ i : Fin (N+1), Fin (live i) ↪ Fin final) (e : Fin m ↪ Fin final)
    (hChart : ∀ j, (early j).trans e = late (Fin.castLE cut.isLt.le j).succ) (a : Qubits tape) :
    let ss := List.ofFn fun i => (T i).placed (late i.succ) (slot i)
    Steane.embedCircuit (sourceTapeChartPlacement e tape) (nativeSourceTapeOrderedPrefix live width T slot cut early a) =
      nativeSourceTapeInitialize a ++ (ss.take cut.val).flatMap NativeSourceRecordedStage.circuit := by
  intro ss
  let beforeCalls (j : Fin cut.val) :=
    let i := Fin.castLE cut.isLt.le j
    (T i).placed (late i.succ) (slot i)
  have hTake : ss.take cut.val = List.ofFn beforeCalls := by
    apply List.ext_getElem
    · simp only [ss,List.length_take,List.length_ofFn,Nat.min_eq_left cut.isLt.le]
    · intro j h1 h2
      simp only [ss,List.getElem_take,List.getElem_ofFn,beforeCalls]
      rfl
  let placement := sourceTapeChartPlacement e tape
  have hFlatMap (f : Fin cut.val → Layered (m+tape)) (l : List (Fin cut.val)) :
      Steane.embedCircuit (sourceTapeChartPlacement e tape) (l.flatMap f) =
        l.flatMap (fun i => Steane.embedCircuit (sourceTapeChartPlacement e tape) (f i)) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,List.flatMap_cons,native_embedCircuit_append,ih]
  rw [nativeSourceTapeOrderedPrefix,native_embedCircuit_append,nativeSourceTapeInitialize_grow,hFlatMap,hTake]
  congr 1
  have hList : List.ofFn beforeCalls = (List.finRange cut.val).map beforeCalls := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_finRange]
      congr
  rw [hList,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  change Steane.embedCircuit placement ((T (Fin.castLE cut.isLt.le j)).placed (early j) (slot (Fin.castLE cut.isLt.le j))).circuit = _
  rw [NativeSourceLocalCall.placed_circuit_grow,hChart]

/-- A fresh selected raw row is outside all earlier physical stages
and remains blank through the actual prepared cutoff. -/
theorem nativeSourceTapeOrderedPrefix_preserves_blank {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m) (a : Qubits tape)
    (p : Fin tape) (hBlank : a p = false) (hApart : ∀ i : Fin N, i.val < cut.val → p ∉ Set.range (slot i)) :
    ∀ l ∈ nativeSourceTapeOrderedPrefix live width T slot cut chart a,
      ∀ g ∈ l, historyMixingWire g ≠ some (packetWire m tape p) := by
  intro l hl g hg
  rw [nativeSourceTapeOrderedPrefix] at hl
  rcases List.mem_append.mp hl with hSeed | hCalls
  · exact nativeSourceTapeInitialize_preserves_blank a p hBlank l hSeed g hg
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hCalls
    let i := Fin.castLE cut.isLt.le j
    exact nativeSourceTapePlacedStage_preserves_unallocated (chart j) (slot i) (T i).circuit p
      (hApart i j.isLt) l hj g hg

/-- Substituting the retained word at the selected occurrence never
changes any earlier physical circuit in the completed prefix. -/
theorem nativeSourceTapeOrderedPrefix_update {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m) (a : Qubits tape)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut)) :
    nativeSourceTapeOrderedPrefix live width (Function.update T cut selected) slot cut chart a =
      nativeSourceTapeOrderedPrefix live width T slot cut chart a := by
  unfold nativeSourceTapeOrderedPrefix
  congr 1
  apply List.flatMap_congr
  intro j _
  have hj : Fin.castLE cut.isLt.le j ≠ cut := by
    intro he
    have h := congrArg Fin.val he
    exact (Nat.ne_of_lt j.isLt) h
  simp only [Function.update_of_ne hj]

/-- The complete tail contains only the subsequent original attempts,
so its physical gates are independent of the selected ciphertext. -/
theorem nativeSourceTapeOrderedTail_update {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut)) :
    (List.ofFn (fun i => ((Function.update T cut selected i).placed (chart i.succ) (slot i)))).drop (cut.val+1) =
      (List.ofFn (fun i => ((T i).placed (chart i.succ) (slot i)))).drop (cut.val+1) := by
  apply List.ext_getElem
  · simp only [List.length_drop,List.length_ofFn]
  · intro j h1 h2
    simp only [List.getElem_drop,List.getElem_ofFn]
    have hNe (h : cut.val+1+j < N) : (⟨cut.val+1+j,h⟩ : Fin N) ≠ cut := by
      intro he
      have eq := congrArg Fin.val he
      change cut.val+1+j = cut.val at eq
      omega
    simp only [Function.update_of_ne (hNe (by simp only [List.length_drop,List.length_ofFn] at h1; omega))]

/-- Every later original source stage uses a tape slice disjoint from
the selected ciphertext response. Its raw copied bits stay protected. -/
theorem nativeSourceTapeOrderedTail_preserves_cut {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N) (chart : ∀ i, Fin (live i) ↪ Fin m)
    (hApart : ∀ i j, i ≠ j → ∀ p, slot i p ∉ Set.range (slot j)) (p : Fin (width cut)) :
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))
    ∀ l ∈ (ss.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit,
      ∀ g ∈ l, historyMixingWire g ≠ some (packetWire m tape (slot cut p)) := by
  intro ss l hl g hg
  obtain ⟨s,hs,hL⟩ := List.mem_flatMap.mp hl
  obtain ⟨j,hj,hS⟩ := List.mem_iff_getElem.mp hs
  have hIndex : cut.val+1+j < N := by
    simp only [ss,List.length_drop,List.length_ofFn] at hj
    omega
  let i : Fin N := ⟨cut.val+1+j,hIndex⟩
  have hEq : (T i).placed (chart i.succ) (slot i) = s := by
    simpa only [ss,List.getElem_drop,List.getElem_ofFn,i] using hS
  rw [← hEq] at hL
  have hNe : cut ≠ i := by
    intro eq
    have he := congrArg Fin.val eq
    change cut.val = cut.val+1+j at he
    omega
  exact nativeSourceTapePlacedStage_preserves_unallocated (chart i.succ) (slot i) (T i).circuit (slot cut p)
    (hApart cut i hNe p) l hL g hg

/-- Change only the chosen original retained operation in the complete
chronological circuit, preserving both its actual prefix and its tail. -/
theorem nativeSourceTapeOrderedStages_update {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut)) :
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))
    let switched := List.ofFn (fun i => (Function.update T cut selected i).placed (chart i.succ) (slot i))
    switched = ss.take cut.val ++ (selected.placed (chart cut.succ) (slot cut))::ss.drop (cut.val+1) := by
  intro ss switched
  have hFit : cut.val < switched.length := by simp [switched]
  have hPrefix : switched.take cut.val = ss.take cut.val := by
    apply List.ext_getElem
    · simp only [ss,switched,List.length_take,List.length_ofFn]
    · intro j h1 h2
      simp only [ss,switched,List.getElem_take,List.getElem_ofFn]
      have hj : j < cut.val := by
        simp only [switched,List.length_take,List.length_ofFn,Nat.min_eq_left cut.isLt.le] at h1
        exact h1
      have hNe (h : j < N) : (⟨j,h⟩ : Fin N) ≠ cut := fun eq => (Nat.ne_of_lt hj) (congrArg Fin.val eq)
      simp only [Function.update_of_ne (hNe (hj.trans cut.isLt))]
  have hTail : switched.drop (cut.val+1) = ss.drop (cut.val+1) :=
    nativeSourceTapeOrderedTail_update live width T slot cut chart selected
  have hCut : switched[cut.val] = selected.placed (chart cut.succ) (slot cut) := by
    simp only [switched,List.getElem_ofFn]
    change (Function.update T cut selected cut).placed (chart cut.succ) (slot cut) = _
    rw [Function.update_self]
  have hSplit : switched = switched.take cut.val ++ switched[cut.val]::switched.drop (cut.val+1) :=
    (List.take_append_drop cut.val switched).symm.trans
      (congrArg (switched.take cut.val ++ ·) (List.drop_eq_getElem_cons hFit))
  rw [hPrefix,hCut,hTail] at hSplit
  exact hSplit

/-- The selected packet enters its response gate word, leaving the
physical tape initialization independent of that packet. -/
theorem nativeSourceTapeOrderedSeed_update {N : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i)) (cut : Fin N)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut))
    (hSeed : selected.seed = (T cut).seed) :
    nativeSourceTapeSeed width (fun i => (Function.update T cut selected i).seed) =
      nativeSourceTapeSeed width (fun i => (T i).seed) := by
  apply congrArg (nativeSourceTapeSeed width)
  funext i
  by_cases h : i = cut
  · subst i
    rw [Function.update_self,hSeed]
  · rw [Function.update_of_ne h]

/-- The ciphertext-specific selected operation is inserted exactly once
between the physical preparation at the cut and the unchanged tail. -/
theorem nativeSourceTapeOrderedCircuit_atCut {N m final : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (cut : Fin N) (early : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m)
    (late : ∀ i : Fin (N+1), Fin (live i) ↪ Fin final) (e : Fin m ↪ Fin final)
    (hChart : ∀ j, (early j).trans e = late (Fin.castLE cut.isLt.le j).succ)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut))
    (hSeed : selected.seed = (T cut).seed) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun i => (T i).seed)
    let prepend := nativeSourceTapeOrderedPrefix live width T slot cut early a
    let tail := ((List.ofFn fun i => (T i).placed (late i.succ) (slot i)).drop (cut.val+1)).flatMap
      NativeSourceRecordedStage.circuit
    let mid := (selected.placed (late cut.succ) (slot cut)).circuit
    let switched := List.ofFn fun i => ((Function.update T cut selected i).placed (late i.succ) (slot i))
    nativeSourceTapeInitialize (n := final) (nativeSourceTapeSeed width (fun i => (Function.update T cut selected i).seed)) ++
      switched.flatMap NativeSourceRecordedStage.circuit =
      Steane.embedCircuit (sourceTapeChartPlacement e tape) prepend ++ (mid ++ tail) := by
  intro tape slot a prepend tail mid switched
  rw [nativeSourceTapeOrderedSeed_update live width T cut selected hSeed]
  have hSplit := nativeSourceTapeOrderedStages_update live width T slot cut late selected
  change switched = _ at hSplit
  rw [hSplit,List.flatMap_append,List.flatMap_cons,nativeSourceTapeOrderedPrefix_embed live width T slot cut early late e hChart a]
  simp only [a,mid,tail,List.append_assoc]

end QSampVerif.HNTest.NativeLabel
