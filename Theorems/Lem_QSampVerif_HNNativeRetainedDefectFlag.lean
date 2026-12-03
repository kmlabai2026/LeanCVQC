import Theorems.Lem_QSampVerif_HNNativeDefectFlag
import Theorems.Lem_QSampVerif_HNNativeLabelLayout

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

private def cleanWireAt (n : ℕ) : Fin regularTagCount ↪ Fin (regularTagWidth n) :=
  cleanWire (n + 1) regularTagCount

/-- The G/B result occupies a fresh clean wire next to the rotation scratch. -/
def retainedDefectWire (n : ℕ) : Fin (regularTagWidth n) := cleanWireAt n 1

private def dataPattern (n : ℕ) (v : Qubits 9) : List (Fin (regularTagWidth n) × Bool) :=
  List.ofFn fun j => (retainedDataEmbedding n j, v j)

private abbrev MatchFlagIndex (n : ℕ) (v : Qubits 9) :=
  Fin ((dataPattern n v ++ [(retainedDefectWire n, true)]).length + 1)

private def flagSlot (n : ℕ) (v : Qubits 9) : MatchFlagIndex n v ↪ Fin regularTagCount where
  toFun j := ⟨4 + j.val, by
    have hj := j.isLt
    simp [dataPattern] at hj
    have hBudget : 15 ≤ regularTagCount := by decide
    omega⟩
  inj' _ _ h := Fin.ext (by
    have he := congrArg Fin.val h
    change 4 + _ = 4 + _ at he
    omega)

private theorem clean_ne_clean (n : ℕ) {i j : Fin regularTagCount} (h : i ≠ j) :
    cleanWireAt n i ≠ cleanWireAt n j := fun he => h ((cleanWireAt n).injective he)

private theorem clean_ne_data (n : ℕ) (i : Fin regularTagCount) (j : Fin 9) :
    cleanWireAt n i ≠ retainedDataEmbedding n j := by
  intro he
  have h := congrArg Fin.val he
  change 58 + (n + 1) + i.val = j.val + 1 + 1 at h
  omega

private theorem clean_ne_control (n : ℕ) (i : Fin regularTagCount) :
    cleanWireAt n i ≠ retainedFlagWire n := by
  intro he
  have h := congrArg Fin.val he
  change 58 + (n + 1) + i.val = 0 at h
  omega

private theorem slot_ne_small {n : ℕ} {v : Qubits 9} (j : MatchFlagIndex n v) (i : Fin regularTagCount)
    (hi : i.val < 4) : flagSlot n v j ≠ i := by
  intro he
  have h := congrArg Fin.val he
  change 4 + j.val = i.val at h
  omega

private theorem withMarker_wire {n : ℕ} {v : Qubits 9} (t : Fin (regularTagWidth n) × Bool)
    (ht : t ∈ dataPattern n v ++ [(retainedDefectWire n, true)]) :
    (∃ j : Fin 9, t.1 = retainedDataEmbedding n j) ∨ t.1 = retainedDefectWire n := by
  rcases List.mem_append.mp ht with hd | hf
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (congrArg Prod.fst (List.mem_singleton.mp hf))

private theorem withMarker_off_clean {n : ℕ} {v : Qubits 9} (t : Fin (regularTagWidth n) × Bool)
    (ht : t ∈ dataPattern n v ++ [(retainedDefectWire n, true)])
    (i : Fin regularTagCount) (hi : i ≠ 1) : t.1 ≠ cleanWireAt n i := by
  rcases withMarker_wire t ht with ⟨j, hj⟩ | hf
  · rw [hj]
    exact (clean_ne_data n i j).symm
  · rw [hf]
    exact (clean_ne_clean n hi).symm

private def retainedMatcher (n : ℕ) (v : Qubits 9) : NativeLiteralMatch.Layout (regularTagWidth n) where
  pattern := dataPattern n v
  target := retainedDefectWire n
  zero := cleanWireAt n 2
  borrow := cleanWireAt n 3
  flags := (flagSlot n v).trans (cleanWireAt n)
  zero_ne_borrow := clean_ne_clean n (by decide)
  flags_ne_zero := fun j => clean_ne_clean n (slot_ne_small j 2 (by decide))
  flags_ne_borrow := fun j => clean_ne_clean n (slot_ne_small j 3 (by decide))
  data_ne_zero := fun t ht => withMarker_off_clean t ht 2 (by decide)
  data_ne_borrow := fun t ht => withMarker_off_clean t ht 3 (by decide)
  data_ne_flags := fun t ht j => withMarker_off_clean t ht (flagSlot n v j) (slot_ne_small j 1 (by decide))
  pattern_ne_target := by
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact (clean_ne_data n 1 j).symm

/-- This layout reuses fifteen initialized regular-selector wires and the
existing retained-orientation and data wires. -/
def retainedDefectLayout (n : ℕ) (v : Qubits 9) : DefectLayout (regularTagWidth n) where
  rotation := (retainedLabelLayout n).rotation
  matcher := retainedMatcher n v
  flagOffData := clean_ne_data n 1
  flagOffControl := clean_ne_control n 1
  flagOffScratch := clean_ne_clean n (by decide)
  zeroOffData := clean_ne_data n 2
  flagsOffData := fun a => clean_ne_data n (flagSlot n v a)

theorem retainedDefect_matches (n : ℕ) (v : Qubits 9) (x : Qubits (regularTagWidth n)) :
    NativeLiteralMatch.patternMatches (retainedDefectLayout n v).matcher x =
      decide (x ∘ (retainedDefectLayout n v).rotation.data = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [retainedDefectLayout, retainedMatcher, NativeLiteralMatch.patternMatches, dataPattern,
    List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    exact decide_eq_true (funext fun j => h _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  · intro h t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact congrFun (of_decide_eq_true h) j

/-- The concrete extracted-register flag keeps exactly the matching state
and leaves the whole rejection projection coherent. -/
theorem retainedDefectCircuit_slice {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ : QState (regularTagWidth n))
    (hClean : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0) (b : Bool) (x : Qubits (regularTagWidth n)) :
    let L := retainedDefectLayout n v
    let good := applySiteEffects L.rotation axes v ψ (List.finRange 9)
    runLayered (defectCircuit L axes) ψ (Function.update x (retainedDefectWire n) b) =
      (if b then good else ψ - good) (Function.update x (retainedDefectWire n) false) := by
  let L := retainedDefectLayout n v
  let good := applySiteEffects L.rotation axes v ψ (List.finRange 9)
  have hScratch (y : Qubits (regularTagWidth n)) (hy : y L.rotation.scratch = true) : ψ y = 0 :=
    hClean y 0 hy
  have hMatchScratch (y : Qubits (regularTagWidth n)) (hy : NativeLiteralMatch.dirty L.matcher y) : ψ y = 0 := by
    rcases hy with hz | ⟨j, hj⟩
    · exact hClean y 2 hz
    · exact hClean y (flagSlot n v j) hj
  have he := defectCircuit_slice L axes ψ hScratch hMatchScratch (fun y hy => hClean y 1 hy) b x
  change _ = (if b then good else ψ - good) (Function.update x (retainedDefectWire n) false)
  refine he.trans ?_
  cases b
  · exact congrFun (defectBranch_false_eq_siteEffects L axes v ψ hScratch (retainedDefect_matches n v)) _
  · exact congrFun (defectBranch_true_eq_siteEffects L axes v ψ hScratch (retainedDefect_matches n v)) _

/-- Selecting the single physical flag, then clearing its output coordinate,
gives exactly the paper's (P_{Wv}) or (I-P_{Wv}) on the nine data sites,
orientation flag and complete reference memory. -/
theorem retainedDefectCircuit_projector {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ : QState (regularTagWidth n))
    (hClean : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0) (b : Bool) :
    let L := retainedDefectLayout n v
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    (fun p =>
      let x := (retainedLayoutBasis n).symm p
      if x (retainedDefectWire n) then (0 : ℂ) else
        runLayered (defectCircuit L axes) ψ (Function.update x (retainedDefectWire n) b)) =
      (if b then P else 1 - P) *ᵥ (fun p => ψ ((retainedLayoutBasis n).symm p)) := by
  let L := retainedDefectLayout n v
  let f := retainedDefectWire n
  let good := applySiteEffects L.rotation axes v ψ (List.finRange 9)
  let projectGood := sourceExtractionProjector axes v (RetainedMemory n)
  let xIn := fun p => ψ ((retainedLayoutBasis n).symm p)
  have hGood : (fun p => good ((retainedLayoutBasis n).symm p)) = projectGood *ᵥ xIn :=
    retainedSiteEffects_projector axes v ψ
  have hψZero (x : Qubits (regularTagWidth n)) (hx : x f = true) : ψ x = 0 := hClean x 1 hx
  have hGoodZero := applySiteEffects_zero_track L.rotation axes v (List.finRange 9) f L.flagOffData ψ hψZero
  have hPhysical (x : Qubits (regularTagWidth n)) :
      (if x f then 0 else runLayered (defectCircuit L axes) ψ (Function.update x f b)) =
      (if b then good else ψ - good) x := by
    cases hx : x f
    · have hu : Function.update x f false = x := by
        rw [← hx, Function.update_eq_self]
      simp only [Bool.false_eq_true, if_false]
      exact (retainedDefectCircuit_slice axes v ψ hClean b x).trans (congrArg _ hu)
    · have hZero : (if b then good else ψ - good) x = 0 := by
        cases b <;> simp [hGoodZero x hx, hψZero x hx, good]
      simp only [if_true, hZero]
  change (fun p =>
    if (retainedLayoutBasis n).symm p f then 0 else
      runLayered (defectCircuit L axes) ψ (Function.update ((retainedLayoutBasis n).symm p) f b)) =
    (if b then projectGood else 1 - projectGood) *ᵥ xIn
  trans (fun p => (if b then good else ψ - good) ((retainedLayoutBasis n).symm p))
  · exact funext fun p => hPhysical ((retainedLayoutBasis n).symm p)
  · cases b
    · simp only [Bool.false_eq_true, if_false, Matrix.sub_mulVec, Matrix.one_mulVec]
      exact congrArg (xIn - ·) hGood
    · exact hGood

/-- The binary projection uses a constant number of native instructions,
independent of the adversary's retained memory size. -/
theorem retainedDefectCircuit_numInstr_le (n : ℕ) (axes : Fin 9 → Axis) (v : Qubits 9) :
    numInstr (defectCircuit (retainedDefectLayout n v) axes) ≤ 96066 := by
  simpa [retainedDefectLayout, retainedMatcher, dataPattern] using
    defectCircuit_numInstr_le (retainedDefectLayout n v) axes

end QSampVerif.HNTest.NativeLabel
