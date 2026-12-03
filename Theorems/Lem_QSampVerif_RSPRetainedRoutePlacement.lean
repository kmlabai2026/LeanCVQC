import Theorems.Lem_QSampVerif_RSPCanonicalMBQCContinuation

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Classical

noncomputable section

variable {r : ℕ} [NeZero r]

private theorem map_route {I : Type} {n m : ℕ} (e : Fin n ↪ Fin m) (src dst : I ↪ Fin n)
    (h : ∀ i j, src i ≠ dst j) (vertices : List I) :
    (retainedRouteWord src dst h vertices).map (Steane.embedInstr e) =
      retainedRouteWord (src.trans e) (dst.trans e) (fun i j he => h i j (e.injective he)) vertices := by
  simp only [retainedRouteWord,List.map_flatMap]
  rfl

private theorem singleton_word_embed {n m : ℕ} (e : Fin n ↪ Fin m) (word : List (Instr n)) :
    Steane.embedCircuit e (singletonLayers [word]) = singletonLayers [word.map (Steane.embedInstr e)] := by
  simp only [Steane.embedCircuit,singletonLayers,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_map]
  rfl

private theorem flatten_mapped_singletons {n m : ℕ} (e : Fin n ↪ Fin m) (word : List (Instr n)) :
    (word.map (List.map (Steane.embedInstr e) ∘ fun g => [g])).flatten = word.map (Steane.embedInstr e) := by
  induction word with
  | nil => rfl
  | cons g word ih => exact congrArg (Steane.embedInstr e g :: ·) ih

/-- The routed Bell round embeds with precisely its original tag-report
ordering and the native chronological SWAP word. -/
theorem rspTagRoutedStep_embed {n m N : ℕ} (e : Fin n ↪ Fin m) (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (out : RSPTagVertex r ↪ Fin n) (h : ∀ p v, bank p ≠ out v) :
    rspTagRoutedStep (bank.trans e) keep (out.trans e) (fun p v he => h p v (e.injective he)) =
      ⟨[],Steane.embedCircuit e (rspTagRoutedStep bank keep out h).circ,(rspTagRoutedStep bank keep out h).outW.map e⟩ := by
  let ports := rspTagIncidenceWire r bank keep
  let source := rspRetainedComputationPorts bank keep
  let tags := rspTagNativeStep r ports
  let vertices := rspChronologicalVertices r
  let word := retainedRouteWord source out (fun i j => h (keep i,0) j) vertices
  let placedWord := retainedRouteWord (source.trans e) (out.trans e) (fun i j he => h (keep i,0) j (e.injective he)) vertices
  change (⟨[],(rspTagNativeStep r (ports.trans e)).circ ++ singletonLayers [placedWord],
      (rspTagNativeStep r (ports.trans e)).outW⟩ : RoundStep m) =
    (⟨[],Steane.embedCircuit e (tags.circ ++ singletonLayers [word]),tags.outW.map e⟩ : RoundStep m)
  rw [rspTagNativeStep_embed]
  have hRoute : word.map (Steane.embedInstr e) = placedWord := map_route e source out (fun i j => h (keep i,0) j) vertices
  have hCirc : Steane.embedCircuit e (tags.circ ++ singletonLayers [word]) =
      Steane.embedCircuit e tags.circ ++ singletonLayers [placedWord] := by
    unfold Steane.embedCircuit
    rw [List.map_append]
    exact congrArg (Steane.embedCircuit e tags.circ ++ ·) ((singleton_word_embed e word).trans (congrArg (fun w => singletonLayers [w]) hRoute))
  rw [hCirc]

/-- The routed Bell word is already in singleton layers, so the standard
native round remapper embeds it literally. -/
theorem rspTagRoutedStep_remap {n m N : ℕ} (e : Fin n ↪ Fin m) (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (out : RSPTagVertex r ↪ Fin n) (h : ∀ p v, bank p ≠ out v) :
    remapStep e (rspTagRoutedStep bank keep out h) =
      rspTagRoutedStep (bank.trans e) keep (out.trans e) (fun p v he => h p v (e.injective he)) := by
  rw [rspTagRoutedStep_embed]
  change (⟨[],singletonLayers (Steane.embedCircuit e (rspTagRoutedStep bank keep out h).circ),_⟩ : RoundStep m) = _
  congr 1
  unfold rspTagRoutedStep
  simp only [rspTagNativeStep,Steane.embedCircuit,singletonLayers,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.map_append,List.map_map,List.flatten_append]
  rw [flatten_mapped_singletons,flatten_mapped_singletons]
  simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil]

/-- The routed round depends on the ordered selected wires and output
coordinates. Additional attempt banks never enter its gate or report lists. -/
theorem rspTagRoutedStep_congrSelected {n L R : ℕ} (left : (Fin L × Fin 9) ↪ Fin n)
    (right : (Fin R × Fin 9) ↪ Fin n) (keepL : RSPTagVertex r ↪ Fin L) (keepR : RSPTagVertex r ↪ Fin R)
    (out outR : RSPTagVertex r ↪ Fin n) (hOut : out = outR) (hL : ∀ p v, left p ≠ out v) (hR : ∀ p v, right p ≠ outR v)
    (hWire : ∀ v j, left (keepL v,j) = right (keepR v,j)) :
    rspTagRoutedStep left keepL out hL = rspTagRoutedStep right keepR outR hR := by
  subst outR
  have hPorts : rspTagIncidenceWire r left keepL = rspTagIncidenceWire r right keepR := by
    apply Function.Embedding.ext
    intro p
    exact hWire (rspTagPort r p).1 (rspTagPort r p).2.succ
  have hSources : rspRetainedComputationPorts left keepL = rspRetainedComputationPorts right keepR := by
    apply Function.Embedding.ext
    intro v
    exact hWire v 0
  have hRoute (src dst : RSPTagVertex r ↪ Fin n) (he : src = dst)
      (e₁ : ∀ i j, src i ≠ out j) (e₂ : ∀ i j, dst i ≠ out j) :
      retainedRouteWord src out e₁ (rspChronologicalVertices r) = retainedRouteWord dst out e₂ (rspChronologicalVertices r) := by
    subst dst
    rfl
  have hWord := hRoute _ _ hSources (fun i j => hL (keepL i,0) j) (fun i j => hR (keepR i,0) j)
  unfold rspTagRoutedStep
  dsimp only
  rw [hPorts,hWord]

/-- Placing canonical retained wires reproduces the literal Bell/SWAP
word and the full placed MBQC schedule, with matching data and work
coordinates throughout. -/
theorem canonicalMBQC_steps_remap {n : ℕ} (copies : List MBQCDimensions)
    (hM : mbqcVertexCount copies ≤ r*r) (e : Fin (CanonicalMBQC.width r copies) ↪ Fin n)
    (data work : ℕ) (hd : data+mbqcVertexCount copies ≤ work) (hw : work+mbqcVertexCount copies*7 ≤ n)
    (hOut : ∀ a b, (CanonicalMBQC.original r copies).trans e a ≠ (CanonicalMBQC.output r copies).trans e b)
    (hPlacement :
      (mbqcSplitPlacement (n := CanonicalMBQC.width r copies) (mbqcVertexCount copies) (r*r*9) (r*r*9+r*r)
        (by omega) (by unfold CanonicalMBQC.width CanonicalMBQC.work; omega)).trans e =
      mbqcSplitPlacement (mbqcVertexCount copies) data work hd hw) :
    let tail := placedMBQCSteps data work copies hd hw
    (CanonicalMBQC.steps r copies hM).map (remapStep e) =
      rspTagRoutedStep ((CanonicalMBQC.original r copies).trans e) (rspTagVertexOrder r).toEmbedding
        ((CanonicalMBQC.output r copies).trans e) hOut :: (tail.1 ++ tail.2) := by
  intro tail
  let p := CanonicalMBQC.tail copies hM
  let active := mbqcSplitPlacement (n := CanonicalMBQC.width r copies) (mbqcVertexCount copies) (r*r*9) (r*r*9+r*r)
    (by omega) (by unfold CanonicalMBQC.width CanonicalMBQC.work; omega)
  let dest := mbqcSplitPlacement (mbqcVertexCount copies) data work hd hw
  have hFirst : remapStep e (CanonicalMBQC.tag r copies) =
      rspTagRoutedStep ((CanonicalMBQC.original r copies).trans e) (rspTagVertexOrder r).toEmbedding
        ((CanonicalMBQC.output r copies).trans e) hOut := by
    unfold CanonicalMBQC.tag
    rw [rspTagRoutedStep_remap]
  have hBase : p.1 ++ p.2 = (compactMBQCProver copies).steps.map (remapStep active) :=
    placedMBQCSteps_full_remap (r*r*9) (r*r*9+r*r) copies (by omega) (by unfold CanonicalMBQC.width CanonicalMBQC.work; omega)
  have hTail : tail.1 ++ tail.2 = (compactMBQCProver copies).steps.map (remapStep dest) :=
    placedMBQCSteps_full_remap data work copies hd hw
  change remapStep e (CanonicalMBQC.tag r copies) :: (p.1 ++ p.2).map (remapStep e) = _
  rw [hFirst,hBase,hTail,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  exact (remapStep_trans active e s).trans (congrArg (fun place => remapStep place s) hPlacement)

end

end QSampVerif.HNTest.NativeMeasurement
