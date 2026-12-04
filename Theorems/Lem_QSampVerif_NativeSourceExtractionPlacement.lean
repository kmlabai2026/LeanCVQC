import Theorems.Lem_QSampVerif_NativeSourcePauliPlacement
import Theorems.Lem_QSampVerif_NativeMarkedExtraction
import Theorems.Lem_QSampVerif_NativeMarkedFamilySecondReport
import Theorems.Lem_QSampVerif_SourceChartWirePlacement
import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket ExtendedPauli

theorem retainedChartPlacement_eq_placement {n m : ℕ} (e : Fin n ↪ Fin m) :
    retainedChartPlacement e = placement (nativeAnchoredBodyPlacement e) regularTagCount := by
  apply Function.Embedding.ext
  intro j
  rcases selector_body_clean_cover (n + 1) regularTagCount j with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [retainedChartPlacement_selector,placement_selectorWire]
  · rw [retainedChartPlacement_body,placement_bodyWire]
  · rw [retainedChartPlacement_clean,placement_cleanWire]

private theorem centralFlagBasis_place {n m : ℕ} (e : Fin n ↪ Fin m) :
    centralFlagBasis m 9 = Steane.embedCircuit (retainedChartPlacement e) (centralFlagBasis n 9) := by
  let wires (d : ℕ) : Fin 2 ↪ Fin (regularTagWidth d) := headPhaseWires (width (d + 1) (headTagTail 9))
  have hWires : (wires n).trans (retainedChartPlacement e) = wires m := by
    apply Function.Embedding.ext
    intro i
    let j : Fin regularTagCount := Fin.castLE (by decide : 2 ≤ regularTagCount) i
    have h (d : ℕ) : wires d i = selectorWire (d + 1) regularTagCount j := Fin.ext rfl
    change retainedChartPlacement e (wires n i) = wires m i
    rw [h n,h m,retainedChartPlacement_selector]
  change Steane.embedCircuit (wires m) headPhaseBasis =
    Steane.embedCircuit (retainedChartPlacement e) (Steane.embedCircuit (wires n) headPhaseBasis)
  rw [native_embedCircuit_trans,hWires]

/-- The actual extractor lifts gate by gate across the earlier source history. -/
theorem nativeMarkedExtraction_place {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (B : RoundStep n) (anchor : Fin 9) :
    nativeMarkedExtraction (placeSourceRound e B) anchor =
      Steane.embedCircuit (retainedChartPlacement e) (nativeMarkedExtraction B anchor) := by
  let f := retainedChartPlacement e
  have hHead : headedPauliDilation (placeSourceRound e B) anchor =
      Steane.embedCircuit f (headedPauliDilation B anchor) := by
    rw [show f = placement (nativeAnchoredBodyPlacement e) regularTagCount from retainedChartPlacement_eq_placement e]
    unfold headedPauliDilation
    rw [← uniformDilation_place]
    apply congrArg (uniformDilation regularTagCount)
    funext y
    exact compiledPauliWord_place B (placeSourceRound e B) anchor _ e (nativeAnchoredBodyPlacement e)
      (nativeAnchoredBodyPlacement_data e) (nativeAnchoredBodyPlacement_tag e)
      (placeSourceRound_pauliNormalWord e he B _) (placeSourceRound_pauliPhaseWord e he B anchor)
  have hData : (selectorWire (n + 1) regularTagCount).trans f = selectorWire (m + 1) regularTagCount :=
    Function.Embedding.ext (retainedChartPlacement_selector e)
  have hAnchor : Steane.embedCircuit (bodyWire (m + 1) regularTagCount) [[.x (packetWire m 1 0)]] =
      Steane.embedCircuit f (Steane.embedCircuit (bodyWire (n + 1) regularTagCount) [[.x (packetWire n 1 0)]]) := by
    change [[Instr.x (bodyWire (m + 1) regularTagCount (packetWire m 1 0))]] =
      [[Instr.x (retainedChartPlacement e (bodyWire (n + 1) regularTagCount (packetWire n 1 0)))]]
    rw [retainedChartPlacement_anchor]
  simp only [nativeMarkedExtraction,nativeDephasingReadoutWord_tag,native_embedCircuit_append,
    hHead,hAnchor,centralFlagBasis_place e,native_embedCircuit_trans,hData,f]

/-- The actual inverse extractor and original second response only act on
the current chart. Older retained registers may be entangled and arbitrary. -/
theorem nativeMarkedSecondLinear_place {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (B : RoundStep n) (anchor : Fin 9) (msg : Str) (raw : Qubits B.outW.length)
    (ψ : QState (regularTagWidth m)) (x : Qubits (regularTagWidth m)) :
    nativeMarkedSecondLinear (placeSourceRound e B) anchor msg
        (raw ∘ Fin.cast (placeSourceRound_report_length e B)) ψ x =
      nativeMarkedSecondLinear B anchor msg raw (fun y => ψ (Steane.replaceBits (retainedChartPlacement e) x y))
        (x ∘ retainedChartPlacement e) := by
  let R := placeSourceRound e B
  let f := retainedChartPlacement e
  let g := regularTagInputWire n
  let F := regularTagInputWire m
  let cast := Fin.cast (placeSourceRound_report_length e B)
  have hCore : g.trans f = e.trans F := Function.Embedding.ext (retainedChartPlacement_originalData e)
  have hWire (i : Fin R.outW.length) : F (R.outW.get i) = f (g (B.outW.get (cast i))) := by
    rw [retainedChartPlacement_originalData e]
    apply congrArg F
    change (B.outW.map e)[i.val]'(show i.val < (B.outW.map e).length from i.isLt) =
      e (B.outW[i.val]'(show i.val < B.outW.length from (cast i).isLt))
    exact List.getElem_map (f := e)
  have hRead : (∀ i : Fin R.outW.length, x (F (R.outW.get i)) = raw (cast i)) ↔
      ∀ j : Fin B.outW.length, (x ∘ f) (g (B.outW.get j)) = raw j := by
    simp only [hWire,Function.comp_apply]
    constructor
    · intro h j
      let i := Fin.cast (placeSourceRound_report_length e B).symm j
      exact (show cast i = j from Fin.ext rfl) ▸ h i
    · intro h i
      exact h (cast i)
  let word := inverseNativeCircuit (nativeMarkedExtraction B anchor) ++ Steane.embedCircuit g (B.nativeResponse msg)
  have hWord : inverseNativeCircuit (nativeMarkedExtraction R anchor) ++ Steane.embedCircuit F (R.nativeResponse msg) =
      Steane.embedCircuit f word := by
    simp only [R,word,nativeMarkedExtraction_place e he,inverseNativeCircuit_embed,
      placeSourceRound_nativeResponse e he,native_embedCircuit_append,native_embedCircuit_trans,hCore,f,g,F]
  simp only [nativeMarkedSecondLinear_apply,nativeChartResponse_apply]
  change (if ∀ i : Fin R.outW.length, x (F (R.outW.get i)) = raw (cast i) then
      runLayered (Steane.embedCircuit F (R.nativeResponse msg))
        (runLayered (inverseNativeCircuit (nativeMarkedExtraction R anchor)) ψ) x else 0) = _
  by_cases h : ∀ j : Fin B.outW.length, (x ∘ f) (g (B.outW.get j)) = raw j
  · rw [if_pos (hRead.mpr h),if_pos h]
    have hRun {d : ℕ} (a b : Layered d) (ξ : QState d) :
        runLayered (a ++ b) ξ = runLayered b (runLayered a ξ) := List.foldl_append ..
    calc
      _ = runLayered (inverseNativeCircuit (nativeMarkedExtraction R anchor) ++
          Steane.embedCircuit F (R.nativeResponse msg)) ψ x := (congrFun (hRun _ _ _) x).symm
      _ = runLayered (Steane.embedCircuit f word) ψ x := congrArg (fun c => runLayered c ψ x) hWord
      _ = runLayered word (fun y => ψ (Steane.replaceBits f x y)) (x ∘ f) :=
        Steane.runEmbedded_apply f word ψ x
      _ = _ := congrFun (hRun _ _ _) (x ∘ f)
  · rw [if_neg (fun hr => h (hRead.mp hr)),if_neg h]

theorem nativeSourceLiveCore_strictMono (n k : ℕ) : StrictMono (nativeSourceLiveCore n k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih =>
    have hWire (d : ℕ) : StrictMono (regularTagInputWire d) := by
      intro i j hij
      change regularTagCount + i.val < regularTagCount + j.val
      exact Nat.add_lt_add_left hij _
    exact (hWire _).comp ih

end QSampVerif.HNTest.NativeLabel
