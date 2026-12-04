import Theorems.Lem_QSampVerif_NativeSourceContinuationPlacement

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket
open scoped Classical Matrix

theorem retainedChartPlacement_cover {n m : ℕ} (e : Fin n ↪ Fin m)
    (j : Fin (regularTagWidth m)) : j ∈ Set.range (regularTagInputWire m) ∨ j ∈ Set.range (retainedChartPlacement e) := by
  rcases selector_body_clean_cover (m + 1) regularTagCount j with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact Or.inr ⟨_,retainedChartPlacement_selector e i⟩
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · exact Or.inr ⟨_,retainedChartPlacement_anchor e⟩
    · exact Or.inl ⟨k,rfl⟩
  · exact Or.inr ⟨_,retainedChartPlacement_clean e i⟩

theorem retainedChartPlacement_originalData_preimage {n m : ℕ} (e : Fin n ↪ Fin m)
    (j : Fin (regularTagWidth n)) :
    retainedChartPlacement e j ∈ Set.range (regularTagInputWire m) ↔ j ∈ Set.range (regularTagInputWire n) := by
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i ∈ Set.range e
    · obtain ⟨k,rfl⟩ := h
      exact ⟨k,(retainedChartPlacement e).injective ((retainedChartPlacement_originalData e k).trans hi)⟩
    · exact (retainedChartPlacement_off_originalData e i h ⟨j,hi.symm⟩).elim
  · rintro ⟨i,rfl⟩
    exact ⟨e i,(retainedChartPlacement_originalData e i).symm⟩

/-- Initializing a new extraction chart in the growing chronology
leaves its earlier body coordinates at the fixed spectator assignment. -/
theorem retainedChartPlacement_onRegister {n m : ℕ} (e : Fin n ↪ Fin m)
    (ψ : QState m) (x : Qubits (regularTagWidth m)) (y : Qubits (regularTagWidth n)) :
    Steane.onRegister (regularTagInputWire m) ψ (Steane.replaceBits (retainedChartPlacement e) x y) =
      Steane.onRegister (regularTagInputWire n) (fun v => ψ (Steane.replaceBits e (x ∘ regularTagInputWire m) v)) y := by
  let f := retainedChartPlacement e
  let F := regularTagInputWire m
  let g := regularTagInputWire n
  have hZero : Steane.outsideZero F (Steane.replaceBits f x y) ↔ Steane.outsideZero g y := by
    constructor
    · intro h j hj
      rw [← Steane.replaceBits_inside f x y j]
      exact h (f j) (fun hs => hj ((retainedChartPlacement_originalData_preimage e j).mp hs))
    · intro h j hj
      obtain ⟨k,rfl⟩ := (retainedChartPlacement_cover e j).resolve_left hj
      rw [Steane.replaceBits_inside]
      exact h k (fun hs => hj ((retainedChartPlacement_originalData_preimage e k).mpr hs))
  have hBody : Steane.replaceBits f x y ∘ F = Steane.replaceBits e (x ∘ F) (y ∘ g) := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj
      change Steane.replaceBits f x y (F (e k)) = Steane.replaceBits e (x ∘ F) (y ∘ g) (e k)
      rw [← retainedChartPlacement_originalData e k,Steane.replaceBits_inside,Steane.replaceBits_inside]
      rfl
    · exact (Steane.replaceBits_outside f x y (F j) (retainedChartPlacement_off_originalData e j hj)).trans
        (Steane.replaceBits_outside e (x ∘ F) (y ∘ g) j hj).symm
  simp only [Steane.onRegister,hBody,hZero,f,F,g]

/-- For both sides of an active diagnosis and for the inactive branch,
the signed source Kraus amplitude is local to the actual active chart. -/
theorem nativeMarkedSignedBranch_place {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (active good : Bool)
    (ψ : QState m) (x : Qubits (regularTagWidth m)) (y : Qubits (regularTagWidth n)) :
    let f := retainedChartPlacement e
    let φ : QState n := fun v => ψ (Steane.replaceBits e (x ∘ regularTagInputWire m) v)
    MarkedKeepLayout.signedBranch (placeSourceRound e B) anchor decoded active good ψ (Steane.replaceBits f x y) =
      MarkedKeepLayout.signedBranch B anchor decoded active good φ y := by
  intro f φ
  let large := placeSourceRound e B
  let ζ : QState (regularTagWidth m) := retainedSignedDataChart m (sourceSignedDilation large anchor *ᵥ ψ)
  let ξ : QState (regularTagWidth n) := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ)
  have hChart (z : Qubits (regularTagWidth n)) : ζ (Steane.replaceBits f x z) = ξ z := by
    let input := Steane.onRegister (regularTagInputWire m) ψ
    calc
      _ = runLayered (nativeMarkedExtraction large anchor) input (Steane.replaceBits f x z) :=
        (congrFun (nativeMarkedExtraction_apply large anchor ψ) (Steane.replaceBits f x z)).symm
      _ = runLayered (Steane.embedCircuit f (nativeMarkedExtraction B anchor)) input (Steane.replaceBits f x z) :=
        congrArg (fun c => runLayered c input (Steane.replaceBits f x z)) (nativeMarkedExtraction_place e he B anchor)
      _ = ξ z := nativeMarkedExtraction_fiber B anchor f input x φ (retainedChartPlacement_onRegister e ψ x) z
  have hProj := applySiteEffects_replaceFiber f (retainedDefectLayout n decoded.2).rotation
    (retainedDefectLayout m decoded.2).rotation (fun j => retainedChartPlacement_selector e _) (retainedChartPlacement_selector e 0)
    decoded.1 decoded.2 ζ (List.finRange 9) x y
  have hφ : (fun z => ζ (Steane.replaceBits f x z)) = ξ := funext hChart
  rw [hφ] at hProj
  have hWire : f (retainedDefectWire n) = retainedDefectWire m := retainedChartPlacement_clean e 1
  have hRead : Steane.replaceBits f x y (retainedDefectWire m) = y (retainedDefectWire n) := by
    rw [← hWire,Steane.replaceBits_inside]
  change (if Steane.replaceBits f x y (retainedDefectWire m) then 0 else if active then
      (if good then applySiteEffects (retainedDefectLayout m decoded.2).rotation decoded.1 decoded.2 ζ (List.finRange 9)
        else ζ - applySiteEffects (retainedDefectLayout m decoded.2).rotation decoded.1 decoded.2 ζ (List.finRange 9))
        (Steane.replaceBits f x y) else if good then 0 else ζ (Steane.replaceBits f x y)) = _
  cases active <;> cases good <;>
    simp only [Bool.false_eq_true,if_false,if_true,Pi.sub_apply,hRead,hChart,hProj,
      MarkedKeepLayout.signedBranch,ξ]

theorem nativeMarkedRoundBranch_eq_second {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (msg : Str)
    (label : Qubits 9) (raw : Qubits B.outW.length) (ψ : QState n) :
    nativeMarkedRoundBranch B anchor decoded active good t msg label raw ψ =
      nativeMarkedSecondLinear B anchor msg raw (resetMarkedReport (n := n) label
        (runLayered (t.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good ψ))) := by
  rw [nativeMarkedSecondLinear_apply]
  rfl

/-- The selected marked branch immediately after inverse extraction and
before its reserved original second reply. -/
noncomputable def nativeMarkedReentryBranch {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting)
    (label : Qubits 9) (ψ : QState n) : QState (regularTagWidth n) :=
  runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
    (resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good ψ)))

theorem nativeMarkedReentryBranch_zero {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (label : Qubits 9) :
    nativeMarkedReentryBranch B anchor decoded active good t label (0 : QState n) = 0 := by
  have hReport : resetMarkedReport label (0 : QState (regularTagWidth n)) = 0 := by
    funext z
    simp [resetMarkedReport,reportSlice]
  have hRun : runLayered (t.word n) (0 : QState (regularTagWidth n)) = 0 := Steane.runLayered_zero _
  rw [nativeMarkedReentryBranch,MarkedKeepLayout.signedBranch_zero,hRun,hReport]
  exact Steane.runLayered_zero _

theorem nativeMarkedRoundBranch_eq_reply {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (message : Str)
    (label : Qubits 9) (raw : Qubits B.outW.length) (ψ : QState n) :
    nativeMarkedRoundBranch B anchor decoded active good t message label raw ψ =
      nativeChartResponse (regularTagInputWire n) B message
        (nativeMarkedReentryBranch B anchor decoded active good t label ψ) raw := rfl

/-- The reentered branch at the current attempt has identical amplitudes
when it is placed in any strictly ordered earlier live history. -/
theorem nativeMarkedReentryBranch_place {n m : ℕ} (core : Fin n ↪ Fin m) (hCore : StrictMono core)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (active good : Bool)
    (t : MarkedContinuationSetting) (label : Qubits 9) (ψ : QState m) (x : Qubits (regularTagWidth m)) :
    let φ : QState n := fun v => ψ (Steane.replaceBits core (x ∘ regularTagInputWire m) v)
    nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded active good t label ψ x =
      nativeMarkedReentryBranch B anchor decoded active good t label φ (x ∘ retainedChartPlacement core) := by
  intro φ
  let e := retainedChartPlacement core
  let A := MarkedKeepLayout.signedBranch (placeSourceRound core B) anchor decoded active good ψ
  let D := MarkedKeepLayout.signedBranch B anchor decoded active good φ
  have hBranch : (fun y => A (Steane.replaceBits e x y)) = D :=
    funext (nativeMarkedSignedBranch_place core hCore B anchor decoded active good ψ x)
  have hReport : (fun y => resetMarkedReport label (runLayered (t.word m) A) (Steane.replaceBits e x y)) =
      resetMarkedReport label (runLayered (t.word n) D) :=
    (markedContinuationReport_fiber core t label A x).trans (congrArg (fun p => resetMarkedReport label (runLayered (t.word n) p)) hBranch)
  have hWord : inverseNativeCircuit (nativeMarkedExtraction (placeSourceRound core B) anchor) =
      Steane.embedCircuit e (inverseNativeCircuit (nativeMarkedExtraction B anchor)) := by
    rw [nativeMarkedExtraction_place core hCore B anchor,inverseNativeCircuit_embed]
  calc
    _ = runLayered (Steane.embedCircuit e (inverseNativeCircuit (nativeMarkedExtraction B anchor)))
        (resetMarkedReport label (runLayered (t.word m) A)) x :=
      congrArg (fun c => runLayered c (resetMarkedReport label (runLayered (t.word m) A)) x) hWord
    _ = runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun y => resetMarkedReport label (runLayered (t.word m) A) (Steane.replaceBits e x y)) (x ∘ e) :=
      Steane.runEmbedded_apply e _ _ x
    _ = _ := congrArg (fun p => runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor)) p (x ∘ e)) hReport

end QSampVerif.HNTest.NativeLabel
