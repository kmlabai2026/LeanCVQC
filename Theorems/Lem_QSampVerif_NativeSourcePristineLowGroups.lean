import Theorems.Lem_QSampVerif_NativeSourceOriginalPristinePhysical
import Theorems.Lem_QSampVerif_NativeSourcePristineLowAverage

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- At a fixed cell of the exact original low-source average, all
checked assignments share one physical orientation history. This
identifies the actual raw sample from each cell of the finite split. -/
theorem nativeSourcePristineLow_group
    {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode) (hK : modes.length = r*r)
    (setup : Fin N → NativeSourceSetupWithoutTags bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (pick : ℕ → Bool) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (marks : Finset (RSPTagVertex r)) (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9) (reference : Question 9)
    (hPick : rspIndexedChoice C₀ modes.length d
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N setup (fun _ _ => Z)) cipher) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let count := windows.before.length
    let order := nativeSourcePristineRetainedOrder pick hLen
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let tag := nativeSourceExactTagTicketSplit e
    let chart := nativeSourcePristineLabelEquiv r marks
    let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    ∀ (family : Fin count → Option SourceDefectFamily)
      (hMark : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin count, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P count j false) (nativeOriginalSourceStep P count j true)) windows.after)
      (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (comp : NativeSourcePristineSite r marks → Bool)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool) (initial : A)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input),
    let privateLabels (a : A) := chart.symm ((a,unchecked),comp)
    let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order family hMark
    let labels (a : A) := pristine.symm (fun v => (privateLabels a v).2)
    let tickets (a : A) := tag.symm ((fun v => (privateLabels a v).1),outside)
    let coins (a : A) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N setup (tickets a)) cipher
    let path (a : A) : NativeSourceLowFixedPath P S κ L windows family :=
      ⟨rspIndexedRequest C₀ d modes (coins a),decode,anchor,reference,
        (nativeSourceLowWindowLabelsSplit P S κ L windows reference family).symm (raw,labels a),tail⟩
    let p := path initial
    let T := cast (congrArg (Density P.n) hLen) p.trailing.2
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (first i.val)
    let right (i : Fin (r*r)) := (p.retained (Fin.cast hLen.symm i) true).marked
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    ∃ H : r*r ≤ (p.log (r*r)).retained.length,
    let X := p.orientationHistory hLen H input hInput false
    let X₂ : NativeSourceOrientationHistory S κ L P.n r I := {X with defect := right}
    ∀ a : A, let q := path a
      q.log (r*r) = X.log.withCheckedTags r marks a ∧
      q.positiveCore input false = X.coreDensity marks a T ∧
      q.positiveCore input true = X₂.coreDensity marks a T ∧
      q.signedCore input = ∑ s : Fin (r*r) → Bool, W •
        ({X with copied := s} : NativeSourceOrientationHistory S κ L P.n r I).signedCoreDensity marks a right T := by
  intro windows count order first next e tag chart A family hMark raw tail outside comp unchecked initial input hInput
    privateLabels pristine labels tickets coins path p T I right W
  let split := nativeSourceLowWindowLabelsSplit P S κ L windows reference family
  have hInitial : rspIndexedChoice C₀ modes.length d (coins initial) = pick :=
    (nativeSourceOriginalTagSetup_controls setup (tickets initial) (fun _ _ => Z) cipher C₀ d modes).1.trans hPick
  have hClock : windows.flatten = List.range N := (rspSourceKeepWindows_spec pick (r*r) N).2
  have hRetained : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
    change windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (rspIndexedRequest C₀ d modes (coins initial))) (r*r) N
    rw [nativeSourceIndexedRequest_prepares,hInitial]
    exact (rspSourceKeepWindows_spec pick (r*r) N).1
  have hpLength := (p.retained_length (r*r) N hClock hRetained).trans hLen
  refine ⟨hpLength.ge,?_⟩
  intro X X₂ a q
  have hReplay (b : A) : p.withFreshLabels (path b).request (labels b) = path b := by
    have hRaw := split.apply_symm_apply (raw,labels initial)
    let make word : NativeSourceLowFixedPath P S κ L windows family :=
      ⟨(path b).request,decode,anchor,reference,word,tail⟩
    exact congrArg make (congrArg (fun z => split.symm (z.1,labels b)) hRaw)
  have hBase (v : NativeSourcePristineSite r marks) :
      nativeSourceLowActiveKeptLabel (family (order v.val)) (p.raw (order v.val)).2 = (privateLabels initial v).2 := by
    have hNone : family (order v.val) = none := by
      cases he : family (order v.val) with
      | none => rfl
      | some f =>
        have hSome : (family (order v.val)).isSome = true := by rw [he]; rfl
        exact False.elim (v.property (by simpa only [Equiv.symm_apply_apply] using
          ((hMark (order v.val)).mp hSome)))
    have hAct := p.withFreshLabels_raw_label (path initial).request (labels initial) (order v.val) hNone
    rw [hReplay initial] at hAct
    exact hAct.trans (nativeSourceLowFreshLabelsPristineOfOrder_fill marks order family hMark (fun v => (privateLabels initial v).2) v hNone)
  have h := nativeSourceOriginalPristineAssignment_densities P C₀ d modes hK setup cipher pick hLen marks outside
    family hMark p (privateLabels initial) a hInitial rfl hBase hpLength.ge input hInput
  unfold privateLabels at h
  rw [chart.apply_symm_apply] at h
  have hNow : p.withFreshLabels (path a).request (labels a) = q := hReplay a
  rw [hNow] at h
  exact h

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
