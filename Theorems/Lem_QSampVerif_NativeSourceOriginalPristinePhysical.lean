import Theorems.Lem_QSampVerif_NativeSourceOriginalPristineAssignment
import Theorems.Lem_QSampVerif_NativeSourceLowPristinePathDensity

set_option autoImplicit false
set_option maxRecDepth 11400
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- The exact inverse pristine sampling chart simultaneously
reconstructs the literal verifier log, both positive source inputs,
and the signed orientation expansion on the same original raw path. -/
theorem nativeSourceOriginalPristineAssignment_densities
    {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode) (hK : modes.length = r*r)
    (fixed : Fin N → NativeSourceSetupWithoutTags bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (pick : ℕ → Bool) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (marks : Finset (RSPTagVertex r)) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let tag := nativeSourceExactTagTicketSplit e
    ∀ (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMark : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (p : NativeSourceLowFixedPath P S κ L windows family) (base : NativeSourcePristineChoice r marks)
      (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let inv := nativeSourcePristineLabelEquiv r marks
    let z := inv.symm ((a,(inv base).1.2),(inv base).2)
    let coins (s : NativeSourcePristineChoice r marks) := rspSourceSectionCoins
      (nativeSourceSetupFromTagAxes bits N fixed (tag.symm ((fun v => (s v).1),outside))) cipher
    let request (s : NativeSourcePristineChoice r marks) := rspIndexedRequest C₀ d modes (coins s)
    let fresh := (nativeSourceLowFreshLabelsPristineOfOrder marks order family hMark).symm (fun v => (z v).2)
    let q := p.withFreshLabels (request z) fresh
    rspIndexedChoice C₀ modes.length d (coins base) = pick → p.request = request base →
    (∀ v : NativeSourcePristineSite r marks, nativeSourceLowActiveKeptLabel (family (order v.val)) (p.raw (order v.val)).2 = (base v).2) →
    ∀ (hKeep : r*r ≤ (p.log (r*r)).retained.length) (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input),
    let X := p.orientationHistory hLen hKeep input hInput false
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let T := cast (congrArg (Density P.n) hLen) p.trailing.2
    let right (i : Fin (r*r)) := (p.retained (Fin.cast hLen.symm i) true).marked
    let X₂ : NativeSourceOrientationHistory S κ L P.n r I := {X with defect := right}
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    q.log (r*r) = X.log.withCheckedTags r marks a ∧
    q.positiveCore input false = X.coreDensity marks a T ∧
    q.positiveCore input true = X₂.coreDensity marks a T ∧
    q.signedCore input = ∑ s : Fin (r*r) → Bool, W •
      ({X with copied := s} : NativeSourceOrientationHistory S κ L P.n r I).signedCoreDensity marks a right T := by
  intro windows order e tag outside family hMark p base a inv z coins request fresh q hPick hP hBaseBits hKeep input hInput
    X I T right X₂ W
  obtain ⟨hLog,hBefore,hAfter,hMarked,hLabels⟩ := nativeSourceOriginalPristineAssignment P C₀ d modes hK fixed cipher
    pick hLen marks outside family hMark p base a hPick hP hBaseBits X rfl
  have hMark' (i : Fin (r*r)) :
      (family (Fin.cast hLen.symm i)).isSome = true ↔ (rspTagVertexOrder r).symm i ∈ marks :=
    hMark (Fin.cast hLen.symm i)
  have hPristine (i : Fin (r*r)) (hi : family (Fin.cast hLen.symm i) = none) (j : Fin 9) :
      (sourceRequestAxes (request z (windows.before.get (Fin.cast hLen.symm i)).2) j,
        nativeSourceLowActiveKeptLabel (family (Fin.cast hLen.symm i)) (q.raw (Fin.cast hLen.symm i)).2 j) =
      X.labels marks a ((rspTagVertexOrder r).symm i) j := by
    let v := (rspTagVertexOrder r).symm i
    have hv : v ∉ marks := by
      intro hm
      have he := (hMark' i).mpr hm
      rw [hi] at he
      contradiction
    have hAt : order v = Fin.cast hLen.symm i := by
      change Fin.cast hLen.symm ((rspTagVertexOrder r) ((rspTagVertexOrder r).symm i)) = _
      rw [Equiv.apply_symm_apply]
    have h := hLabels ⟨v,hv⟩ j
    change (sourceRequestAxes (request z (windows.before.get (order v)).2) j,
      nativeSourceLowActiveKeptLabel (family (order v)) (q.raw (order v)).2 j) = _ at h
    rw [hAt] at h
    exact h
  have hD := p.withFreshLabels_coreDensities hLen hKeep input hInput (request z) fresh hBefore hAfter marks a hMark' hMarked hPristine
  exact ⟨hLog,hD⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
