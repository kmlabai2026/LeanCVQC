import Theorems.Lem_QSampVerif_NativeSourceLowPathResampling
import Theorems.Lem_QSampVerif_NativeSourceLowPathOrientation

set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 4700000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- On the same fixed raw path, replacing checked pristine labels
replays both physical source endpoints and the paired signed density
on the original retained and trailing work. The signed density is
resolved by copied orientation at the original Bell cut. -/
theorem withFreshLabels_coreDensities (p : NativeSourceLowFixedPath P S κ L windows family)
    {r : ℕ} [NeZero r] (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
    (hBefore : ∀ i : Fin windows.before.length, ∀ j ∈ (windows.before.get i).1, p.request j = request j)
    (hAfter : ∀ j ∈ windows.after, p.request j = request j)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hMark : ∀ i : Fin (r*r), (family (Fin.cast hLen.symm i)).isSome = true ↔ (rspTagVertexOrder r).symm i ∈ marks)
    (hMarkedRequest : ∀ i : Fin windows.before.length, (family i).isSome = true →
      p.request (windows.before.get i).2 = request (windows.before.get i).2) :
    let X := p.orientationHistory hLen hKeep input hInput false
    let q := p.withFreshLabels request fresh
    let T := cast (congrArg (Density P.n) hLen) p.trailing.2
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let right (i : Fin (r*r)) := (p.retained (Fin.cast hLen.symm i) true).marked
    let X₂ : NativeSourceOrientationHistory S κ L P.n r I := {X with defect := right}
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    (∀ i : Fin (r*r), let j := Fin.cast hLen.symm i
      family j = none → ∀ k, (sourceRequestAxes (request (windows.before.get j).2) k,
        nativeSourceLowActiveKeptLabel (family j) (q.raw j).2 k) = X.labels marks a ((rspTagVertexOrder r).symm i) k) →
    q.positiveCore input false = X.coreDensity marks a T ∧
    q.positiveCore input true = X₂.coreDensity marks a T ∧
    q.signedCore input = ∑ s : Fin (r*r) → Bool, W •
      ({X with copied := s} : NativeSourceOrientationHistory S κ L P.n r I).signedCoreDensity marks a right T := by
  intro X q T I right X₂ W hPristine
  have hIdeal (i : Fin (r*r)) (hNone : family (Fin.cast hLen.symm i) = none) (b : Bool) :
      (q.retained (Fin.cast hLen.symm i) b).ideal = (X.calls i).withLabels (X.labels marks a ((rspTagVertexOrder r).symm i)) := by
    let j := Fin.cast hLen.symm i
    have h := p.withFreshLabels_retained_ideal request fresh j b (hBefore j) hNone
    have hRead := p.withFreshLabels_raw_label request fresh j hNone
    have hLabels (k : Fin 9) : (sourceRequestAxes (request (windows.before.get j).2) k,
        (cast (congrArg NativeSourceLowFreshLabel hNone) (fresh j) : Qubits 9) k) =
      X.labels marks a ((rspTagVertexOrder r).symm i) k := by
      rw [← hRead]
      exact hPristine i hNone k
    have hEq := congrArg (NativeSourceFixedIdealCall.withLabels (p.retained j b).ideal) (funext hLabels)
    have hBoth : (p.retained j b).ideal = X.calls i := by
      cases b
      · rfl
      · exact p.retained_ideal_side j
    exact h.trans (hEq.trans (congrArg (fun J => J.withLabels (X.labels marks a ((rspTagVertexOrder r).symm i))) hBoth))
  have hLeft (i : Fin (r*r)) (hi : (family (Fin.cast hLen.symm i)).isSome = true) :
      (q.retained (Fin.cast hLen.symm i) false).marked = X.defect i :=
    p.withFreshLabels_retained_marked request fresh (Fin.cast hLen.symm i) false (hBefore _) (hMarkedRequest _ hi) hi
  have hRight (i : Fin (r*r)) (hi : (family (Fin.cast hLen.symm i)).isSome = true) :
      (q.retained (Fin.cast hLen.symm i) true).marked = right i :=
    p.withFreshLabels_retained_marked request fresh (Fin.cast hLen.symm i) true (hBefore _) (hMarkedRequest _ hi) hi
  have hSteps := q.orientationSteps_of_retainedOperators hLen X marks a right hMark hIdeal hLeft hRight
  have hT : cast (congrArg (Density P.n) hLen) q.trailing.2 = T :=
    congrArg (cast (congrArg (Density P.n) hLen)) (p.withFreshLabels_trailing request fresh hAfter).symm
  have hP := q.positiveCore_eq_orientation hLen X marks a false (fun i => (hSteps i).1)
  have hQ := q.positiveCore_eq_orientationDefect hLen X marks a true right (fun i => (hSteps i).2.1)
  have hS := q.signedCore_eq_orientation_sum hLen X marks a right (fun i => (hSteps i).2.2)
  dsimp only at hP hQ hS
  rw [hT] at hP hQ hS
  exact ⟨hP,hQ,hS⟩

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
