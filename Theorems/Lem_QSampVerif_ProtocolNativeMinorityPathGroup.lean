import Theorems.Lem_QSampVerif_ProtocolNativeClosedMinorityGroup
import Theorems.Lem_QSampVerif_NativeSourcePristineLowGroups

set_option autoImplicit false
set_option maxRecDepth 11600
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- A complete fixed low-source path supplies the actual protected
openings for the relative Bell estimate at the original clock. -/
theorem NativeSourceLowFixedPath.openedRows_atKeptWindows
    {P : Prover} {S : QFHEScheme} {κ L K N : ℕ} {pick : ℕ → Bool}
    {family : Fin (rspSourceKeepWindows pick K N).before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L (rspSourceKeepWindows pick K N) family)
    (hPrepares : sourceRequestPrepares p.request = pick) :
    ∃ rows : List (NativeSourceOpenedRow S κ L),
      rows.map NativeSourceOpenedRow.clock = List.range N ∧
      rows.map NativeSourceOpenedRow.record = p.trailing.1 ∧ (∀ row ∈ rows, row.valid p.decode p.request) := by
  let windows := rspSourceKeepWindows pick K N
  have hPrepared (i : Fin windows.before.length) : sourceRequestPrepares p.request (windows.before.get i).2 = true := by
    rw [hPrepares]
    have hAt : (windows.before.get i).2 ∈ rspKeptIndices pick K N := by
      rw [← (rspSourceKeepWindows_spec pick K N).1]
      exact List.mem_map.mpr ⟨windows.before.get i,List.get_mem _ _,rfl⟩
    exact (List.mem_filter.mp (List.mem_of_mem_take hAt)).2
  obtain ⟨rows,hClock,hRecord,hValid,_⟩ := p.openedRows hPrepared
  exact ⟨rows,hClock.trans (rspSourceKeepWindows_spec pick K N).2,hRecord,hValid⟩

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

private abbrev EndDensity (n r : ℕ) := Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ

/-- Sum the admitted original small-minority paths before choosing a
terminal observable. Each row retains the orientation and checked labels. -/
noncomputable def NativeSourceLowFixedPath.smallOrientationFold
    {P : Prover} {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (t : ℝ) {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (f : (Fin (r*r) → Bool) → (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) →
      RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → B) : B :=
  let T := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hLen)
    p.trailing.2
  let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
  let X := p.orientationHistory hLen hKeep input hInput false
  let right (i : Fin (r*r)) := (p.retained (Fin.cast hLen.symm i) true).marked
  let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
  let Xs (s : Fin (r*r) → Bool) : NativeSourceOrientationHistory S κ L P.n r I := {X with copied := s}
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
  ∑ s ∈ Finset.univ.filter (fun s => (tagMinority marks ((Xs s).orientation marks) : ℝ) < t),
    W • ∑ a : A, f s a (X.log.withCheckedTags r marks a) ((Xs s).signedCoreDensity marks a right T)

/-- The original signed Bell payoff on a fixed raw background, split by
the recorded orientations outside the marked sites. Both terms sum the
same independent checked labels through the same terminal effect. -/
noncomputable def NativeSourceLowFixedPath.checkedOrientationPayoffs
    {P : Prover} {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (t : ℝ) (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ × ℝ :=
  let T := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hLen)
    p.trailing.2
  let X := p.orientationHistory hLen hKeep input hInput false
  let right (i : Fin (r*r)) := (p.retained (Fin.cast hLen.symm i) true).marked
  let E (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) := effect (X.log.withCheckedTags r marks a)
  (X.groupedMinorityMass marks t right T E,
    p.smallOrientationFold hLen hKeep input hInput marks t (fun _ _ log ρ => (effect log * ρ).trace.re))

theorem NativeSourceLowFixedPath.smallOrientationFold_map
    {P : Prover} {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (t : ℝ) {B D : Type*}
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid D] [Module ℝ D]
    (f : (Fin (r*r) → Bool) → (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) →
      RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → B) (g : B →ₗ[ℝ] D) :
    g (p.smallOrientationFold hLen hKeep input hInput marks t f) =
      p.smallOrientationFold hLen hKeep input hInput marks t (fun s a log ρ => g (f s a log ρ)) := by
  simp only [NativeSourceLowFixedPath.smallOrientationFold, map_sum, map_smul]

/-- A Bell split on a fixed raw background reads the exact source
densities from each resampled original path. The geometric-mean
comparison retains the two original score-weighted endpoints. -/
theorem NativeSourceOrientationHistory.groupedMinorityMass_readPaths
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (t : ℝ)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : EndDensity n r) (effect : RSPAttemptLog → Matrix (Qubits n) (Qubits n) ℂ)
    (C₀ d K : ℕ) :
    let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let E (a : A) := effect (X.log.withCheckedTags r marks a)
    let pass (a : A) := if rspAttemptChecks C₀ d K (X.log.withCheckedTags r marks a)
      then (1 : Matrix (Qubits n) (Qubits n) ℂ) else 0
    let X₂ : NativeSourceOrientationHistory S κ L n r I := {X with defect := right}
    let Xs (s : Fin (r*r) → Bool) : NativeSourceOrientationHistory S κ L n r I := {X with copied := s}
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    let high := X.groupedMinorityMass marks t right trailing E
    let low := ∑ s ∈ Finset.univ.filter (fun s => (tagMinority marks ((Xs s).orientation marks) : ℝ) < t),
      W * ∑ a : A, (E a * (Xs s).signedCoreDensity marks a right trailing).trace.re
    |high| ≤ loss * Real.sqrt (∑ a : A, (pass a * X.coreDensity marks a trailing).trace.re) *
      Real.sqrt (∑ a : A, (pass a * X₂.coreDensity marks a trailing).trace.re) →
    ∀ (log : A → RSPAttemptLog) (leftDensity rightDensity signed : A → Matrix (Qubits n) (Qubits n) ℂ),
    (∀ a, log a = X.log.withCheckedTags r marks a) →
    (∀ a, leftDensity a = X.coreDensity marks a trailing) →
    (∀ a, rightDensity a = X₂.coreDensity marks a trailing) →
    (∀ a, signed a = ∑ s : Fin (r*r) → Bool, W • (Xs s).signedCoreDensity marks a right trailing) →
    let read (a : A) := if rspAttemptChecks C₀ d K (log a) then (1 : Matrix (Qubits n) (Qubits n) ℂ) else 0
    let l := ∑ a : A, (read a * leftDensity a).trace.re
    let r := ∑ a : A, (read a * rightDensity a).trace.re
    (∑ a : A, (effect (log a) * signed a).trace.re) = high+low ∧
      0 ≤ l ∧ 0 ≤ r ∧ |high| ≤ loss * Real.sqrt l * Real.sqrt r := by
  intro A E pass X₂ Xs W loss high low hBound log leftDensity rightDensity signed hLog hLeft hRight hSigned
    read leftMass rightMass
  have hPass (a : A) : read a = pass a :=
    congrArg (fun h => if rspAttemptChecks C₀ d K h then (1 : Matrix (Qubits n) (Qubits n) ℂ) else 0) (hLog a)
  have hPassPos (a : A) : (pass a).PosSemidef := by
    unfold pass
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  have hL : leftMass = ∑ a : A, (pass a * X.coreDensity marks a trailing).trace.re :=
    Finset.sum_congr rfl fun a _ => by rw [hPass,hLeft]
  have hR : rightMass = ∑ a : A, (pass a * X₂.coreDensity marks a trailing).trace.re :=
    Finset.sum_congr rfl fun a _ => by rw [hPass,hRight]
  have hSplit := X.groupedMinorityMass_partition marks t right trailing E signed hSigned
  have hEffect : (∑ a : A, (effect (log a) * signed a).trace.re) =
      ∑ a : A, (E a * signed a).trace.re :=
    Finset.sum_congr rfl fun a _ => congrArg (fun h => (effect h * signed a).trace.re) (hLog a)
  refine ⟨hEffect.trans hSplit, ?_, ?_, ?_⟩
  · rw [hL]
    exact Finset.sum_nonneg fun a _ => X.coreDensity_effect_nonneg marks a trailing (pass a) (hPassPos a)
  · rw [hR]
    exact Finset.sum_nonneg fun a _ => X₂.coreDensity_effect_nonneg marks a trailing (pass a) (hPassPos a)
  · rwa [hL,hR]

end QSampVerif.HNTest.NativeLabel
