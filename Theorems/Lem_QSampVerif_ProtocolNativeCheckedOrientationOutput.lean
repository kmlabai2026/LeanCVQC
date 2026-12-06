import Theorems.Lem_QSampVerif_ProtocolNativeMinorityPathGroup
import Theorems.Lem_QSampVerif_ProtocolNativeGroupedReadout
import Theorems.Lem_QSampVerif_NativeSourcePristineLowParts

set_option autoImplicit false
set_option maxRecDepth 10900
set_option maxHeartbeats 4100000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeFixedTranscript NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The small-minority source payoff is the weighted evaluation of
one signed output through the literal original verifier. Each output
coordinate applies the actual accepting effect to the same raw
orientation terms, using a single-word test. -/
theorem protocolNativeCheckedOrientationOutput_weighted
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (t : ℝ)
    {O : Type*} [Fintype O] [DecidableEq O] (p : RSPPublicSetup) (V : ClassicalVerifier) (x later : Str)
    (decode : Str → Option O) (weight : O → ℝ) :
    let E (w : O → ℝ) := protocolGroupedSourceEffect S p V x P decode w later
    let read (w : O → ℝ) := (path.checkedOrientationPayoffs hLen hKeep input hInput marks t (E w)).2
    read weight = ∑ o : O, weight o * read (fun i => if i = o then 1 else 0) := by
  intro E read
  let T := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hLen)
    path.trailing.2
  let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
  let X := path.orientationHistory hLen hKeep input hInput false
  let right (i : Fin (r*r)) := (path.retained (Fin.cast hLen.symm i) true).marked
  let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
  let Xs (s : Fin (r*r) → Bool) : NativeSourceOrientationHistory S κ L P.n r I := {X with copied := s}
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
  let U := Finset.univ.filter (fun s => (tagMinority marks ((Xs s).orientation marks) : ℝ) < t)
  let value (w : O → ℝ) (s : Fin (r*r) → Bool) (a : A) :=
    (E w (X.log.withCheckedTags r marks a) * (Xs s).signedCoreDensity marks a right T).trace.re
  let indicator (o : O) (i : O) : ℝ := if i = o then 1 else 0
  have hRead (w : O → ℝ) : read w = ∑ s ∈ U, W * ∑ a : A, value w s a := rfl
  have hPoint (s : Fin (r*r) → Bool) (a : A) : value weight s a =
      ∑ o : O, weight o * value (indicator o) s a := by
    have h := protocolGroupedSourceEffect_weighted_trace S p V x P decode later (X.log.withCheckedTags r marks a)
      weight ((Xs s).signedCoreDensity marks a right T)
    have he := congrArg Complex.re h
    simpa only [Complex.re_sum,Complex.re_ofReal_mul,E,value,indicator] using he
  change read weight = ∑ o : O, weight o * read (indicator o)
  simp only [hRead,hPoint]
  have hTurn (s : Fin (r*r) → Bool) : (∑ a : A, ∑ o : O, weight o * value (indicator o) s a) =
      ∑ o : O, weight o * ∑ a : A, value (indicator o) s a := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  simp only [hTurn,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The complete exact-tag small-minority average is the weighted
evaluation of its common finite output on literal accepted words. -/
theorem protocolNativePristineLowParts_weighted {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (sourceDecode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (t : ℝ)
    {O : Type*} [Fintype O] [DecidableEq O] (p : RSPPublicSetup) (V : ClassicalVerifier) (x later : Str)
    (decode : Str → Option O) (weight : O → ℝ) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let count := windows.before.length
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin count → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let E (w : O → ℝ) := protocolGroupedSourceEffect S p V x P decode w later
    let read (w : O → ℝ) := (nativeSourcePristineLowParts P S κ L pick reference marks hLen sourceDecode anchor
      request hRequest input hInput t (E w) family hMarked initial).2
    read weight = ∑ o : O, weight o * read (fun i => if i = o then 1 else 0) := by
  intro windows count order family hMarked initial E read
  simp only [read,nativeSourcePristineLowParts,nativeSourcePristineLowFold,E,smul_eq_mul]
  simp only [protocolNativeCheckedOrientationOutput_weighted (weight := weight),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro f _
  ring

end QSampVerif.HNTest.NativeMeasurement
