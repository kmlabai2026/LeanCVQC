import Theorems.Lem_QSampVerif_ProtocolNativeMinorityPathGroup

set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Sum the original exact private-tag chart while retaining each raw
path together with the proof that all kept source sites are present. -/
noncomputable def nativeSourcePristineLowFold {r N : ℕ} [NeZero r]
    {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let count := windows.before.length
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin count → Option SourceDefectFamily)
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks),
    (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) →
    (∀ p : NativeSourceLowFixedPath P S κ L windows family, r*r ≤ (p.log (r*r)).retained.length → B) → B := by
  intro windows count order family hMarked initial f
  let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
  let chart := nativeSourcePristineLabelEquiv r marks
  let tickets := nativeSourceExactTagTicketSplit e
  let split := nativeSourceLowWindowLabelsSplit P S κ L windows reference family
  let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order family hMarked
  let Background (i : Fin count) := NativeSourceLowWindowBackgroundRaw P S κ L i.val
    (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
    reference (windows.before.get i).1 (family i)
  let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P count j false) (nativeOriginalSourceStep P count j true)) windows.after
  let Cell := (∀ i, Background i) × ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis) ×
    (NativeSourcePristineSite r marks → Bool) × (NativeSourcePristineUncheckedPort r marks → Axis × Bool) × Tail
  let cells : Finset Cell := (Finset.univ : Finset (∀ i, Background i)).product
    ((Finset.univ : Finset ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)).product
      ((Finset.univ : Finset (NativeSourcePristineSite r marks → Bool)).product
        ((Finset.univ : Finset (NativeSourcePristineUncheckedPort r marks → Axis × Bool)).product
          (Finset.univ : Finset Tail))))
  let axes (cell : Cell) :=
    let z := chart.symm ((initial,cell.2.2.2.1),cell.2.2.1)
    tickets.symm ((fun v => (z v).1),cell.2.1)
  let path (cell : Cell) : NativeSourceLowFixedPath P S κ L windows family :=
    let z := chart.symm ((initial,cell.2.2.2.1),cell.2.2.1)
    ⟨request (axes cell),decode,anchor,reference,
      split.symm (cell.1,pristine.symm (fun v => (z v).2)),cell.2.2.2.2⟩
  have hKeep (cell : Cell) : r*r ≤ ((path cell).log (r*r)).retained.length := by
    have hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (path cell).request) (r*r) N := by
      change windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (request (axes cell))) (r*r) N
      rw [hRequest]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    exact (((path cell).retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hWindows).trans hLen).ge
  let coeff := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
  exact ∑ cell ∈ cells, coeff • f (path cell) (hKeep cell)

/-- The two signed orientation contributions on the original exact
private tag law use the same physical chart. -/
noncomputable def nativeSourcePristineLowParts {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (t : ℝ)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let count := windows.before.length
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin count → Option SourceDefectFamily)
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks),
    (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) → ℝ × ℝ :=
  fun family hMarked initial =>
    let fold := nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest
      family hMarked initial
    (fold fun p hKeep => (p.checkedOrientationPayoffs hLen hKeep input hInput marks t effect).1,
     fold fun p hKeep => (p.checkedOrientationPayoffs hLen hKeep input hInput marks t effect).2)

theorem nativeSourcePristineLowFold_map {r N : ℕ} [NeZero r] {B D : Type*}
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid D] [Module ℝ D]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (f : ∀ p : NativeSourceLowFixedPath P S κ L windows family, r*r ≤ (p.log (r*r)).retained.length → B)
      (g : B →ₗ[ℝ] D),
    g (nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked initial f) =
      nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked initial
        (fun p hKeep => g (f p hKeep)) := by
  intros
  simp only [nativeSourcePristineLowFold, map_sum, map_smul]

/-- The real canonical payoff is the real part of the same sum taken
over the complete complex signed source terms. -/
theorem nativeSourcePristineLowParts_re {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (t : ℝ)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    (nativeSourcePristineLowParts P S κ L pick reference marks hLen decode anchor request hRequest input hInput t effect
      family hMarked initial).2 =
    (nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked initial
      (fun p hKeep => p.smallOrientationFold hLen hKeep input hInput marks t (fun _ _ log ρ => (effect log * ρ).trace))).re := by
  intro windows order family hMarked initial
  change _ = Complex.reLm _
  rw [nativeSourcePristineLowFold_map]
  simp only [nativeSourcePristineLowParts, NativeSourceLowFixedPath.checkedOrientationPayoffs,
    NativeSourceLowFixedPath.smallOrientationFold_map]
  rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
