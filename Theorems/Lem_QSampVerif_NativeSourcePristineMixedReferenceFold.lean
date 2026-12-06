import Theorems.Lem_QSampVerif_NativeSourcePristineComputationFold
import Theorems.Lem_QSampVerif_NativeSourcePristineComputationReference

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- On the original scored reference fold, the first computation
answers have been averaged into the live reference of each raw cell. -/
noncomputable def nativeSourcePristineMixedReferenceFold {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (calibration defect : ℕ) (side : Bool) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks),
    (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) → ℝ := by
  intro windows order family hMarked checked
  let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
  let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S κ L i.val
    (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
    reference (windows.before.get i).1 (family i)
  let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
  let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
  let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
  let Comp := NativeSourcePristineSite r marks → Bool
  let base : Comp := fun _ => false
  let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
  exact w * Fintype.card Comp * ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
    let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail other unchecked checked base
    have hPrep : sourceRequestPrepares p.request = pick := hRequest _
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
      rw [hPrep]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    let hKeep := ((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen).ge
    nativeSourceScoredMixedComputationReferenceMass p hLen hKeep input hInput marks calibration defect side

/-- Compute the original positive source reference using its actual
mixed computation operator on each raw cell. The exact source score
and copied orientation weights are kept in every term. -/
theorem nativeSourcePristineLowFold_scoredMixedReference {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (calibration defect : ℕ) (side : Bool) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked checked
      (fun p hKeep => p.scoredSourceReferenceMass hLen hKeep input hInput marks calibration defect (r*r) side) =
    nativeSourcePristineMixedReferenceFold P S κ L pick reference marks hLen decode anchor request hRequest input hInput
      calibration defect side family hMarked checked := by
  intro windows order family hMarked checked
  have hFold := nativeSourcePristineLowFold_computationLast P S κ L pick reference marks hLen decode anchor request hRequest
    family hMarked checked (fun p hKeep => p.scoredSourceReferenceMass hLen hKeep input hInput marks calibration defect (r*r) side)
  refine hFold.trans ?_
  unfold nativeSourcePristineMixedReferenceFold
  dsimp only
  rw [mul_assoc]
  simp only [smul_eq_mul]
  apply congrArg (((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N * ·)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun other _ =>
    Finset.sum_congr rfl fun unchecked _ => Finset.sum_congr rfl fun tail _ => ?_
  let C := NativeSourcePristineSite r marks → Bool
  let path := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
    family hMarked raw tail other unchecked checked
  have hPrepares (w : C) : sourceRequestPrepares (path w).request = pick := hRequest _
  have hSchedule (w : C) : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (path w).request) (r*r) N := by
    rw [hPrepares w]
    exact (rspSourceKeepWindows_spec pick (r*r) N).1
  let hKeep (w : C) := (((path w).retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 (hSchedule w)).trans hLen).ge
  have h := nativeSourcePristineLowCell_averageScoredReference (S := S) (κ := κ) (L := L)
    P pick reference marks hLen decode anchor request family hMarked raw tail other unchecked checked
    (hPrepares (fun _ => false)) hKeep input hInput calibration defect side
  have hn : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hScale := congrArg (fun y : ℝ => (Fintype.card C : ℝ)*y) h
  simpa only [C,← mul_assoc,mul_inv_cancel₀ hn,one_mul] using hScale

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
