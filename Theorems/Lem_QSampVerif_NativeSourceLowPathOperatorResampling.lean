import Theorems.Lem_QSampVerif_NativeSourceLowPathResampling
import Theorems.Lem_QSampVerif_NativeSourceCoherentOrientationOperators

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

private abbrev Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

/-- Resampling the original pristine source labels and their axes
changes the supplied plaintext bank, while preserving both original
ciphertext operators on the exact common raw and retired record. -/
theorem withFreshLabels_orientationPathOperator
    (p : NativeSourceLowFixedPath P S κ L windows family) {K : ℕ} (hLen : windows.before.length = K)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ j, NativeSourceLowFreshLabel (family j))
    (D : Finset (Fin K)) (hD : ∀ i : Fin K, i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true)
    (hBefore : ∀ i : Fin windows.before.length, ∀ j ∈ (windows.before.get i).1, p.request j = request j)
    (hMarked : ∀ i : Fin windows.before.length, (family i).isSome = true →
      p.request (windows.before.get i).2 = request (windows.before.get i).2)
    (hAfter : ∀ j ∈ windows.after, p.request j = request j)
    (copied : Fin K → Bool) (right : Bool) :
    let q := p.withFreshLabels request fresh
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S κ L
      (nativeOriginalRetainedStep P windows false i.val)
    let J (w : NativeSourceLowFixedPath P S κ L windows family) (i : Fin K) :=
      (w.retained (Fin.cast hLen.symm i) right).ideal
    let B (w : NativeSourceLowFixedPath P S κ L windows family) (i : Fin K) :=
      (w.retained (Fin.cast hLen.symm i) right).marked
    let finish (w : NativeSourceLowFixedPath P S κ L windows family) := cast (congrArg (Density P.n) hLen) w.trailing.2
    nativeSourceOrientationPathOperator (J q) D I (B q) copied (finish q) =
      nativeSourceOrientationPathOperator (J p) D I (B p) copied (finish p) := by
  intro q I J B finish
  have hFinish : finish q = finish p :=
    congrArg (cast (congrArg (Density P.n) hLen)) (p.withFreshLabels_trailing request fresh hAfter).symm
  have hStage : nativeSourceFixedTagHistoryKraus (J q) D I (B q) copied =
      nativeSourceFixedTagHistoryKraus (J p) D I (B p) copied := by
    funext i
    let j := Fin.cast hLen.symm i
    by_cases hi : i ∈ D
    · have hMark : (family j).isSome = true := (hD i).mp hi
      have hOp : B q i = B p i :=
        p.withFreshLabels_retained_marked request fresh j right (hBefore j) (hMarked j hMark) hMark
      simp only [nativeSourceFixedTagHistoryKraus,if_pos hi,hOp]
    · have hNone : family j = none := by
        have hNot : ¬ (family j).isSome = true := fun h => hi ((hD i).mpr h)
        cases hFamily : family j <;> simp_all
      have hOp : (J q i).supplied (copied i) = (J p i).supplied (copied i) := by
        have h := p.withFreshLabels_retained_ideal request fresh j right (hBefore j) hNone
        change J q i = (J p i).withLabels _ at h
        rw [h,NativeSourceFixedIdealCall.withLabels_supplied]
      simp only [nativeSourceFixedTagHistoryKraus,if_neg hi,hOp]
  unfold nativeSourceOrientationPathOperator
  rw [hFinish,hStage]

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
