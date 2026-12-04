import Theorems.Lem_QSampVerif_NativeSourceOriginalLabelChronology
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private theorem nativeSourceWindowLabelInit {n : ℕ} (ψ : QState n) :
    nativeSourceLabelKetDensity n 0 (Finsupp.single ([],ψ) 1) =
      Finsupp.single [] (Matrix.vecMulVec ψ (star ψ)) := by
  simp only [nativeSourceLabelKetDensity,Finsupp.linearCombination_single,one_smul,nativeSourceLabels,List.map_nil]

/-- The labelled physical replay follows the original attempt
windows and retains their exact reserved-response positions. -/
theorem nativeSourceWindowKetPaths_labelReplay (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (ψ : QState P.n)
    (kept : ∀ i : Fin windows.before.length, NativeSourceKetHistory P.n i.val →ₗ[ℝ] NativeSourceKetHistory P.n (i.val+1))
    (U : ∀ k, ℕ → NativeSourceLabelState P.n k →ₗ[ℝ] NativeSourceLabelState P.n k)
    (R : ∀ i : Fin windows.before.length, NativeSourceLabelState P.n i.val →ₗ[ℝ] NativeSourceLabelState P.n (i.val+1)) :
    let N := windows.before.length
    let unretained k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false)
      (nativeOriginalSourceStep P k j true) decode (request j)
    let retained (i : Fin N) := (nativeSourceSecondKetStep i.val (nativeOriginalRetainedStep P windows true i.val)
      (anchor i.val)).comp (kept i)
    (∀ k j x, nativeSourceLabelKetDensity P.n k (unretained k j x) = U k j (nativeSourceLabelKetDensity P.n k x)) →
    (∀ i x, nativeSourceLabelKetDensity P.n (i.val+1) (retained i x) =
      R i (nativeSourceLabelKetDensity P.n i.val x)) →
    nativeSourceLabelKetDensity P.n N (nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ kept) =
      nativeAttemptWindow (U N) windows.after (dependentChronologicalApply (NativeSourceLabelState P.n)
        (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) N
        (fun i => (R i).comp (nativeAttemptWindow (U i.val) (windows.before.get i).1))) := by
  intro N unretained retained hU hR
  exact nativeSourceWindowIntertwine (A := NativeSourceKetHistory P.n) (B := NativeSourceLabelState P.n)
    windows (Finsupp.single ([],ψ) 1) (nativeSourceLabelKetDensity P.n)
    (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) (nativeSourceWindowLabelInit ψ)
    unretained U retained R hU hR

end QSampVerif.HNTest.NativeLabel
