import Theorems.Lem_QSampVerif_NativeSourceMarkedPairMass
import Theorems.Lem_QSampVerif_NativeSourceMarkedSideDensity
import Theorems.Lem_QSampVerif_NativeSourceRecordedDyadCast

set_option autoImplicit false
set_option maxRecDepth 9100
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Apply the exact original source pass test to a weighted sum of its
complete recorded dyads. Every accepted branch contributes its Born mass. -/
theorem nativeSourcePassObservable_rawSum {n k : ℕ} {R : Type*} [Fintype R]
    (pass : List NativeSourcePublicRecord → Bool) (history : R → List NativeSourcePublicRecord)
    (φ : R → QState (nativeSourceWidth n k)) (weight : R → ℝ) :
    nativeSourceHistoryObservable n k (fun h => if pass h then 1 else 0)
      (∑ r, weight r • nativeSourceRecordDyad (history r) (φ r)) =
      ∑ r, if pass (history r) then weight r * bornWeight (φ r) else 0 := by
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [nativeSourceRecordDyad,nativeSourceHistoryObservable,Finsupp.lsum_single]
  change weight r * (((if pass (history r) then 1 else 0) : Matrix (Qubits n) (Qubits n) ℂ) *
      referenceMarginal (nativeSourceLiveCore n k) (Matrix.vecMulVec (φ r) (star (φ r)))).trace.re = _
  cases pass (history r) <;> simp [referenceMarginal_trace_bornWeight]

/-- The bare source acceptance reads the same mass after retyping the
end of the raw history as the actual complete window chart. -/
theorem nativeSourcePassObservable_cast_rawSum {n a b : ℕ} {R : Type*} [Fintype R]
    (e : a = b) (pass : List NativeSourcePublicRecord → Bool) (history : R → List NativeSourcePublicRecord)
    (φ : R → QState (nativeSourceWidth n a)) (weight : R → ℝ) :
    nativeSourceHistoryObservable n b (fun h => if pass h then 1 else 0)
      (cast (congrArg (NativeSourcePublicState n) e) (∑ r, weight r • nativeSourceRecordDyad (history r) (φ r))) =
      ∑ r, if pass (history r) then weight r * bornWeight (φ r) else 0 := by
  subst b
  exact nativeSourcePassObservable_rawSum pass history φ weight

/-- The positive side of any stopped pair is dominated by the bare
source pass observable on the original retained-window density. -/
theorem nativeSourcePairedSideMass_le_passWindows (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (ψ : QState P.n)
    (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (pass : List NativeSourcePublicRecord → Bool)
    (hContract : ∀ h, (1-effect h).PosSemidef) (hReject : ∀ h, pass h = false → effect h = 0) :
    let first := nativeOriginalRetainedStep P windows false
    let second := nativeOriginalRetainedStep P windows true
    let paired := nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ ψ mode
    nativeSourcePairedSideMass effect paired right ≤
      nativeSourceHistoryObservable P.n windows.before.length (fun h => if pass h then 1 else 0)
        (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
          (fun i => nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i))) := by
  intro first second paired
  have h := nativeSourcePairedSideMass_le_passObservable effect pass hContract hReject paired
    (nativeSourceMarkedPairWindows_nonneg P S κ L windows anchor decode request choose ψ ψ mode) right
  rw [nativeSourceMarkedPairWindows_ensemble P S κ L windows anchor decode request choose ψ ψ mode right] at h
  have hEq : (if right then ψ else ψ) = ψ := by split <;> rfl
  rw [hEq,nativeSourceMarkedSideWindows_density P S κ L windows anchor decode request choose ψ mode right] at h
  exact h

end QSampVerif.HNTest.NativeLabel
