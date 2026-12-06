import Theorems.Lem_QSampVerif_NativeSourceCanonicalLowPayoffs
import Theorems.Lem_QSampVerif_NativeSourceLowWindowCompensator

set_option autoImplicit false
set_option maxRecDepth 10800
set_option maxHeartbeats 3500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical Matrix

/-- The original stopped low state and the canonical paired family
payoffs give the same signed terminal readout on every private setup,
including when fewer than the complete grid reach the Bell round. -/
theorem nativeSourceLowWindowObservable_eq_canonical {rounds bits : ℕ}
    (P : Prover) (S : QFHEScheme) (κ L C₀ d : ℕ) (modes : List RSPComputationMode) (hdK : d ≤ modes.length)
    (code : Str) (reference : Question 9) (anchor : Fin rounds → Fin 9)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (cipher : Fin rounds → RSPAttemptCipherCoins S κ L)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hReject : ∀ log, rspAttemptChecks C₀ d modes.length log = false → effect log = 0) :
    let K := modes.length
    let coins := rspSourceSectionCoins setup cipher
    let request := rspIndexedRequest C₀ d modes coins
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ K d coins) K rounds
    let keptAnchor := nativeSourceWindowKeptAnchor windows anchor
    let choose := nativeWindowChoice reference (sourceFirstDecoder code) keptAnchor (nativeSourceWindowKeptAxes windows request)
    let state := nativeSourceLowFamilyState P S κ L (Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n))) windows
      keptAnchor (sourceFirstDecoder code) (fun j _ => request j) choose d
    nativeSourceHistoryObservable P.n windows.before.length (fun h => effect (nativeSourceGroupedLog K request h)) state =
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) *
          (nativeSourceCanonicalLowPayoffs S reference P C₀ d κ L modes code anchor setup cipher T f effect).1 := by
  intro K coins request windows keptAnchor choose state
  by_cases hFull : windows.before.length = K
  · refine (nativeSourceLowFamilyState_eq_paired P S κ L d K windows hFull (hdK.trans (Nat.le_succ K)) keptAnchor
      (sourceFirstDecoder code) (fun j _ => request j) choose (fun h => effect (nativeSourceGroupedLog K request h))
      (zeroState P.n)).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro T _
    apply Finset.sum_congr rfl
    intro f _
    have h := nativeSourceCanonicalLowPayoffs_atWindows S reference P C₀ d κ L modes code anchor setup cipher T f effect
      windows rfl hFull (fun i => nativeSourceCanonicalMode d T f (Fin.cast hFull i)) (fun _ => rfl)
    exact congrArg (fun v : ℝ × (Bool → ℝ) => (∏ i : ↥T, sourceDefectCoefficient (f i)) * v.1) h.symm
  · have h := nativeSourceLowFamilyState_shortage P C₀ d rounds modes coins (sourceFirstDecoder code) keptAnchor choose
      (zeroState P.n) (fun r => effect (nativeSourceGroupedLog K request r)) hFull (fun _ => hReject _)
    change nativeSourceHistoryObservable P.n windows.before.length (fun h => effect (nativeSourceGroupedLog K request h)) state = 0 at h
    rw [h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro T _
    apply Finset.sum_eq_zero
    intro f _
    have hZero : nativeSourceCanonicalLowPayoffs S reference P C₀ d κ L modes code anchor setup cipher T f effect =
        (0,fun _ => 0) := by
      unfold nativeSourceCanonicalLowPayoffs nativeSourceLowPayoffsAtRequest
      dsimp only
      rw [dif_neg hFull]
    rw [hZero,mul_zero]

/-- The canonical constant anchor is also constant on each retained
position of the original source clock. -/
theorem nativeSourceWindowKeptAnchor_zero {rounds : ℕ} (W : RSPKeepWindows) :
    nativeSourceWindowKeptAnchor W (fun _ : Fin rounds => (0 : Fin 9)) = fun _ => 0 := by
  funext j
  unfold nativeSourceWindowKeptAnchor
  split <;> rfl

/-- Canonical pair payoff representation for the constant extraction
anchor used by the original grouped verifier. -/
theorem nativeSourceLowWindowObservable_zeroAnchor {rounds bits : ℕ}
    (P : Prover) (S : QFHEScheme) (κ L C₀ d : ℕ) (modes : List RSPComputationMode) (hdK : d ≤ modes.length)
    (code : Str) (reference : Question 9)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (cipher : Fin rounds → RSPAttemptCipherCoins S κ L)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hReject : ∀ log, rspAttemptChecks C₀ d modes.length log = false → effect log = 0) :
    let K := modes.length
    let coins := rspSourceSectionCoins setup cipher
    let request := rspIndexedRequest C₀ d modes coins
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ K d coins) K rounds
    let choose := nativeWindowChoice reference (sourceFirstDecoder code) (fun _ => 0) (nativeSourceWindowKeptAxes windows request)
    let state := nativeSourceLowFamilyState P S κ L (Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n))) windows
      (fun _ => 0) (sourceFirstDecoder code) (fun j _ => request j) choose d
    nativeSourceHistoryObservable P.n windows.before.length (fun h => effect (nativeSourceGroupedLog K request h)) state =
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) *
          (nativeSourceCanonicalLowPayoffs S reference P C₀ d κ L modes code (fun _ => 0) setup cipher T f effect).1 := by
  have h := nativeSourceLowWindowObservable_eq_canonical P S κ L C₀ d modes hdK code reference
    (fun _ => 0) setup cipher effect hReject
  simpa only [nativeSourceWindowKeptAnchor_zero] using h

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
