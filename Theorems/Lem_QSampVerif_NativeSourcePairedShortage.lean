import Theorems.Lem_QSampVerif_NativeSourceCanonicalSlotPolicy
import Theorems.Lem_QSampVerif_NativeSourceMarkedPairMass

set_option autoImplicit false
set_option maxRecDepth 9300
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix BigOperators

private theorem nativeSourcePairedObservable_zero_of_support {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (X : NativeSourcePairedHistory n k) (hZero : ∀ p ∈ X.support, effect p.1 = 0) :
    nativeSourceHistoryObservable n k effect (nativeSourcePairedDensity n k X) = 0 := by
  unfold nativeSourcePairedDensity
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have he := hZero p hp
  rw [map_smul,nativeSourceHistoryObservable,Finsupp.lsum_single]
  change (X p) • (effect p.1 * _).trace.re = 0
  rw [he,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re,smul_zero]

/-- On an original setup that reaches too few retained windows, every
paired signed term vanishes under the original terminal check. -/
theorem nativeSourcePairedWindowObservable_shortage {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d rounds : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (ψ φ : QState P.n)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let K := modes.length
    let pick := rspIndexedChoice C₀ K d coins
    let windows := rspSourceKeepWindows pick K rounds
    let N := windows.before.length
    let request := rspIndexedRequest C₀ d modes coins
    ∀ (mode : Fin N → Bool ⊕ SourceDefectFamily),
    N ≠ K →
    (∀ h, rspAttemptChecks C₀ d K (nativeSourceGroupedLog K request h) = false → effect h = 0) →
    nativeSourceHistoryObservable P.n N effect
      (nativeSourcePairedDensity P.n N
        (nativeSourceMarkedPairWindows P S κ L windows anchor decode (fun i _ => request i) choose ψ φ mode)) = 0 := by
  intro K pick windows N request mode hShort hEffect
  let req := fun i (_ : List NativeSourcePublicRecord) => request i
  let X := nativeSourceMarkedPairWindows P S κ L windows anchor decode req choose ψ φ mode
  apply nativeSourcePairedObservable_zero_of_support effect X
  intro p hp
  have hLen : p.1.length = windows.flatten.length := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hp)
      (nativeSourceMarkedPairWindows_off_length P S κ L windows anchor decode req choose ψ φ mode p h)
  have hClock : windows.flatten.length = rounds := by
    have he := congrArg List.length (rspSourceKeepWindows_spec pick K rounds).2
    simpa only [List.length_range] using he
  apply hEffect
  apply Bool.eq_false_of_not_eq_true
  intro h
  exact hShort (nativeSourceGroupedLog_pass_full C₀ d rounds modes coins p.1 (hLen.trans hClock) h)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
