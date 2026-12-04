import Theorems.Lem_QSampVerif_NativeSourceClockTestReport

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

theorem nativeSourceSectionCoins_reindex {S : QFHEScheme} {κ L bits N N' : ℕ} (h : N = N')
    (setup : Fin N' → RSPAttemptSetupCoins bits) (cipher : Fin N' → RSPAttemptCipherCoins S κ L) :
    rspSourceSectionCoins (setup ∘ Fin.cast h) (cipher ∘ Fin.cast h) = rspSourceSectionCoins setup cipher := by
  subst N'
  rfl

/-- A proved retained row gives a genuine preparation seed for the
terminal's fixed continuation advice, using that row's original setup. -/
theorem nativeSourceFixedClock_preparationSeed {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (i : Fin N) (axes : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup cipher) i.val = .prepare axes) :
    rspChoosePreparation C₀ modes.length d (setup i).1.1.1 = true := by
  unfold rspIndexedRequest rspAttemptRequestAtCount at hRequest
  split at hRequest
  · rename_i hPrepare
    rw [rspSourceSectionCoins_fin setup cipher i] at hPrepare
    exact hPrepare
  · contradiction

/-- On the fixed comparison tape every unchallenged test uses the genuine
private ciphertext draw already present in its original compiled row. -/
theorem nativeSourceFixedClock_testReport {bits n bound : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (cut : Fin W.tagged.length) (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode)
    (setup : Fin W.tagged.length → RSPAttemptSetupCoins bits)
    (base : Fin W.tagged.length → RSPAttemptCipherCoins S κ L) (dummy : RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (code : Str)
    (stage : ∀ i : {i : Fin W.tagged.length // i ≠ cut},
      NativeSourceClockStageFamily n W i.val (NativeSourceAttemptAdvice S κ L (mode i.val)) bound)
    (width : Fin W.tagged.length → ℕ)
    (hWidth : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, (stage i).width = width i.val)
    (rest : NativeSourceUnchallengedAdvice S κ L cut mode)
    (T : ∀ i : Fin W.tagged.length, NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W (i.val+1))) (width i))
    (hT : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, T i.val = ((stage i).run (rest i)).withTapeWidth (hWidth i))
    (hVote : ∀ (i : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode i.val))
      (trial : Trial 9), rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup base) i.val.val = .test trial →
      NativeSourceClockTestReport code trial (rspAttemptCoinsFromSections (setup i.val)
        (nativeSourceAttemptCipherAdvice S κ L (mode i.val) a)) ((stage i).run a)) :
    let coins := rspSourceSectionCoins setup (nativeSourceUnchallengedCiphers S κ L cut mode rest dummy)
    ∀ (i : Fin W.tagged.length) (trial : Trial 9), i ≠ cut → rspIndexedRequest C₀ d modes coins i.val = .test trial →
      NativeSourceClockTestReport code trial (coins i.val) (T i) := by
  intro coins i trial hCut hRequest
  let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hCut⟩
  have hReq : rspIndexedRequest C₀ d modes coins = rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup base) :=
    rspIndexedRequest_sections C₀ d modes setup (nativeSourceUnchallengedCiphers S κ L cut mode rest dummy) base
  have hTrial : rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup base) i.val = .test trial := by
    rw [← hReq]
    exact hRequest
  have hCoins : coins i.val = rspAttemptCoinsFromSections (setup i) (nativeSourceAttemptCipherAdvice S κ L (mode i) (rest j)) :=
    nativeSourceUnchallengedCoins_at S κ L cut mode setup rest dummy j
  rw [hCoins,hT j]
  exact (hVote j (rest j) trial hTrial).withTapeWidth (hWidth j)

end QSampVerif.HNTest.NativeLabel
