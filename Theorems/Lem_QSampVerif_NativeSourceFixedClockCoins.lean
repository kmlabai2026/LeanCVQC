import Theorems.Lem_QSampVerif_NativeSourceOriginalAdviceSchedule
import Theorems.Lem_QSampVerif_NativeSourceChallengeAdvice
import Theorems.Lem_QSampVerif_RSPSourceSetupSeparation

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The controller's fixed coin tape uses the original setup and the
genuine cipher draw at each other attempt. The selected preparation
contributes no test key to the terminal. -/
theorem nativeSourceUnchallengedCoins_at {N bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (cut : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (rest : NativeSourceUnchallengedAdvice S κ L cut mode)
    (dummy : RSPAttemptCipherCoins S κ L) (i : {i : Fin N // i ≠ cut}) :
    rspSourceSectionCoins setup (nativeSourceUnchallengedCiphers S κ L cut mode rest dummy) i.val.val =
      rspAttemptCoinsFromSections (setup i.val) (nativeSourceAttemptCipherAdvice S κ L (mode i.val) (rest i)) := by
  rw [rspSourceSectionCoins_fin]
  simp only [nativeSourceUnchallengedCiphers,dif_neg i.property]

/-- Every original test is stationary in the native source clock. -/
theorem nativeSourceClockTag_test_stationary {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) :
    let choose := rspIndexedChoice C₀ modes.length d coins
    let W := rspSourceKeepWindows choose modes.length N
    ∀ (i : Fin W.tagged.length) (trial : Trial 9),
      rspIndexedRequest C₀ d modes coins i.val = .test trial → (W.tagged.get i).2 = false := by
  intro choose W i trial hTest
  cases hFlag : (W.tagged.get i).2
  · rfl
  · obtain ⟨axes,hPrep⟩ := nativeSourceClockTag_prepare C₀ d N modes coins i hFlag
    exact False.elim (RSPAttemptRequest.noConfusion (hPrep.symm.trans hTest))

end QSampVerif.HNTest.NativeLabel
