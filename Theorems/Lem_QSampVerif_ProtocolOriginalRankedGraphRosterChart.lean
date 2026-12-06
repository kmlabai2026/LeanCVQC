import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileRead
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphActualFiber

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The full graph law and the canonical source reader decode the
same original roster on the original physical boundary. -/
theorem originalRankedGraphPlansFromExactCoins_pristineRosterTape
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (r : OriginalRankedGraphCoins lam C) :
    originalRankedGraphPlansFromExactCoins lam C (List.replicate boundary false) r =
      protocolRosterPlansFromTape lam C boundary (protocolNativePristineRankedRosterTape lam C boundary r) := by
  simp only [originalRankedGraphPlansFromExactCoins,protocolNativePristineRankedRosterTape,List.length_replicate]

/-- On an attained source profile the chart representative is the
original decoded graph of its selected real roster. -/
theorem protocolNativePristineRankedProfileTape_attained
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap boundary : ℕ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (profile : Fin T.card → Bool)
    (h : ∃ r : OriginalRankedGraphCoins lam C,
      protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile) :
    protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T profile =
      protocolNativePristineRankedRosterTape lam C boundary h.choose := by
  simp only [protocolNativePristineRankedProfileTape,dif_pos h]

end QSampVerif.HNTest.NativeMeasurement
