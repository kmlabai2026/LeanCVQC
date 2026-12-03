import Theorems.Lem_QSampVerif_RSPTagResources
import Theorems.Lem_QSampVerif_HNHonestSecondRound

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

/-- A shared message cap for the honest first and second source replies,
the two source questions and the final Bell packet and reply. -/
def rspHonestMessageCap (r attempts packetSize reports : ℕ) : ℕ :=
  packetSize + questionCap + rspTagPacketBound r attempts + reports + 9 + 8 * r ^ 2

end QSampVerif.HNTest.NativeMeasurement
