import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedPair

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

/-- The original prior log keeps all of its checked tags and request
answers when its private mode book is installed in the shared chart. -/
theorem nativeSourcePristineGraphRawCell_originalBook_priorLog {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    actual.originalGraphPriorLog modes = cell.originalGraphPriorLog modes := by
  intro actual
  subst N'
  subst m'
  cases hModes
  rfl

/-- The literal multiplicity of the pristine reply word and the
first-axis source choices in a recorded graph readout. -/
noncomputable def NativeSourcePristineGraphRawCell.originalGraphRecordScale {S : QFHEScheme}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) : ℝ :=
  (Fintype.card (NativeSourcePristineSite p.side cell.marked → Bool) : ℝ)*(2 : ℝ)^cell.originalActiveSlots.card

theorem NativeSourcePristineGraphRawCell.originalGraphRecordScale_nonneg {S : QFHEScheme}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    0 ≤ cell.originalGraphRecordScale := by
  unfold originalGraphRecordScale
  positivity

/-- Casting to the private source mode book leaves its recorded
source multiplicity unchanged. -/
theorem nativeSourcePristineGraphRawCell_originalBook_scale {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    actual.originalGraphRecordScale = cell.originalGraphRecordScale := by
  intro actual
  subst N'
  subst m'
  cases hModes
  rfl

end QSampVerif.HNTest.NativeMeasurement
