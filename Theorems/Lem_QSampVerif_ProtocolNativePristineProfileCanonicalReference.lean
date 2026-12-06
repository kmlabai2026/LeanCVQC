import Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalProfileCellAssembly
import Theorems.Lem_QSampVerif_ProtocolNativePristineRecordedAxisReference
import Theorems.Lem_QSampVerif_ProtocolNativePristineReferencePartition

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 12100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

/-- The positive reference on a shared rank-profile cell is the same
original reference on the representative mode book and graph width.
This is the same data transport used for its signed literal reader. -/
theorem nativeSourcePristineGraphReferenceReader_originalChart {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N K m m' : ℕ}
    (hK : K = p.side*p.side) (hModes : p.modes.length = K) (hSize : m ≤ p.side*p.side) (hm : m = m')
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (right : Bool)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook (S := S) P p (N' := N) rfl hm hK hSize
      p.modes hModes cipher reference T f cell
    let mark := nativeSourceCastFamily hModes.symm T f
    cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes (cipher N) reference anchor T f right) =
      actual.eval (nativeSourcePristineGraphReferenceReader P {p with modes := p.modes} N p.modes.length m'
        (hModes.trans hK) (hm ▸ hSize) rfl (cipher N) reference anchor mark.1 mark.2 right) := by
  intro actual mark
  cases hm
  cases hModes
  rfl

/-- The actual original attempt count and prefix width give the
same reference as the shared representative cell. The source defect
factor keeps the same exact marked cardinality. -/
theorem nativeSourcePristineGraphReferenceReader_originalBook {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hK : K = p.side*p.side) (hModes : p.modes.length = K) (hSize : m ≤ p.side*p.side) (hm : m = m')
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (anchor : ∀ n, Fin n → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (right : Bool)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize
      p.modes hModes cipher reference T f cell
    let mark := nativeSourceCastFamily hModes.symm T f
    mark.1.card = T.card ∧
      cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes (cipher N) reference (anchor N) T f right) =
        actual.eval (nativeSourcePristineGraphReferenceReader P {p with modes := p.modes} N' p.modes.length m'
          (hModes.trans hK) (hm ▸ hSize) rfl (cipher N') reference (anchor N') mark.1 mark.2 right) := by
  intro actual mark
  subst N'
  refine ⟨?_,nativeSourcePristineGraphReferenceReader_originalChart P p hK hModes hSize hm cipher reference (anchor N) T f right cell⟩
  cases hModes
  rfl

/-- A per-frame physical diagonal budget from the original first-axis
reference applies to the packed profile cell with the same weight. -/
theorem nativeSourcePristineGraphReferenceReader_bound_originalChart {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N K m m' : ℕ}
    (hK : K = p.side*p.side) (hModes : p.modes.length = K) (hSize : m ≤ p.side*p.side) (hm : m = m')
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (right : Bool)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) (mass weight : ℝ) :
    let actual := nativeSourcePristineGraphRawCell_originalBook (S := S) P p (N' := N) rfl hm hK hSize
      p.modes hModes cipher reference T f cell
    let mark := nativeSourceCastFamily hModes.symm T f
    mass ≤ weight * actual.eval (nativeSourcePristineGraphReferenceReader P {p with modes := p.modes} N p.modes.length m'
      (hModes.trans hK) (hm ▸ hSize) rfl (cipher N) reference anchor mark.1 mark.2 right) →
    mass ≤ weight * cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes
      (cipher N) reference anchor T f right) := by
  intro actual mark h
  exact h.trans_eq (congrArg (weight * ·)
    (nativeSourcePristineGraphReferenceReader_originalChart P p hK hModes hSize hm cipher reference anchor T f right cell).symm)

/-- The original positive reference remains nonnegative when read on
one packed profile cell, including cells that fail the source score. -/
theorem nativeSourcePristineGraphReferenceReader_cell_nonneg {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (right : Bool)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    0 ≤ cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes cipher reference anchor T f right) := by
  rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
  exact nativeSourcePristineGraphReferenceReader_nonneg P p N K m hK hSize hModes cipher reference anchor T f right
    bg full outside raw outTags unchecked tail s tags

end QSampVerif.HNTest.NativeMeasurement
