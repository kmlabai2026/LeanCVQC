import Theorems.Lem_QSampVerif_NativeSourceSelectedFixedCipher
import Theorems.Lem_QSampVerif_NativeSourceTapeFixedRetainedWord

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- The first response receives the genuine selected key and sealed
question packet. The physical continuation uses the same message on
all corresponding raw outcomes. -/
def nativeSourceSelectedMessage (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (a : RSPAttemptCipherCoins S κ L) : Str :=
  let keys := S.gen κ L (List.ofFn a.1)
  tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn a.2)]

/-- The message in the fixed run is the original selected packet for
every value of the first raw response. -/
theorem nativeSourceSelectedMessage_eq_original {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (q : Question 9) (a : RSPAttemptCipherCoins S κ L)
    (raw : Qubits first.outW.length) :
    nativeSourceSelectedMessage S κ L q a = (nativeSourceOriginalPacket S κ L first q (a.1,a.2,raw)).1 := by
  unfold nativeSourceSelectedMessage nativeSourceOriginalPacket
  cases S.gen κ L (List.ofFn a.1)
  rfl

/-- The original selected word's first phase ket carries exactly the
key probability before its own literal second response. -/
noncomputable def nativeSourceSelectedFirstKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9) (word : Layered (regularTagWidth n))
    (r : SourceRecord S κ L first) (v : Qubits 9) (ψ : QState n) : QState (regularTagWidth n) :=
  let K := (retainedRecordOperator S κ L first next anchor q r).submatrix (retainedLayoutBasis n) id
  retainedRecordedKet v (runLayered word (K *ᵥ ψ)) ∘ retainedLayoutBasis n

attribute [local irreducible] nativeSourceSelectedFirstKet nativeSourceRetainedWordKet nativeMarkedSecondLinear

/-- The genuine selected cipher weight stays with the normalized
physical word branch through its original reserved response. -/
theorem nativeSourceSelectedWord_dyad {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9) (word : Layered (regularTagWidth n))
    (r : SourceRecord S κ L first) (v : Qubits 9) (B : QState (regularTagWidth n) →ₗ[ℂ] QState m) (ψ : QState n) :
    let msg := (nativeSourceOriginalPacket S κ L first q r).1
    let K := (retainedRecordOperator S κ L first next anchor q r).submatrix (retainedLayoutBasis n) id
    let φ := retainedRecordedKet v (runLayered word (K *ᵥ ψ)) ∘ retainedLayoutBasis n
    let χ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ response (some first) msg ψ r.2.2)
    let η := retainedRecordedKet v (runLayered word χ) ∘ retainedLayoutBasis n
    Matrix.vecMulVec (B φ) (star (B φ)) = nativeSourceCipherWeight S κ L • Matrix.vecMulVec (B η) (star (B η)) := by
  dsimp only
  have h := nativeSourceSelectedRecorded_fixedCipher S κ L first next anchor q word r v ψ
  have hWeight : 0 ≤ nativeSourceCipherWeight S κ L := by unfold nativeSourceCipherWeight; positivity
  have hScale := congrArg B h
  simp only [map_smul] at hScale
  exact (congrArg (fun χ => Matrix.vecMulVec χ (star χ)) hScale).trans (nativeSourceWeightedDyad _ hWeight _)

end QSampVerif.HNTest.NativeLabel
