import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage

set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 2100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeSourceOriginalPacket oldSourceLabel nativeSourcePublicTransform
  nativeRetainedSecondTransform nativeSourceFixedAttemptKet compiledCHSHFirstState

/-- The exact original record associated with a real retained reply. -/
def nativeSourceRealRetainedRawLog {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (W : SourceAxisRequest) (decode : RSPFirstDecoder) (history : List NativeSourcePublicRecord)
    (r : SourceRecord S κ L first) (v : Qubits next.outW.length) : List NativeSourcePublicRecord :=
  let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 W) r
  let label := preparationBits (oldSourceLabel S κ L first W decode r)
  history ++ [(packet.1,tup [packet.2,List.ofFn v],label)]

/-- A real retained raw term with the original cipher coefficient still
in its amplitude, as used by the source window operator. -/
noncomputable def nativeSourceRealRetainedReport {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (W : SourceAxisRequest) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (r : SourceRecord S κ L first) (v : Qubits next.outW.length) : NativeSourcePublicState n (k+1) :=
  let y := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k)) (response (some next) []
    (compiledCHSHFirstState S κ L (Question.frameWidth 9) first
      ((preparationQuestion 9 W).fixedCode (Question.frameWidth 9)) ψ r) (show Outcome (some next) from v))
  Finsupp.single (nativeSourceRealRetainedRawLog S κ L first next W decode history r v) (Matrix.vecMulVec y (star y))

/-- The same real raw term conditional on the original cipher choices. -/
noncomputable def nativeSourceRealRetainedFixedReport {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (W : SourceAxisRequest) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (r : SourceRecord S κ L first) (v : Qubits next.outW.length) : NativeSourcePublicState n (k+1) :=
  let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 W) r
  let y := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
    (nativeSourceFixedAttemptKet first next packet.1 [] (r.2.2,v) ψ)
  Finsupp.single (nativeSourceRealRetainedRawLog S κ L first next W decode history r v) (Matrix.vecMulVec y (star y))

theorem nativeSourceRealRetainedReport_eq_weighted {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (W : SourceAxisRequest) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (r : SourceRecord S κ L first) (v : Qubits next.outW.length) :
    nativeSourceRealRetainedReport k S κ L first next W decode history ψ r v =
      nativeSourceCipherWeight S κ L • nativeSourceRealRetainedFixedReport k S κ L first next W decode history ψ r v := by
  let key := nativeSourceRealRetainedRawLog S κ L first next W decode history r v
  have h := nativeSourceRealRetainedBranch_fixedCipher S κ L first next W r v ψ
  refine (congrArg (Finsupp.single key) h).trans ?_
  exact map_smul (Finsupp.lsingle (R := ℝ) key) _ _

/-- In a real retained window the two original raw replies and the saved
old label are recorded with their original cipher coefficient. -/
theorem nativeSourceRealWindow_reportDensity {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : (i : ℕ) → List NativeSourcePublicRecord → SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let A := first k
    let B := next k
    let W := axes k history
    let choose := nativeWindowChoice reference decode anchor axes
    nativeRetainedSecondTransform k B (anchor k)
      (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history (Matrix.vecMulVec ψ (star ψ)))) =
      ∑ r : SourceRecord S κ L A, ∑ v : Qubits B.outW.length,
        nativeSourceRealRetainedReport k S κ L A B W decode history ψ r v :=
  nativeSourceRealWindow_step S κ L k first next anchor axes reference decode history ψ

private theorem realRetainedCipher_reindex {G C U V T : Type*} [Fintype G] [Fintype C] [Fintype U]
    [Fintype V] [AddCommMonoid T] [Module ℝ T] (mass : ℝ) (f g : (G × C × U) → V → T)
    (h : ∀ r v, f r v = mass • g r v) :
    (∑ r, ∑ v, f r v) = ∑ cipher : G × C, mass • ∑ u : U, ∑ v : V, g (cipher.1,cipher.2,u) v := by
  rw [← (Equiv.prodAssoc G C U).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cipher _
  simp only [Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h (cipher.1,cipher.2,u) v

attribute [local irreducible] nativeSourceRealRetainedReport nativeSourceRealRetainedFixedReport

/-- The complete real retained window can draw the original cipher
outside its exact first and reserved raw reply sum. -/
theorem nativeSourceRealWindow_fixedCipher {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : (i : ℕ) → List NativeSourcePublicRecord → SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let A := first k
    let B := next k
    let W := axes k history
    let choose := nativeWindowChoice reference decode anchor axes
    nativeRetainedSecondTransform k B (anchor k)
      (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history (Matrix.vecMulVec ψ (star ψ)))) =
      ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L •
        ∑ u : Qubits A.outW.length, ∑ v : Qubits B.outW.length,
          nativeSourceRealRetainedFixedReport k S κ L A B W decode history ψ (cipher.1,cipher.2,u) v := by
  intro A B W choose
  have h := nativeSourceRealWindow_reportDensity S κ L k first next anchor axes reference decode history ψ
  exact h.trans (realRetainedCipher_reindex (nativeSourceCipherWeight S κ L)
    (nativeSourceRealRetainedReport k S κ L A B W decode history ψ)
    (nativeSourceRealRetainedFixedReport k S κ L A B W decode history ψ)
    (nativeSourceRealRetainedReport_eq_weighted k S κ L A B W decode history ψ))

end QSampVerif.HNTest.NativeLabel
