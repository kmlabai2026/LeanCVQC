import Theorems.Lem_QSampVerif_NativeSourceRealWindowReplay
import Theorems.Lem_QSampVerif_NativeSourceTapeLocalAttempt
import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- The independent original key and encryption choices are uniform.
Their normalized density weight is the square of the original cipher
amplitude used by the indexed ket operators. -/
noncomputable def nativeSourceCipherWeight (S : QFHEScheme) (κ L : ℕ) : ℝ :=
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹

theorem nativeSourceCipherWeight_sum (S : QFHEScheme) (κ L : ℕ) :
    (∑ _ : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L) = 1 := by
  simp only [RSPAttemptCipherCoins,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,nativeSourceCipherWeight]
  field_simp

theorem nativeSourceWeightedDyad {d : Type*} (w : ℝ) (hw : 0 ≤ w) (ψ : d → ℂ) :
    Matrix.vecMulVec ((Real.sqrt w : ℂ) • ψ) (star ((Real.sqrt w : ℂ) • ψ)) = w • Matrix.vecMulVec ψ (star ψ) := by
  ext x y
  simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul',
    Complex.star_def,Complex.conj_ofReal,Complex.real_smul]
  have hc : (Real.sqrt w : ℂ) * (Real.sqrt w : ℂ) = (w : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hw]
  rw [← hc]
  ring

/-- The original intervening tests and surplus attempts can sample
their fixed cipher advice outside the coherent raw-response sum. -/
theorem nativeSourceRealWindow_unretained_fixedCipher {n bits : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (history : List NativeSourcePublicRecord)
    (setup : RSPAttemptSetupCoins bits) (ψ : QState (nativeSourceWidth n k)) :
    let A := request history
    nativeUnretainedPublicTransform k S κ L first next decode request (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
      ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L •
        ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
          let seed := rspAttemptCoinsFromSections setup cipher
          let φ := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket A seed) A.secondMessage (u,v) ψ
          Finsupp.single (history++[nativeUnretainedPublicRecord S κ L first next decode A ((cipher.1,cipher.2,u),v)])
            (Matrix.vecMulVec φ (star φ)) := by
  intro A
  rw [nativeSourceRealWindow_unretained k S κ L first next decode request history ψ]
  let R := RSPAttemptCipherCoins S κ L × Qubits first.outW.length × Qubits next.outW.length
  let equiv : R ≃ NativeUnretainedAttemptRecord S κ L first next := {
    toFun := fun x => ((x.1.1,x.1.2,x.2.1),x.2.2)
    invFun := fun x => ((x.1.1,x.1.2.1),x.1.2.2,x.2)
    left_inv := by rintro ⟨⟨_,_⟩,_,_⟩; rfl
    right_inv := by rintro ⟨⟨_,_,_⟩,_⟩; rfl }
  rw [← equiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cipher _
  simp only [Fintype.sum_prod_type,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  let c := nativeSourceCipherWeight S κ L
  let seed := rspAttemptCoinsFromSections setup cipher
  let msg := rspAttemptFirstPacket A seed
  let raw := (cipher.1,cipher.2,u)
  let φ := nativeSourceFixedAttemptKet first next msg A.secondMessage (u,v) ψ
  let key := history++[nativeUnretainedPublicRecord S κ L first next decode A (raw,v)]
  let θ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) ψ raw
  let χ := response (some next) A.secondMessage θ (show Outcome (some next) from v)
  have hFirst : θ = (Real.sqrt c : ℂ) • response (some first) msg ψ (show Outcome (some first) from u) := rfl
  have hSecond : χ = (Real.sqrt c : ℂ) • φ := by
    unfold χ φ nativeSourceFixedAttemptKet
    have hAction (ξ : QState (nativeSourceWidth n k)) :
        answerOperator next A.secondMessage v *ᵥ ξ = response (some next) A.secondMessage ξ (show Outcome (some next) from v) :=
      answerOperator_apply next A.secondMessage v ξ
    rw [hFirst,← hAction,Matrix.mulVec_smul,hAction]
  change Finsupp.single key (Matrix.vecMulVec χ (star χ)) = c • Finsupp.single key (Matrix.vecMulVec φ (star φ))
  rw [hSecond,nativeSourceWeightedDyad c (by unfold c nativeSourceCipherWeight; positivity)]
  exact map_smul (Finsupp.lsingle (R := ℝ) key) c (Matrix.vecMulVec φ (star φ))

/-- The normalized original cipher coefficient multiplies one physical
first reply. The actual second response is linear in that coefficient. -/
theorem nativeSourceCompiledAttempt_fixedCipher {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (q : Question 9) (second : Str) (r : SourceRecord S κ L first) (v : Qubits next.outW.length) (ψ : QState n) :
    let msg := (nativeSourceOriginalPacket S κ L first q r).1
    response (some next) second
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r)
      (show Outcome (some next) from v) =
    (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) • nativeSourceFixedAttemptKet first next msg second (r.2.2,v) ψ := by
  intro msg
  let a : ℂ := Real.sqrt (nativeSourceCipherWeight S κ L)
  let f : QState n := response (some first) msg ψ (show Outcome (some first) from r.2.2)
  have hFirst : compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r = a • f := by
    rcases r with ⟨g,c,u⟩
    rfl
  have hNext (ξ : QState n) : answerOperator next second v *ᵥ ξ =
      response (some next) second ξ (show Outcome (some next) from v) := answerOperator_apply next second v ξ
  rw [hFirst,← hNext,Matrix.mulVec_smul,hNext]
  rfl

/-- A real retained reply pair records the true old answer and embeds
its live ket on the grown chart. The independent cipher weight is
outside this fixed branch's entire dyad. -/
theorem nativeSourceRealRetainedBranch_fixedCipher {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (v : Qubits next.outW.length) (ψ : QState n) :
    let q := preparationQuestion 9 axes
    let msg := (nativeSourceOriginalPacket S κ L first q r).1
    let chart := regularTagInputWire n
    let live := Steane.onRegister chart (nativeSourceFixedAttemptKet first next msg [] (r.2.2,v) ψ)
    let ket := Steane.onRegister chart (response (some next) []
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r)
      (show Outcome (some next) from v))
    Matrix.vecMulVec ket (star ket) = nativeSourceCipherWeight S κ L • Matrix.vecMulVec live (star live) := by
  intro q msg chart live ket
  have hReal := nativeSourceCompiledAttempt_fixedCipher S κ L first next q [] r v ψ
  let c := nativeSourceCipherWeight S κ L
  have hScale : ket = (Real.sqrt c : ℂ) • live := by
    unfold ket live
    rw [hReal]
    funext x
    simp only [Steane.onRegister,Pi.smul_apply,smul_eq_mul]
    split <;> first | rfl | simp only [mul_zero]
  rw [hScale,nativeSourceWeightedDyad c (by unfold c nativeSourceCipherWeight; positivity)]

end QSampVerif.HNTest.NativeLabel
