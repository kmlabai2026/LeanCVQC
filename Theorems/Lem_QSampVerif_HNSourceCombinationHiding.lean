import Theorems.Lem_QSampVerif_HNQuestionInterference
import Theorems.Lem_QSampVerif_NativeLinearCombinationPacket
import Theorems.Lem_QSampVerif_HNMagicSquareHiding

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def SourceCombinationHiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (k gateCap : ℕ) (η : ℝ) : Prop :=
  let ℓ := Question.frameWidth 9
  ∀ (q : Bool → Question 9), (∀ b, (q b).jointSize ≤ 3) → ∀ words : Qubits k → Layered n,
    (∀ j, numInstr (words j) ≤ gateCap) →
    |encryptedCombinationMass S κ L ℓ first prep words ((q false).fixedCode ℓ) -
      encryptedCombinationMass S κ L ℓ first prep words ((q true).fixedCode ℓ)| ≤ ((2 : ℝ) ^ k)^2 * η

theorem SourceCombinationHiding.mono {n k : ℕ} {S : QFHEScheme} {κ L : ℕ} {first : RoundStep n}
    {prep : Layered n} {a b : ℕ} {η : ℝ} (h : SourceCombinationHiding S κ L first prep k b η)
    (hle : a ≤ b) : SourceCombinationHiding S κ L first prep k a η :=
  fun q hFit words hSize => h q hFit words (fun j => (hSize j).trans hle)

theorem nativeSourceCombination_hiding {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L : ℕ) (first : RoundStep n) (hIn : first.inW.Nodup)
        (prep : Layered n) (k gateCap : ℕ) (σ η : ℝ),
        let ℓ := Question.frameWidth 9
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (forgottenCombinationPacketSizeBound first k K C (2 * ℓ + 1) (numInstr prep) gateCap : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        SourceCombinationHiding S κ L first prep k gateCap η := by
  obtain ⟨keyCap, cipherCap, hCap⟩ := sourcePacketLengths_polynomial hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L first hIn prep k gateCap σ η
  dsimp only [SourceCombinationHiding]
  intro hBudget hSecure q hFit words hWord
  let ℓ := Question.frameWidth 9
  let K := keyCap.eval (κ + L)
  let C := cipherCap.eval (κ + L)
  let m (b : Bool) := (q b).fixedCode ℓ
  have hLen (b : Bool) : (m b).length = ℓ := sourceQuestion_frame_length (q b) (hFit b)
  have hReply : (true :: m false ++ m true).length ≤ 2 * ℓ + 1 := by
    simp only [List.length_cons, List.length_append, hLen]
    omega
  have hSize := forgottenCombinationPacketTest_size_le first hIn prep words K C
    (true :: m false ++ m true) (2 * ℓ + 1) gateCap hReply hWord
  have hSizeR : (((forgottenCombinationPacketTest first hIn prep words).cpaProver K C
      (true :: m false ++ m true)).size : ℝ) ≤
      (forgottenCombinationPacketSizeBound first k K C (2 * ℓ + 1) (numInstr prep) gateCap : ℝ) := by
    exact_mod_cast hSize
  exact encryptedCombinationMass_hiding S κ L ℓ K C first hIn prep words m hLen
    (fun b g e => hCap κ L g e (m b) (hLen b)) σ η (hSizeR.trans hBudget) hSecure

/-- A circuit sum can be used as a matrix defect directly in the source
question comparison, preserving its original physical report weights. -/
theorem sourceError_combination_hiding {n k : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (words : Qubits k → Layered n) (gateCap : ℕ)
    (D : Matrix (Qubits n) (Qubits n) ℂ) (hD : ∀ ψ, (∑ i, runLayered (words i) ψ) = D *ᵥ ψ)
    (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3) (η : ℝ)
    (hSize : ∀ j, numInstr (words j) ≤ gateCap)
    (hHide : SourceCombinationHiding S κ L first prep k gateCap η) :
    |sourceQuestionError S κ L first prep (q false) D - sourceQuestionError S κ L first prep (q true) D| ≤
      ((2 : ℝ) ^ k)^2 * η := by
  have h := hHide q hFit words hSize
  rw [framedCombinationMass_eq, framedCombinationMass_eq] at h
  simpa only [sourceQuestionError, hD] using h

end QSampVerif.HNTest
