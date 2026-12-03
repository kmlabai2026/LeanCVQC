import Theorems.Lem_QSampVerif_HNChshCpaResources
import Theorems.Lem_QSampVerif_CompiledNativeSwitching

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

theorem sourceQuestion_frame_length (q : Question 9) (h : q.jointSize ≤ 3) :
    (q.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
  q.fixedCode_length _ (q.code_fits_of_jointSize h)

def SourceDifferenceHiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (gateBudget : ℕ) (η : ℝ) : Prop :=
  let ℓ := Question.frameWidth 9
  ∀ (q : Bool → Question 9), (∀ b, (q b).jointSize ≤ 3) → ∀ u v : Layered n,
    numInstr u + numInstr v ≤ gateBudget →
    |encryptedDifferenceMass S κ L ℓ first prep u v ((q false).fixedCode ℓ) -
      encryptedDifferenceMass S κ L ℓ first prep u v ((q true).fixedCode ℓ)| ≤ 4 * η

/-- A single polynomial-size threshold suffices for switching any source
test question with any other source question, for all continuations within
the specified gate budget. -/
theorem nativeSourceQuestion_hiding {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L : ℕ) (first : RoundStep n) (hIn : first.inW.Nodup)
        (prep : Layered n) (gateBudget : ℕ) (σ η : ℝ),
        let ℓ := Question.frameWidth 9
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (forgottenDifferencePacketSizeBound first K C (2 * ℓ + 1) (numInstr prep) gateBudget : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        SourceDifferenceHiding S κ L first prep gateBudget η := by
  obtain ⟨keyCap, cipherCap, hCap⟩ := sourcePacketLengths_polynomial hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L first hIn prep gateBudget σ η
  dsimp only [SourceDifferenceHiding]
  intro hBudget hSecure q hFit u v hWord
  let ℓ := Question.frameWidth 9
  let K := keyCap.eval (κ + L)
  let C := cipherCap.eval (κ + L)
  let m (b : Bool) := (q b).fixedCode ℓ
  have hLen (b : Bool) : (m b).length = ℓ := sourceQuestion_frame_length (q b) (hFit b)
  have hReply : (true :: m false ++ m true).length ≤ 2 * ℓ + 1 := by
    simp only [List.length_cons, List.length_append, hLen]
    omega
  have hSize := forgottenDifferencePacketTest_size_le_of_le first hIn prep u v K C
    (true :: m false ++ m true) (2 * ℓ + 1) gateBudget hReply hWord
  have hSizeR : (((forgottenDifferencePacketTest first hIn prep u v).cpaProver K C
      (true :: m false ++ m true)).size : ℝ) ≤
      (forgottenDifferencePacketSizeBound first K C (2 * ℓ + 1) (numInstr prep) gateBudget : ℝ) := by
    exact_mod_cast hSize
  exact encryptedDifferenceMass_hiding S κ L ℓ K C first hIn prep u v m hLen
    (fun b g e => hCap κ L g e (m b) (hLen b)) σ η (hSizeR.trans hBudget) hSecure

end QSampVerif.HNTest
