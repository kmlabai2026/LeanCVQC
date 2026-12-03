import Theorems.Lem_QSampVerif_HNChshCpaAdversary
import Theorems.Lem_QSampVerif_HNChshEmptyReadout
import Theorems.Lem_QSampVerif_QFHEEncodingBounds
import Theorems.Lem_QSampVerif_HNCliffordScoreUpper

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket

theorem sourcePacketLengths_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ (κ L : ℕ) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
        (m : Str), m.length = Question.frameWidth 9 →
        let keys := S.gen κ L (List.ofFn g)
        keys.2.length ≤ keyCap.eval (κ + L) ∧
        (S.enc κ keys.1 m (List.ofFn e)).length ≤ cipherCap.eval (κ + L) := by
  obtain ⟨p, hp⟩ := hS.key_lengths_polynomial
  obtain ⟨q, hq⟩ := hS.encryption_length_polynomial
  refine ⟨p, q.comp (Polynomial.X + p + Polynomial.C (Question.frameWidth 9)), fun κ L g e m hLen => ?_⟩
  let keys := S.gen κ L (List.ofFn g)
  have hGen := hp κ L (List.ofFn g) List.length_ofFn
  change keys.1.length + keys.2.length ≤ p.eval (κ + L) at hGen
  have hEnc := hq κ keys.1 m (List.ofFn e) (by rw [List.length_ofFn, hLen])
  refine ⟨(Nat.le_add_left _ _).trans hGen, hEnc.trans ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact evalNat_monotone q (by omega)

theorem chshPacketLengths_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ (κ L : ℕ) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (b : Bool),
        let keys := S.gen κ L (List.ofFn g)
        keys.2.length ≤ keyCap.eval (κ + L) ∧
        (S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)).length ≤ cipherCap.eval (κ + L) := by
  obtain ⟨p, q, h⟩ := sourcePacketLengths_polynomial hS
  exact ⟨p, q, fun κ L g e b => h κ L g e _ (chshFirstQuestion_length b)⟩

/-- Gate and wire allowance for the native two-round CHSH experiment. -/
def chshAdversarySizeBound {n : ℕ} (first second : RoundStep n) (prep : Layered n)
    (K C : ℕ) : ℕ :=
  2 * chshAdversaryWidth first K C + 2 * (K + C) + chshChallengeWidth +
    numInstr prep + chshDetectorGateBound first second K C + 1

/-- The same CPA budget suffices even if the prover returns no second report. -/
theorem cliffordChshHiding_native_of_budget {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (prep : Layered n) (K C : ℕ)
    (hCaps : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (b : Bool),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hBudget : (chshAdversarySizeBound first second prep K C : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    CliffordChshHiding S κ L first second (runLayered prep (zeroState n)) η := by
  cases hw : second.outW.head? with
  | none =>
    have hσ : 0 ≤ σ := (Nat.cast_nonneg _).trans hBudget
    let A : Prover := ⟨0, []⟩
    have hValid : A.Valid := by simp [A, Prover.Valid]
    have hSize : (A.size : ℝ) ≤ σ := by simpa [A, Prover.size] using hσ
    have hη : 0 ≤ η := (abs_nonneg _).trans (hSecure A hValid hSize)
    exact cliffordChshHiding_emptyReadout S κ L first second (List.head?_eq_none_iff.mp hw) _ hη
  | some wire =>
    have hNat : (chshAdversary first second wire prep K C).size ≤
        chshAdversarySizeBound first second prep K C := chshAdversary_size_le first second wire prep K C
    exact cliffordChshHiding_native S κ L first second wire hw prep K C hCaps σ η
      ((Nat.cast_le.mpr hNat).trans hBudget) hSecure

/-- For polynomial-sized native preparation and response circuits, the CHSH
part of the literal test has an explicit polynomial-size CPA adversary. -/
theorem sampledCliffordScore_of_indcpa {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L bits : ℕ) (first second : RoundStep n)
        (prep : Layered n) (σ η : ℝ)
        (decode : RSPFirstDecoder),
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (chshAdversarySizeBound first second prep K C : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        sampledCliffordScore S κ L (bits + 120) first second (runLayered prep (zeroState n)) decode ≤
          (22 + Real.sqrt 2) / 24 + η / (24 * Real.sqrt 2) + ((2 : ℝ) ^ bits)⁻¹ := by
  obtain ⟨keyCap, cipherCap, hCaps⟩ := chshPacketLengths_polynomial hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L bits first second prep σ η decode
  dsimp only
  intro hSize hSecure
  let K := keyCap.eval (κ + L)
  let C := cipherCap.eval (κ + L)
  let ψ := runLayered prep (zeroState n)
  have hMass : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  have hHide := cliffordChshHiding_native_of_budget S κ L first second prep K C (hCaps κ L) σ η hSize hSecure
  exact sampledCliffordScore_le S κ L bits first second ψ hMass η hHide decode

end QSampVerif.HNTest
