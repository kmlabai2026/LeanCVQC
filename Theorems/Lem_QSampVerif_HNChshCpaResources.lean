import Theorems.Lem_QSampVerif_HNChshCpaAdversary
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

/-- For polynomial-sized native preparation and response circuits, the CHSH
part of the literal test has an explicit polynomial-size CPA adversary. -/
theorem sampledCliffordScore_of_indcpa {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L bits : ℕ) (first second : RoundStep n) (hIn : first.inW.Nodup)
        (wire : Fin n) (hHead : second.outW.head? = some wire) (prep : Layered n) (σ η : ℝ)
        (decode : RSPFirstDecoder),
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (↑(2 * chshAdversaryWidth first K C + 2 * (K + C) + chshChallengeWidth +
            numInstr prep + chshDetectorGateBound first second K C + 1) : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        sampledCliffordScore S κ L (bits + 120) first second (runLayered prep (zeroState n)) decode ≤
          (22 + Real.sqrt 2) / 24 + η / (24 * Real.sqrt 2) + ((2 : ℝ) ^ bits)⁻¹ := by
  obtain ⟨keyCap, cipherCap, hCaps⟩ := chshPacketLengths_polynomial hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L bits first second hIn wire hHead prep σ η decode
  dsimp only
  intro hSize hSecure
  let K := keyCap.eval (κ + L)
  let C := cipherCap.eval (κ + L)
  let ψ := runLayered prep (zeroState n)
  have hMass : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  have hSizeN := chshAdversary_size_le first second hIn wire prep K C
  have hNat : ((chshAdversary first second hIn wire prep K C).size : ℝ) ≤
      (↑(2 * chshAdversaryWidth first K C + 2 * (K + C) + chshChallengeWidth + numInstr prep +
        chshDetectorGateBound first second K C + 1) : ℝ) := by exact_mod_cast hSizeN
  have hCast := hNat.trans hSize
  have hHide := cliffordChshHiding_native S κ L first second hIn wire hHead prep K C
    (hCaps κ L) σ η hCast hSecure
  exact sampledCliffordScore_le S κ L bits first second ψ hMass η hHide decode

end QSampVerif.HNTest
