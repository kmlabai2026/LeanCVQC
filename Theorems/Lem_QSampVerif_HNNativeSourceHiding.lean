import Theorems.Lem_QSampVerif_HNSourceCombinationHiding
import Theorems.Lem_QSampVerif_HNChshCpaResources

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- The single adversary threshold used by the source proof. The three
packet experiments use the corresponding proved key and ciphertext caps. -/
def sourceHidingSizeBound {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (key cipher : Fin 3 → ℕ) (k differenceGates combinationGates : ℕ) : ℕ :=
  let replyLen := 2 * Question.frameWidth 9 + 1
  let chsh := 2 * chshAdversaryWidth first (key 0) (cipher 0) + 2 * (key 0 + cipher 0) + chshChallengeWidth +
    numInstr prep + chshDetectorGateBound first B (key 0) (cipher 0) + 1
  let difference := forgottenDifferencePacketSizeBound first (key 1) (cipher 1) replyLen (numInstr prep) differenceGates
  let combination := forgottenCombinationPacketSizeBound first k (key 2) (cipher 2) replyLen (numInstr prep) combinationGates
  chsh + difference + combination

theorem sourceHiding_of_indcpa {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Fin 3 → Polynomial ℕ,
      ∀ {n : ℕ} (κ L : ℕ) (first B : RoundStep n) (hIn : first.inW.Nodup)
        (wire : Fin n) (hHead : B.outW.head? = some wire) (prep : Layered n)
        (k differenceGates combinationGates : ℕ) (σ η : ℝ),
        let K := fun i => (keyCap i).eval (κ + L)
        let C := fun i => (cipherCap i).eval (κ + L)
        (sourceHidingSizeBound first B prep K C k differenceGates combinationGates : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η ∧
          SourceDifferenceHiding S κ L first prep differenceGates η ∧
          SourceCombinationHiding S κ L first prep k combinationGates η := by
  obtain ⟨k₀, c₀, hLength⟩ := chshPacketLengths_polynomial hS
  obtain ⟨k₁, c₁, hDifference⟩ := nativeSourceQuestion_hiding hS
  obtain ⟨k₂, c₂, hCombination⟩ := nativeSourceCombination_hiding hS
  let keyCap : Fin 3 → Polynomial ℕ := ![k₀, k₁, k₂]
  let cipherCap : Fin 3 → Polynomial ℕ := ![c₀, c₁, c₂]
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L first B hIn wire hHead prep k differenceGates combinationGates σ η
  dsimp only
  intro hBound hSecure
  let ℓ := Question.frameWidth 9
  let K (i : Fin 3) := (keyCap i).eval (κ + L)
  let C (i : Fin 3) := (cipherCap i).eval (κ + L)
  let chsh := 2 * chshAdversaryWidth first (K 0) (C 0) + 2 * (K 0 + C 0) + chshChallengeWidth +
    numInstr prep + chshDetectorGateBound first B (K 0) (C 0) + 1
  let difference := forgottenDifferencePacketSizeBound first (K 1) (C 1) (2 * ℓ + 1) (numInstr prep) differenceGates
  let combination := forgottenCombinationPacketSizeBound first k (K 2) (C 2) (2 * ℓ + 1) (numInstr prep) combinationGates
  change ((chsh + difference + combination : ℕ) : ℝ) ≤ σ at hBound
  have hChshR : (chsh : ℝ) ≤ ((chsh + difference + combination : ℕ) : ℝ) := by exact_mod_cast (show chsh ≤ _ by omega)
  have hDiffR : (difference : ℝ) ≤ ((chsh + difference + combination : ℕ) : ℝ) := by exact_mod_cast (show difference ≤ _ by omega)
  have hCombR : (combination : ℝ) ≤ ((chsh + difference + combination : ℕ) : ℝ) := by exact_mod_cast (show combination ≤ _ by omega)
  have hSizeNat : (chshAdversary first B hIn wire prep (K 0) (C 0)).size ≤ chsh :=
    chshAdversary_size_le first B hIn wire prep (K 0) (C 0)
  have hSize : ((chshAdversary first B hIn wire prep (K 0) (C 0)).size : ℝ) ≤ (chsh : ℝ) := by
    exact_mod_cast hSizeNat
  exact ⟨cliffordChshHiding_native S κ L first B hIn wire hHead prep (K 0) (C 0) (hLength κ L) σ η
    (hSize.trans (hChshR.trans hBound)) hSecure,
    hDifference κ L first hIn prep differenceGates σ η (hDiffR.trans hBound) hSecure,
    hCombination κ L first hIn prep k combinationGates σ η (hCombR.trans hBound) hSecure⟩

end QSampVerif.HNTest
