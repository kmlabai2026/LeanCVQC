import Theorems.Lem_QSampVerif_HNNativeSourceHiding

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped BigOperators

/-- Local registers, gate counts, and continuation budgets entering the three CPA experiments. -/
def sourceLocalSize {n : ℕ} (first second : RoundStep n) (prep : Layered n)
    (differenceGates combinationGates : ℕ) : ℕ :=
  n + first.inW.length + first.outW.length + numInstr first.circ + numInstr second.circ +
    numInstr prep + differenceGates + combinationGates

private noncomputable def packetWidthPolynomial : Polynomial ℕ :=
  10 * Polynomial.X + 10

private noncomputable def packetResponsePolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  (x + 1) * (x + 1) * (x * 1902058) +
    x * (3 + 35 * (126 * (x + 1) + 92)) + x

private theorem packetWidth_le {K C k m : ℕ} (hK : K ≤ m) (hC : C ≤ m) (hk : k ≤ m) :
    NativePacket.width K C k ≤ packetWidthPolynomial.eval m := by
  simp only [NativePacket.width, NativePacket.inputs, NativeProgramInterpreter.width,
    packetWidthPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  omega

private theorem packetResponse_le {n : ℕ} (first : RoundStep n) {K C m : ℕ}
    (hK : K ≤ m) (hC : C ≤ m) (hk : first.inW.length ≤ m) (hg : numInstr first.circ ≤ m) :
    (K + 1) * (C + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW +
      numInstr first.circ ≤ packetResponsePolynomial.eval m := by
  have hLoad := responseLoadCost_le first.inW
  simp only [packetResponsePolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  calc
    _ ≤ (K + 1) * (C + 1) * (first.inW.length * 1902058) +
      first.inW.length * (3 + 35 * (126 * (first.inW.length + 1) + 92)) + numInstr first.circ := by
      omega
    _ ≤ _ := by gcongr

private theorem choiceWidth_eq (n k : ℕ) : NativeFiniteChoice.width n k = n + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [NativeFiniteChoice.width, ih]; omega

/-- A common polynomial in the local size and key/ciphertext caps bounds all three experiments.
The finite coherent selector's arity is bounded by the fixed parameter `selectorCap`. -/
noncomputable def sourceHidingResourcePolynomial (selectorCap : ℕ) : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let w := packetWidthPolynomial
  let r := packetResponsePolynomial
  let q := Polynomial.C (chshChallengeWidth)
  let m := Polynomial.C (2 * Question.frameWidth 9 + 1)
  let t := Polynomial.C (2 * selectorCap)
  let s := Polynomial.C (152 ^ selectorCap)
  let chsh := 2 * (2 * x + 1 + w + q) + 4 * x + q + x + r + x + 16 * (2 * x) + 10
  let difference := 2 * (2 * x + 2 + w + m) + 4 * x + m + x + 75 * (3 * x) + 5 + r
  let combination := 2 * (2 * x + 1 + t + w + m) + 4 * x + m + x +
    (t + s * (2 * x + 3)) + r + 1
  chsh + difference + combination

theorem sourceHidingSizeBound_le_polynomial {n : ℕ} (first second : RoundStep n)
    (prep : Layered n) (key cipher : Fin 3 → ℕ) {k selectorCap differenceGates combinationGates m : ℕ}
    (hLocal : sourceLocalSize first second prep differenceGates combinationGates ≤ m)
    (hKey : ∀ i, key i ≤ m) (hCipher : ∀ i, cipher i ≤ m) (hk : k ≤ selectorCap) :
    sourceHidingSizeBound first second prep key cipher k differenceGates combinationGates ≤
      (sourceHidingResourcePolynomial selectorCap).eval m := by
  have hn : n ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hIn : first.inW.length ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hOut : first.outW.length ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hFirst : numInstr first.circ ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hSecond : numInstr second.circ ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hPrep : numInstr prep ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hDifference : differenceGates ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hCombination : combinationGates ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hW (i : Fin 3) : NativePacket.width (key i) (cipher i) first.inW.length ≤ packetWidthPolynomial.eval m :=
    packetWidth_le (hKey i) (hCipher i) hIn
  have hR (i : Fin 3) := packetResponse_le first (hKey i) (hCipher i) hIn hFirst
  have hPow : (152 : ℕ) ^ k ≤ 152 ^ selectorCap := Nat.pow_le_pow_right (by decide) hk
  have hWidth : (chshLiftFirst first).inW.length = first.inW.length := List.length_map _
  unfold sourceHidingSizeBound
  simp only [sourceHidingResourcePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · unfold chshAdversarySizeBound chshDetectorGateBound
    simp only [chshAdversaryWidth, chshDetectorWidth, chshAuxWidth, chshPacketWidth, hWidth, List.length_map]
    have hWidth' : n + 1 + first.outW.length + NativePacket.width (key 0) (cipher 0) first.inW.length +
        chshChallengeWidth ≤ 2 * m + 1 + packetWidthPolynomial.eval m + chshChallengeWidth := by
      have := hW 0
      omega
    have hPub := Nat.add_le_add (hKey 0) (hCipher 0)
    have hGate := hR 0
    have hCont := Nat.add_le_add hn hSecond
    omega
  · unfold forgottenDifferencePacketSizeBound
    have hWidth' : n + first.outW.length + 2 + NativePacket.width (key 1) (cipher 1) first.inW.length ≤
        2 * m + 2 + packetWidthPolynomial.eval m := by
      have := hW 1
      omega
    have hPub := Nat.add_le_add (hKey 1) (hCipher 1)
    have hGate := hR 1
    omega
  · unfold forgottenCombinationPacketSizeBound
    rw [choiceWidth_eq]
    have hWidth' : n + first.outW.length + 1 + 2 * k +
        NativePacket.width (key 2) (cipher 2) first.inW.length ≤
        2 * m + 1 + 2 * selectorCap + packetWidthPolynomial.eval m := by
      have := hW 2
      omega
    have hPub := Nat.add_le_add (hKey 2) (hCipher 2)
    have hGate := hR 2
    have hSel : 152 ^ k * (first.outW.length + combinationGates + 3) ≤ 152 ^ selectorCap * (2 * m + 3) :=
      Nat.mul_le_mul hPow (by omega)
    omega


private noncomputable def sourceInputCapPolynomial (key cipher : Fin 3 → Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + ∑ i, (key i + cipher i)

/-- The security size bound when the key and ciphertext caps are themselves polynomial
in the generation and depth parameters. -/
noncomputable def sourceHidingCapsPolynomial (key cipher : Fin 3 → Polynomial ℕ)
    (selectorCap : ℕ) : Polynomial ℕ :=
  (sourceHidingResourcePolynomial selectorCap).comp (sourceInputCapPolynomial key cipher)

theorem sourceHidingSizeBound_le_caps_polynomial {n : ℕ} (first second : RoundStep n)
    (prep : Layered n) (key cipher : Fin 3 → Polynomial ℕ)
    {k selectorCap differenceGates combinationGates κ L m : ℕ}
    (hLocal : sourceLocalSize first second prep differenceGates combinationGates ≤ m)
    (hScale : κ + L ≤ m) (hk : k ≤ selectorCap) :
    sourceHidingSizeBound first second prep (fun i => (key i).eval (κ + L))
      (fun i => (cipher i).eval (κ + L)) k differenceGates combinationGates ≤
      (sourceHidingCapsPolynomial key cipher selectorCap).eval m := by
  let t := (sourceInputCapPolynomial key cipher).eval m
  have ht : t = m + ∑ i, ((key i).eval m + (cipher i).eval m) := by
    simp only [t, sourceInputCapPolynomial, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_finsetSum]
  have hBudget : m ≤ t := by rw [ht]; omega
  have hTerms (i : Fin 3) : (key i).eval m + (cipher i).eval m ≤ t := by
    rw [ht]
    have hTerm : (key i).eval m + (cipher i).eval m ≤ ∑ j, ((key j).eval m + (cipher j).eval m) :=
      Finset.single_le_sum (f := fun j => (key j).eval m + (cipher j).eval m)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hKey (i : Fin 3) : (key i).eval (κ + L) ≤ t :=
    (evalNat_monotone (key i) hScale).trans ((Nat.le_add_right _ _).trans (hTerms i))
  have hCipher (i : Fin 3) : (cipher i).eval (κ + L) ≤ t :=
    (evalNat_monotone (cipher i) hScale).trans ((Nat.le_add_left _ _).trans (hTerms i))
  simp only [sourceHidingCapsPolynomial, Polynomial.eval_comp]
  exact sourceHidingSizeBound_le_polynomial first second prep _ _ (hLocal.trans hBudget) hKey hCipher hk

end QSampVerif.HNTest
