import Theorems.Lem_QSampVerif_HNTestSampler
import Theorems.Lem_QSampVerif_ApproximateUniform

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms

private structure Ranking (A : Type) where
  count : ℕ
  count_pos : 0 < count
  equiv : A ≃ Fin count

private def rankFin (n : ℕ) (hn : 0 < n) : Ranking (Fin n) := ⟨n, hn, Equiv.refl _⟩

private def Ranking.prod {A B : Type} (a : Ranking A) (b : Ranking B) : Ranking (A × B) :=
  ⟨a.count * b.count, Nat.mul_pos a.count_pos b.count_pos,
    (Equiv.prodCongr a.equiv b.equiv).trans finProdFinEquiv⟩

private def Ranking.transport {A B : Type} (a : Ranking A) (e : B ≃ A) : Ranking B :=
  ⟨a.count, a.count_pos, e.trans a.equiv⟩

private def rankBool : Ranking Bool := ⟨2, by decide, finTwoEquiv.symm⟩

private def rankQubits (n : ℕ) : Ranking (Qubits n) :=
  ⟨2 ^ n, pow_pos (by decide) _, bitsEquivFin n⟩

private def rankAxes (n : ℕ) : Ranking (Fin n → Axis) :=
  ⟨5 ^ n, pow_pos (by decide) _, finFunctionFinEquiv⟩

private def commutationProduct : CommutationCoins ≃ Bool × Fin 3 × Fin 3 × Bool × Bool × Bool where
  toFun c := (c.takeSecond, c.row, c.column, c.useColumn, c.consistent, c.secondMarginal)
  invFun
    | (b, r, c, l, t, m) => ⟨b, r, c, l, t, m⟩
  left_inv := by rintro ⟨b, r, c, l, t, m⟩; rfl
  right_inv := by rintro ⟨b, r, c, l, t, m⟩; rfl

private def rankThree := rankFin 3 (by decide)
private def rankFive := rankFin 5 (by decide)

private def rankCommutation : Ranking CommutationCoins :=
  (rankBool.prod (rankThree.prod (rankThree.prod (rankBool.prod (rankBool.prod rankBool))))).transport
    commutationProduct

private def rankConjugation : Ranking ConjugationCoins :=
  let dispatch := rankThree.prod (rankFive.prod (rankCommutation.prod (rankFin 4 (by decide))))
  let choice := rankBool.prod (rankThree.prod (rankBool.prod rankBool))
  (dispatch.prod choice).transport conjugationProduct

private def rankClifford (n : ℕ) : Ranking (CliffordCoins n) :=
  let dispatch := (rankFin 6 (by decide)).prod
    (rankFive.prod (rankThree.prod (rankThree.prod (rankThree.prod ((rankFin 2 (by decide)).prod rankFive)))))
  let bits := rankBool.prod (rankBool.prod (rankBool.prod (rankBool.prod (rankBool.prod rankBool))))
  let mask := rankQubits (n + 1)
  let words := mask.prod (mask.prod ((rankQubits n).prod ((rankAxes (n + 1)).prod mask)))
  (dispatch.prod (bits.prod (words.prod (rankCommutation.prod rankConjugation)))).transport (cliffordProduct n)

/-- The exact product of the protocol's finite random choices, with an explicit
mixed-radix indexing and decoding algorithm. -/
def sourceCoinCount : ℕ := (rankClifford 8).count

theorem sourceCoinCount_pos : 0 < sourceCoinCount := (rankClifford 8).count_pos

theorem sourceCoinCount_le : sourceCoinCount ≤ 2 ^ 120 := by decide

def sourceCoinEquiv : SourceTestCoins ≃ Fin sourceCoinCount := (rankClifford 8).equiv

theorem sourceCoinCount_eq_card : sourceCoinCount = Fintype.card SourceTestCoins := by
  simpa using (Fintype.card_congr sourceCoinEquiv).symm

/-- Use a fixed number of fair bits. Modulo reduction and mixed-radix decoding
are computable without enumerating the set of all joint coin choices. -/
def sampleSourceCoins (k : ℕ) (raw : Qubits k) : SourceTestCoins :=
  letI : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
  sourceCoinEquiv.symm (residueTicket (bitsEquivFin k raw))

private theorem sampleSourceCoins_fiber_card (k : ℕ) (c : SourceTestCoins) :
    letI : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
    Fintype.card {u : Qubits k // sampleSourceCoins k u = c} =
      Fintype.card {j : Fin (2 ^ k) // residueTicket j = sourceCoinEquiv c} := by
  letI : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
  let e := bitsEquivFin k
  let r : {u : Qubits k // sampleSourceCoins k u = c} ≃
      {j : Fin (2 ^ k) // residueTicket j = sourceCoinEquiv c} :=
    e.subtypeEquiv fun u => by
      change sourceCoinEquiv.symm (residueTicket (e u)) = c ↔ _
      rw [Equiv.symm_apply_eq]
  exact Fintype.card_congr r

/-- The fair-bit implementation differs from the ideal independent finite
choices by at most the established modulo-sampling total variation bound. -/
theorem sampleSourceCoins_totalVariation_le (k : ℕ) :
    (1 / 2 : ℝ) * (∑ c : SourceTestCoins,
      |(Fintype.card {u : Qubits k // sampleSourceCoins k u = c} : ℝ) / (2 ^ k : ℕ) -
        1 / Fintype.card SourceTestCoins|) ≤ (sourceCoinCount : ℝ) / (2 * 2 ^ k) := by
  classical
  letI : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
  rw [← sourceCoinCount_eq_card]
  simp only [sampleSourceCoins_fiber_card]
  let g (j : Fin sourceCoinCount) : ℝ :=
    |(Fintype.card {u : Fin (2 ^ k) // residueTicket u = j} : ℝ) / (2 ^ k : ℕ) - 1 / sourceCoinCount|
  change (1 / 2 : ℝ) * (∑ c, g (sourceCoinEquiv c)) ≤ _
  rw [sourceCoinEquiv.sum_comp g]
  exact residueTicket_totalVariation_le k sourceCoinCount

end QSampVerif.HNTest
