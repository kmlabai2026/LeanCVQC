import Theorems.Lem_QSampVerif_NativePacketPauliSuffix

set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 9900

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection Distillation
open scoped Matrix Classical

noncomputable section

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Pad (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k
private abbrev Density (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- Expand an outer product of two finite coherent sums, retaining
every pair of ket and bra choices. -/
theorem nativeCoherentDyad_sum {A B C : Type*} [Fintype B] [Fintype C]
    (u : B → A → ℂ) (v : C → A → ℂ) :
    Matrix.vecMulVec (∑ b, u b) (star (∑ c, v c)) =
      ∑ b, ∑ c, Matrix.vecMulVec (u b) (star (v c)) := by
  ext i j
  simp only [Finset.sum_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_sum,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A pair of coherent source terms follows the same exact Pauli and
copied decoded choices, with independent finite Fourier choices on
its two sides. The final branch keeps the pair's cross density. -/
def nativeCoherentFramedSuffix {n : ℕ} {L R : ℕ → Type*} {B C : Type*} [Fintype B] [Fintype C]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (Word m k))
    (left : ∀ k, L k → Pad m k → Word m k → B → L (k+1))
    (right : ∀ k, R k → Pad m k → Word m k → C → R (k+1))
    (finish : ∀ k, L k → R k → Density n) : (k h : ℕ) → L k → R k → Density n
  | k,0,u,v => finish k u v
  | k,h+1,u,v => ∑ q : Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C,
      nativeCoherentFramedSuffix m accept left right finish (k+1) h (left k u q y b) (right k v q y c)

/-- Exact local coherent physical averages compose in the original raw
chronology. Both sides use the same actual native continuation, so this
identity preserves every cross term and every private check. -/
theorem nativeCoherentFramedSuffix_eq_physical {n : ℕ} {L R : ℕ → Type*} {B C : Type*} [Fintype B] [Fintype C]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word m k) (accept : ∀ k, Finset (Word m k))
    (left : ∀ k, L k → Pad m k → Word m k → B → L (k+1))
    (right : ∀ k, R k → Pad m k → Word m k → C → R (k+1))
    (seed : ∀ k h, FutureUseMasks m k h → L k → R k → Density n) (limit : ℕ)
    (hLocal : ∀ k h, k+1+h ≤ limit → ∀ (tail : FutureUseMasks m (k+1) h) (u : L k) (v : R k),
      (Fintype.card (Pad m k) : ℂ)⁻¹ • (∑ p : Pad m k,
        if select k (raw k)+p.1 ∈ accept k then
          physicalConjugation (answerOperator (step k) (msg k) (raw k)) (seed k (h+1) (p,tail) u v) else 0) =
      ∑ q : Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C,
        seed (k+1) h tail (left k u q y b) (right k v q y c))
    (k h : ℕ) (hk : k+h ≤ limit) (u : L k) (v : R k) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h,
        nativePacketPhysicalSuffix m step msg raw select accept k h tape (seed k h tape u v)) =
    nativeCoherentFramedSuffix m accept left right (fun j => seed j 0 ()) k h u v := by
  induction h generalizing k with
  | zero =>
    change (Fintype.card Unit : ℂ)⁻¹ • (∑ tape : Unit, seed k 0 tape u v) = seed k 0 () u v
    simp
  | succ h ih =>
    let Tail := FutureUseMasks m (k+1) h
    let F (t : Tail) := nativePacketPhysicalSuffix m step msg raw select accept (k+1) h t
    let A := answerOperator (step k) (msg k) (raw k)
    let E (p : Pad m k) (t : Tail) :=
      if select k (raw k)+p.1 ∈ accept k then physicalConjugation A (seed k (h+1) (p,t) u v) else 0
    let Q (t : Tail) (q : Pad m k) (y : Word m k) (b : B) (c : C) :=
      F t (seed (k+1) h t (left k u q y b) (right k v q y c))
    have hStep (p : Pad m k) (t : Tail) :
        nativePacketPhysicalSuffix m step msg raw select accept k (h+1) (p,t) (seed k (h+1) (p,t) u v) =
          F t (E p t) := by
      change (if select k (raw k)+p.1 ∈ accept k then (F t).comp (physicalConjugation A) else 0)
        (seed k (h+1) (p,t) u v) = F t (E p t)
      by_cases hp : select k (raw k)+p.1 ∈ accept k
      · simp only [hp,if_true,LinearMap.comp_apply,E]
      · simp only [hp,if_false,LinearMap.zero_apply,E,map_zero]
    have hCard : (Fintype.card (FutureUseMasks m k (h+1)) : ℂ) =
        (Fintype.card (Pad m k) : ℂ) * (Fintype.card Tail : ℂ) := by
      change (Fintype.card (Pad m k × Tail) : ℂ) = _
      rw [Fintype.card_prod,Nat.cast_mul]
    rw [hCard,mul_inv_rev]
    change ((_ * _) : ℂ) • (∑ tape : Pad m k × Tail, _) = _
    rw [Fintype.sum_prod_type]
    simp only [hStep]
    rw [Finset.sum_comm,← smul_smul]
    let pScale := (Fintype.card (Pad m k) : ℂ)⁻¹
    let tScale := (Fintype.card Tail : ℂ)⁻¹
    have hOne (t : Tail) : pScale • (∑ p : Pad m k, F t (E p t)) =
        ∑ q : Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C, Q t q y b c := by
      simp only [← map_sum,← map_smul,pScale,Q]
      rw [hLocal k h (by omega) t u v]
    have hAll : pScale • (∑ t : Tail, ∑ p : Pad m k, F t (E p t)) =
        ∑ q : Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C, ∑ t : Tail, Q t q y b c := by
      calc
        _ = ∑ t : Tail, pScale • (∑ p : Pad m k, F t (E p t)) := Finset.smul_sum ..
        _ = ∑ t : Tail, ∑ q : Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C, Q t q y b c :=
          Finset.sum_congr rfl (fun t _ => hOne t)
        _ = _ := by
          rw [Finset.sum_comm (s := (Finset.univ : Finset Tail))]
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_comm (s := (Finset.univ : Finset Tail))]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_comm (s := (Finset.univ : Finset Tail))]
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm
    rw [hAll]
    change tScale • (∑ q : Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C, ∑ t : Tail, Q t q y b c) =
      ∑ q : Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C,
        nativeCoherentFramedSuffix m accept left right (fun j => seed j 0 ()) (k+1) h
          (left k u q y b) (right k v q y c)
    simp only [Finset.smul_sum (s := (Finset.univ : Finset (Pad m k))),
      Finset.smul_sum (s := accept k),Finset.smul_sum (s := (Finset.univ : Finset B)),
      Finset.smul_sum (s := (Finset.univ : Finset C))]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl (fun c _ => ih (k+1) (by omega) (left k u q y b) (right k v q y c))

end

end QSampVerif.NativeFixedTranscript
