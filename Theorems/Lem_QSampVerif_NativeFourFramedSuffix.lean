import Theorems.Lem_QSampVerif_NativeFourLiveKraus
import Theorems.Lem_QSampVerif_NativePacketPauliSuffix

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8800

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Matrix Classical

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Key (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k
private abbrev Density (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- Logical survivor and ciphertext changes can be applied together after
one accepted Four twirl. Each physical raw report is fixed at its own
original position; only private Pauli and clear refinements are summed. -/
noncomputable def nativeFourFramedSuffix {n : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (Word m k))
    (Gnext : ∀ k, Matrix (Qubits n) (C k) ℂ → S k → Key m k → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → Key m k → Word m k → S (k+1))
    (finish : ∀ k, S k → C k → ℂ) :
    (k h : ℕ) → Matrix (Qubits n) (C k) ℂ → S k → Density n
  | k,0,G,ψ => amplitudeDensity (G *ᵥ finish k ψ)
  | k,h+1,G,ψ => ∑ q : Key m k, ∑ y ∈ accept k,
      nativeFourFramedSuffix m accept Gnext clear finish (k+1) h (Gnext k G ψ q) (clear k ψ q y)

private theorem fourFramed_conjugation_dyad {n : ℕ} (A : Density n) (ψ : QState n) :
    physicalConjugation A (amplitudeDensity ψ) = amplitudeDensity (A *ᵥ ψ) := by
  change A * Matrix.vecMulVec ψ (star ψ) * Aᴴ = _
  rw [amplitudeDensity,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- Local mixed Four Kraus equalities compose along the exact original
native raw suffix. Keeping the entire residual and clear branch in the
induction retains the other trees and every still-encrypted resource. -/
theorem nativeFourFramedSuffix_eq_original {n : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word m k)
    (accept : ∀ k, Finset (Word m k))
    (Gnext : ∀ k, Matrix (Qubits n) (C k) ℂ → S k → Key m k → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → Key m k → Word m k → S (k+1))
    (seed : ∀ k h, FutureUseMasks m k h → S k → C k → ℂ) (limit : ℕ)
    (hLocal : ∀ k h, k+1+h ≤ limit → ∀ (tail : FutureUseMasks m (k+1) h) (G : Matrix (Qubits n) (C k) ℂ) (ψ : S k),
      (Fintype.card (Key m k) : ℂ)⁻¹ • (∑ p : Key m k,
        if select k (raw k)+p.1 ∈ accept k then
          amplitudeDensity (answerOperator (step k) (msg k) (raw k) *ᵥ (G *ᵥ seed k (h+1) (p,tail) ψ))
        else 0) =
      ∑ q : Key m k, ∑ y ∈ accept k,
        amplitudeDensity (Gnext k G ψ q *ᵥ seed (k+1) h tail (clear k ψ q y)))
    (k h : ℕ) (hk : k+h ≤ limit) (G : Matrix (Qubits n) (C k) ℂ) (ψ : S k) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h, nativePacketPhysicalSuffix m step msg raw select accept k h tape
        (amplitudeDensity (G *ᵥ seed k h tape ψ))) =
    nativeFourFramedSuffix m accept Gnext clear (fun j => seed j 0 ()) k h G ψ := by
  induction h generalizing k with
  | zero =>
    change (Fintype.card Unit : ℂ)⁻¹ •
      (∑ tape : Unit, amplitudeDensity (G *ᵥ seed k 0 tape ψ)) = amplitudeDensity (G *ᵥ seed k 0 () ψ)
    simp
  | succ h ih =>
    let Tail := FutureUseMasks m (k+1) h
    let L (t : Tail) := nativePacketPhysicalSuffix m step msg raw select accept (k+1) h t
    let A := answerOperator (step k) (msg k) (raw k)
    let E (p : Key m k) (t : Tail) :=
      if select k (raw k)+p.1 ∈ accept k then amplitudeDensity (A *ᵥ (G *ᵥ seed k (h+1) (p,t) ψ)) else 0
    let Q (t : Tail) (q : Key m k) (y : Word m k) :=
      L t (amplitudeDensity (Gnext k G ψ q *ᵥ seed (k+1) h t (clear k ψ q y)))
    have hStep (p : Key m k) (t : Tail) :
        nativePacketPhysicalSuffix m step msg raw select accept k (h+1) (p,t)
          (amplitudeDensity (G *ᵥ seed k (h+1) (p,t) ψ)) = L t (E p t) := by
      change (if select k (raw k)+p.1 ∈ accept k then (L t).comp (physicalConjugation A) else 0)
        (amplitudeDensity (G *ᵥ seed k (h+1) (p,t) ψ)) = L t (E p t)
      by_cases hp : select k (raw k)+p.1 ∈ accept k
      · simp only [hp,if_true,LinearMap.comp_apply,fourFramed_conjugation_dyad,E,L,A]
      · simp only [hp,if_false,LinearMap.zero_apply,E,map_zero]
    have hExpand : (Fintype.card (FutureUseMasks m k (h+1)) : ℂ) =
        (Fintype.card (Key m k) : ℂ) * (Fintype.card Tail : ℂ) := by
      change (Fintype.card (Key m k × Tail) : ℂ) = _
      rw [Fintype.card_prod,Nat.cast_mul]
    rw [hExpand,mul_inv_rev]
    change ((_ * _) : ℂ) • (∑ tape : Key m k × Tail, _) = _
    rw [Fintype.sum_prod_type]
    simp only [hStep]
    rw [Finset.sum_comm,← smul_smul]
    let pScale := (Fintype.card (Key m k) : ℂ)⁻¹
    let tScale := (Fintype.card Tail : ℂ)⁻¹
    have hOne (t : Tail) : pScale • (∑ p : Key m k, L t (E p t)) = ∑ q : Key m k, ∑ y ∈ accept k, Q t q y := by
      simp only [← map_sum,← map_smul,pScale,Q]
      rw [hLocal k h (by omega) t G ψ]
    have hAll : pScale • (∑ t : Tail, ∑ p : Key m k, L t (E p t)) =
        ∑ q : Key m k, ∑ y ∈ accept k, ∑ t : Tail, Q t q y := by
      calc
        _ = ∑ t : Tail, pScale • (∑ p : Key m k, L t (E p t)) := Finset.smul_sum ..
        _ = ∑ t : Tail, ∑ q : Key m k, ∑ y ∈ accept k, Q t q y := Finset.sum_congr rfl (fun t _ => hOne t)
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          exact Finset.sum_comm
    rw [hAll]
    change tScale • (∑ q : Key m k, ∑ y ∈ accept k, ∑ t : Tail, Q t q y) =
      ∑ q : Key m k, ∑ y ∈ accept k,
        nativeFourFramedSuffix m accept Gnext clear (fun j => seed j 0 ()) (k+1) h (Gnext k G ψ q) (clear k ψ q y)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun y _ => ih (k+1) (by omega) (Gnext k G ψ q) (clear k ψ q y))

end QSampVerif.Distillation
