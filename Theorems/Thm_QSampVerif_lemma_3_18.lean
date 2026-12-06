import Mathlib
import Solutions.Sol_QSampVerif_lemma_3_18

set_option autoImplicit false

namespace QSampVerif

open MeasureTheory ProbabilityTheory

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Lemma 3.18 (Exponential supermartingale bound), (42), p.22 (PDF 23).

Let `(B_n, D_n)_{n=0}^N` be adapted real processes with `B₀ = D₀ = 0`, let `s, v ≥ 0` and let
deterministic `c_n > 0` satisfy
`E[e^{s(B_n − B_{n−1}) − v(D_n − D_{n−1})} | F_{n−1}] ≤ c_n` for `1 ≤ n ≤ N`. Then
`M_n = e^{s B_n − v D_n} / ∏_{i=1}^n c_i` is a nonnegative supermartingale (`0 ≤ n ≤ N`), and for
every `h ∈ ℝ` and every terminal event `A ⊆ {D_N ≤ h}`,
`E[e^{s B_N} 1_A] ≤ e^{v h} ∏_{n=1}^N c_n`.

**Formalization Note.** The process `M` lives on `0 ≤ n ≤ N`; it is stated as Mathlib's
`Supermartingale` for the process stopped at `N` (`M_{min(n,N)}`), which includes integrability
and adaptedness. The conditional expectation in the hypothesis presupposes integrability of the
exponential increment, stated as a hypothesis. (42) is stated with the lower Lebesgue integral,
so that it holds without an integrability side condition. -/
theorem lemma_3_18 {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (N : ℕ) (B D : ℕ → Ω → ℝ)
    (hB : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (B n))
    (hD : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (D n))
    (hB0 : B 0 = 0) (hD0 : D 0 = 0) (s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (c : ℕ → ℝ)
    (hc : ∀ n, 1 ≤ n → n ≤ N → 0 < c n)
    (hint : ∀ n, 1 ≤ n → n ≤ N →
      Integrable (fun ω => Real.exp (s * (B n ω - B (n - 1) ω) - v * (D n ω - D (n - 1) ω))) P)
    (hinc : ∀ n, 1 ≤ n → n ≤ N →
      P[fun ω => Real.exp (s * (B n ω - B (n - 1) ω) - v * (D n ω - D (n - 1) ω)) | ℱ (n - 1)]
        ≤ᵐ[P] fun _ => c n) :
    ((∀ n ω, 0 ≤ Real.exp (s * B (min n N) ω - v * D (min n N) ω) /
        ∏ i ∈ Finset.Icc 1 (min n N), c i) ∧
      Supermartingale (fun n ω => Real.exp (s * B (min n N) ω - v * D (min n N) ω) /
        ∏ i ∈ Finset.Icc 1 (min n N), c i) ℱ P) ∧
    ∀ (h : ℝ) (A : Set Ω), MeasurableSet[ℱ N] A → A ⊆ {ω | D N ω ≤ h} →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * B N ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (v * h) * ∏ n ∈ Finset.Icc 1 N, c n) :=
  VerifiedMilestones.lemma_3_18 P ℱ N B D hB hD hB0 hD0 s v hs hv c hc hint hinc

end QSampVerif
