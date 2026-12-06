import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceConjugatedEntry
import Theorems.Lem_QSampVerif_RSPIdealRoutedComputation

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement Distillation
open scoped Classical Matrix Kronecker

noncomputable section

/-- The oriented source label has the same original normalized
amplitude, with entrywise conjugation in the opposite orientation. -/
def nativeOrientedLabelKet (s : Bool) (lab : Axis × Bool) : Bool → ℂ :=
  if s then star (sourceTagAmplitude lab) else sourceTagAmplitude lab

private theorem dyad_mapStar {A : Type*} (u v : A → ℂ) :
    (Matrix.vecMulVec u (star v)).map star = Matrix.vecMulVec (star u) (star (star v)) := by
  ext x y
  simp only [Matrix.map_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_mul,star_star,mul_comm]

/-- The original checked source label density is the dyad of its
actual pure oriented state. -/
theorem nativeOrientedLabelKet_density (s : Bool) (lab : Axis × Bool) :
    amplitudeDensity (nativeOrientedLabelKet s lab) = orientedSourceTagState s lab := by
  cases s
  · exact sourceTagAmplitude_density lab
  · change Matrix.vecMulVec (star (sourceTagAmplitude lab)) (star (star (sourceTagAmplitude lab))) =
      (sourceTagState lab).map star
    rw [← sourceTagAmplitude_density lab,dyad_mapStar]

/-- Each normalized oriented checked label spends unit source norm. -/
theorem nativeOrientedLabelKet_bornWeight (s : Bool) (lab : Axis × Bool) :
    bornWeight (nativeOrientedLabelKet s lab) = 1 := by
  cases s
  · exact sourceTagAmplitude_bornWeight lab.1 lab.2
  · change bornWeight (star (sourceTagAmplitude lab)) = 1
    have h : bornWeight (star (sourceTagAmplitude lab)) = bornWeight (sourceTagAmplitude lab) := by
      simp only [bornWeight,Pi.star_apply,norm_star]
    exact h.trans (sourceTagAmplitude_bornWeight lab.1 lab.2)

private theorem orientedTagProduct_density {I : Type*} [Fintype I] (v : I → Bool → ℂ) :
    orientationProduct (fun i => amplitudeDensity (v i)) = amplitudeDensity (fun x : I → Bool => ∏ i, v i (x i)) := by
  ext x y
  simp only [orientationProduct,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.of_apply,
    star_prod,Finset.prod_mul_distrib]

private theorem orientedTagProduct_norm {I : Type*} [Fintype I] [DecidableEq I] (v : I → Bool → ℂ)
    (h : ∀ i, bornWeight (v i) = 1) : bornWeight (fun x : I → Bool => ∏ i, v i (x i)) = 1 := by
  unfold bornWeight
  simp_rw [norm_prod,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i b => ‖v i b‖^2)]
  change (∏ i, bornWeight (v i)) = 1
  simp only [h,Finset.prod_const_one]

private theorem spectatorPairDensity {A B : Type*} (u : A → ℂ) (v : B → ℂ) :
    amplitudeDensity u ⊗ₖ amplitudeDensity v = amplitudeDensity (fun p : A × B => u p.1 * v p.2) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [amplitudeDensity,Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_mul]
  ring

private theorem spectatorPairNorm {A B : Type*} [Fintype A] [Fintype B] (u : A → ℂ) (v : B → ℂ) :
    bornWeight (fun p : A × B => u p.1 * v p.2) = bornWeight u * bornWeight v := by
  simp only [bornWeight,Fintype.sum_prod_type,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]

variable {r n m : ℕ} [NeZero r]

/-- The untouched source spectator carries every unused computation
label, the original input and all checked tag labels. -/
def nativeSourceGraphSpectatorKet
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (ψ₀ : QState n) :
    Qubits (r*r-m) × (Qubits n × (RSPTagVertex r × Fin 8 → Bool)) → ℂ :=
  let addr := nativeSourceGraphPrefixAddresses hFit
  let comp (i : Fin (r*r-m)) :=
    let v := addr (.inr i)
    nativeOrientedLabelKet (if v ∈ marks then s v else nativeSourceMajority r marks s) (label v 0)
  let tag (p : RSPTagVertex r × Fin 8) := nativeOrientedLabelKet (s p.1) (label p.1 p.2.succ)
  fun p => (∏ i, comp i (p.1 i)) * (ψ₀ p.2.1 * ∏ j, tag j (p.2.2 j))

/-- Replacing the first computation descriptions on the graph prefix
preserves the original spectator, which reads the computation labels
beyond the graph and all original checked tag labels. -/
theorem nativeSourceGraphSpectatorKet_congr
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool)
    (left right : RSPTagVertex r → Fin 9 → Axis × Bool) (ψ₀ : QState n)
    (hUnused : ∀ i : Fin (r*r-m),
      let v := nativeSourceGraphPrefixAddresses hFit (.inr i)
      left v 0 = right v 0)
    (hTag : ∀ v (j : Fin 8), left v j.succ = right v j.succ) :
    nativeSourceGraphSpectatorKet hFit marks s left ψ₀ = nativeSourceGraphSpectatorKet hFit marks s right ψ₀ := by
  funext p
  unfold nativeSourceGraphSpectatorKet
  simp only [hUnused,hTag]

/-- The exact original source graph reference is a normalized pure
spectator when the original source prover starts in a normalized ket.
Private computation pads appear only in the explicitly retained graph. -/
theorem nativeSourceGraphSpectatorKet_density_norm
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (ψ₀ : QState n) (hψ : bornWeight ψ₀ = 1) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let comp := orientationProduct (fun i : Fin (r*r-m) => nativeSourceMajorityComputation r marks s
      (fun v => label v 0) (addr (.inr i)))
    let tag := orientationProduct (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (label p.1 p.2.succ))
    let η := nativeSourceGraphSpectatorKet hFit marks s label ψ₀
    comp ⊗ₖ (amplitudeDensity ψ₀ ⊗ₖ tag) = amplitudeDensity η ∧ bornWeight η = 1 := by
  intro addr comp tag η
  let compState (i : Fin (r*r-m)) :=
    let v := addr (.inr i)
    nativeOrientedLabelKet (if v ∈ marks then s v else nativeSourceMajority r marks s) (label v 0)
  let tagState (p : RSPTagVertex r × Fin 8) := nativeOrientedLabelKet (s p.1) (label p.1 p.2.succ)
  let χ (x : Qubits (r*r-m)) := ∏ i, compState i (x i)
  let ω (y : RSPTagVertex r × Fin 8 → Bool) := ∏ i, tagState i (y i)
  have hc : comp = amplitudeDensity χ := by
    change orientationProduct (fun i => _) = _
    have h (i : Fin (r*r-m)) := nativeOrientedLabelKet_density
      (if addr (.inr i) ∈ marks then s (addr (.inr i)) else nativeSourceMajority r marks s) (label (addr (.inr i)) 0)
    simp only [nativeSourceMajorityComputation,← h]
    exact orientedTagProduct_density compState
  have ht : tag = amplitudeDensity ω := by
    simp only [tag,← nativeOrientedLabelKet_density]
    exact orientedTagProduct_density tagState
  have hNormC : bornWeight χ = 1 := orientedTagProduct_norm compState (fun _ => nativeOrientedLabelKet_bornWeight _ _)
  have hNormT : bornWeight ω = 1 := orientedTagProduct_norm tagState (fun _ => nativeOrientedLabelKet_bornWeight _ _)
  constructor
  · rw [hc,ht,spectatorPairDensity,spectatorPairDensity]
    rfl
  · let β (p : Qubits n × (RSPTagVertex r × Fin 8 → Bool)) := ψ₀ p.1 * ω p.2
    have hAux : bornWeight β = 1 := (spectatorPairNorm ψ₀ ω).trans (by rw [hψ,hNormT,mul_one])
    exact (spectatorPairNorm χ β).trans (by rw [hNormC,hAux,mul_one])

end

end QSampVerif.HNTest.NativeLabel
