import Theorems.Lem_QSampVerif_GadgetHonestCiphertext

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.Distillation

open scoped Matrix Classical

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- Execute the actual physical mixed-control tree with its original leaf pads
and per-node strict checks. The first copy remains quantum at each node. -/
noncomputable def honestMixedDistillationTree {w : ℕ} (pattern : Fin w → Bool) (check : Reports w → Prop)
    (physical : Word w → ℂ) : (h : ℕ) → LeafPads w h → TreeReports w h → Word w → ℂ
  | 0, k, _ => wordPadMatrix k *ᵥ physical
  | h+1, k, r =>
    let children := fun j : Fin 4 => (distillationTreePadEquiv pattern h (k j)).1
    let seed := fun x : Copies w => ∏ j, honestMixedDistillationTree pattern check physical h (k j) (r.1 j) (x j)
    acceptedDistillationPadded pattern check children seed r.2

theorem acceptedDistillationPadded_smul {w : ℕ} (p : Fin w → Bool) (check : Reports w → Prop)
    (k : Fin 4 → Key w) (c : ℂ) (seed : Copies w → ℂ) (r : Reports w) :
    acceptedDistillationPadded p check k (c • seed) r = c • acceptedDistillationPadded p check k seed r := by
  unfold acceptedDistillationPadded
  dsimp only
  split
  · funext u
    have h : (c • seed) ∘ mixedControlBackward (publicFrameSplit p) =
        c • (seed ∘ mixedControlBackward (publicFrameSplit p)) := rfl
    rw [h,Matrix.mulVec_smul]
    rfl
  · simp

private theorem honestMixedNode_decode {w : ℕ} (p : Fin w → Bool) (check : Reports w → Prop)
    (V : AddSubgroup (Word w)) (s : ℂ) (physical : Word w → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V s)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (r : Reports w) :
    acceptedDistillationBasis p check
      ((fun x : Copies w => ∏ j : Fin 4, physical (x j)) ∘ mixedControlBackward (publicFrameSplit p)) r =
        honestReportAmplitude V s r • physical := by
  let e := publicFrameSplit p
  let ψ : Copies w → ℂ := fun x => ∏ j : Fin 4, physical (x j)
  let out := acceptedDistillationBasis p check (ψ ∘ mixedControlBackward e) r
  have hRot : mixedSingleWalsh e out =
      honestReportAmplitude V s r • mixedSingleWalsh e physical := by
    rw [hFrame]
    have hCov : mixedFourWalsh e (ψ ∘ mixedControlBackward e) =
        (fun x : Copies w => ∏ j : Fin 4, cssAmplitudes V s (x j)) ∘ transversalBackward := by
      funext x
      rw [mixedFourWalsh_control_covariance]
      exact (mixedFourWalsh_product e (fun _ => physical) (transversalBackward x)).trans
        (Finset.prod_congr rfl (fun _ _ => congrFun hFrame _))
    have hNode : mixedSingleWalsh e out =
        acceptedNode V (noMeasuredPaulis w) (fun _ => cssAmplitudes V s) r := by
      funext x
      unfold out acceptedDistillationBasis acceptedNode acceptedPhysicalCSS
      have hNo (f : Copies w → ℂ) : pauliCopies (noMeasuredPaulis w).x (noMeasuredPaulis w).z f = f := by
        funext u
        simp [noMeasuredPaulis,pauliCopies]
      rw [hNo]
      by_cases hc : check r
      · rw [if_pos hc, if_pos ((hCheck r).mp hc),rawMixedMeasurement_frame e (publicSplit_dot p),hCov]
      · rw [if_neg hc, if_neg (fun hv => hc ((hCheck r).mpr hv))]
        simp [mixedSingleWalsh,binaryWalsh]
    rw [hNode]
    funext x
    simpa only [mul_one,Finset.prod_const_one,one_mul,Pi.smul_apply,smul_eq_mul,mul_comm] using
      acceptedHonestNode V s (fun _ => 1) r x
  change out = _
  rw [← mixedSingleWalsh_involutive e out,hRot,mixedSingleWalsh_smul,mixedSingleWalsh_involutive]

/-- Each checked mixed-basis node returns the same intended ciphertext,
with its propagated survivor key and the amplitude of its decoded report. -/
theorem honestMixedNode_factor {w : ℕ} (p : Fin w → Bool) (check : Reports w → Prop)
    (V : AddSubgroup (Word w)) (s : ℂ) (physical : Word w → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V s)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (k : Fin 4 → Key w) (r : Reports w) :
    let updated := distillationMixedKeySplit p k
    let d := decodeGadgetReport updated.2 r
    let seed := fun x : Copies w => ∏ j, (wordPadMatrix (k j) *ᵥ physical) (x j)
    ∃ c : ℂ, ‖c‖ = 1 ∧ acceptedDistillationPadded p check k seed r =
      (c * honestReportAmplitude V s d) • (wordPadMatrix updated.1 *ᵥ physical) := by
  dsimp only
  let seed := fun x : Copies w => ∏ j : Fin 4, physical (x j)
  have hk := product_pad (fun _ : Fin 4 => physical) k (fun _ => (1 : ℂ))
  simp only [one_smul,Finset.prod_const_one] at hk
  rw [hk]
  obtain ⟨c,hc,hA⟩ := acceptedDistillationPadded_factor p check k seed r
  refine ⟨c,hc,?_⟩
  rw [hA,honestMixedNode_decode p check V s physical hFrame hCheck,Matrix.mulVec_smul,smul_smul]

/-- Every original report branch gives the same root ciphertext with the
expected accepted CSS report amplitude and a unit pad-conjugation phase. -/
theorem honestMixedDistillationTree_factor {w : ℕ} (p : Fin w → Bool) (check : Reports w → Prop)
    (V : AddSubgroup (Word w)) (s : ℂ) (physical : Word w → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V s)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (h : ℕ) (k : LeafPads w h) (r : TreeReports w h) :
    let keys := distillationTreePadEquiv p h k
    let d := decodeTreeGadgetReports h keys.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧ honestMixedDistillationTree p check physical h k r =
      (c * honestTreeReportAmplitude V s h d) • (wordPadMatrix keys.1 *ᵥ physical) := by
  induction h with
  | zero =>
    refine ⟨1,norm_one,?_⟩
    change (wordPadMatrix k *ᵥ physical) = ((1 : ℂ) * 1) • (wordPadMatrix k *ᵥ physical)
    simp only [one_mul,one_smul]
  | succ h ih =>
    let keys := fun j : Fin 4 => distillationTreePadEquiv p h (k j)
    let live := fun j => (keys j).1
    let update := distillationMixedKeySplit p live
    let decoded := fun j : Fin 4 => decodeTreeGadgetReports h (keys j).2 (r.1 j)
    let d := decodeGadgetReport update.2 r.2
    let a := fun j => honestTreeReportAmplitude V s h (decoded j)
    choose c hc he using (fun j : Fin 4 => ih (k j) (r.1 j))
    obtain ⟨z,hz,hNode⟩ := honestMixedNode_factor p check V s physical hFrame hCheck live r.2
    refine ⟨(∏ j,c j) * z,by simp only [norm_mul,norm_prod,hc,hz,Finset.prod_const_one,mul_one],?_⟩
    have hChild : (fun x : Copies w => ∏ j, honestMixedDistillationTree p check physical h (k j) (r.1 j) (x j)) =
        (∏ j,c j * a j) • (fun x : Copies w => ∏ j, (wordPadMatrix (live j) *ᵥ physical) (x j)) := by
      funext x
      simp only [he,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
      rfl
    change acceptedDistillationPadded p check live _ r.2 =
      (((∏ j,c j) * z) * ((∏ j,a j) * honestReportAmplitude V s d)) • (wordPadMatrix update.1 *ᵥ physical)
    rw [hChild,acceptedDistillationPadded_smul,hNode,smul_smul]
    congr 1
    rw [Finset.prod_mul_distrib]
    ring

/-- The physical mixed-basis trial accepts with probability one and its
reported root pad encrypts exactly the original intended resource. -/
theorem honestMixedDistillationTree_output {w : ℕ} (p : Fin w → Bool) (check : Reports w → Prop)
    (V : AddSubgroup (Word w)) (s : ℂ) (physical : Word w → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V s)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1) (h : ℕ) (k : LeafPads w h) :
    let keys := distillationTreePadEquiv p h k
    let out := honestMixedDistillationTree p check physical h k
    let target := wordPadMatrix keys.1 *ᵥ physical
    (∑ r, vectorWeight (out r)) = 1 ∧
      ∀ a b, (∑ r, out r a * star (out r b)) = target a * star (target b) := by
  dsimp only
  let keys := distillationTreePadEquiv p h k
  let d := decodeTreeGadgetReports h keys.2
  let A := honestTreeReportAmplitude V s h
  let out := honestMixedDistillationTree p check physical h k
  let target := wordPadMatrix keys.1 *ᵥ physical
  have hCss : vectorWeight (cssAmplitudes V s) = 1 := by
    rw [← hFrame,mixedSingleWalsh_weight,hNorm]
  have hA : (∑ r, ‖A (d r)‖ ^ 2) = 1 := by
    rw [Equiv.sum_comp d (fun r => ‖A r‖ ^ 2)]
    exact honestTreeReportAmplitude_weight V s hCss h
  choose c hc he using (fun r => honestMixedDistillationTree_factor p check V s physical hFrame hCheck h k r)
  have hFactor (r : TreeReports w h) : out r = (c r * A (d r)) • target := he r
  constructor
  · change (∑ r, vectorWeight (out r)) = 1
    have hOne : vectorWeight target = 1 := (wordPad_weight _ _).trans hNorm
    simp only [hFactor,vectorWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,hc,one_mul,
      ← Finset.mul_sum,show (∑ x, ‖target x‖ ^ 2) = 1 from hOne,mul_one,hA]
  · intro a b
    change (∑ r, out r a * star (out r b)) = target a * star (target b)
    have hDyad (r : TreeReports w h) : out r a * star (out r b) =
        ((‖A (d r)‖ ^ 2 : ℝ) : ℂ) * (target a * star (target b)) := by
      let z := c r * A (d r)
      have hZ : z * star z = ((‖A (d r)‖ ^ 2 : ℝ) : ℂ) := by
        calc
          _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.sq_norm]; exact Complex.mul_conj _
          _ = _ := by simp only [z,norm_mul,hc,one_mul]
      rw [hFactor]
      change z * target a * star (z * target b) = _
      rw [← hZ,star_mul]
      ring
    simp only [hDyad, ← Finset.sum_mul,← Complex.ofReal_sum,hA,Complex.ofReal_one,one_mul]

end QSampVerif.Distillation
