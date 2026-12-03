import Theorems.Lem_QSampVerif_GadgetPhysicalTree
import Theorems.Lem_QSampVerif_DistillationOuterCSSNode

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- The honest outer history has no measured-copy Pauli. -/
def noMeasuredPaulis (n : ℕ) : MeasuredPaulis n where
  x := 0
  z := 0
  x_survivor := rfl
  z_survivor := rfl

/-- All leaves in an honest tree are the ideal state. -/
def honestTree (n : ℕ) : (h : ℕ) → AcceptedCSSTree n h
  | 0 => .leaf none
  | h + 1 => .node (noMeasuredPaulis n) (fun _ => honestTree n h)

private theorem rawCSSBasis_smul {n : ℕ} (ψ : Copies n → ℂ) (c : ℂ)
    (u : Word n) (r : Reports n) :
    rawCSSBasis (fun x => c * ψ x) u r = c * rawCSSBasis ψ u r := by
  unfold rawCSSBasis binaryWalsh
  have he (x : Word n) : PauliBinary.sign (r 1 ⬝ᵥ x) * (c * ψ (Fin.cons u (Function.update r 1 x))) =
      c * (PauliBinary.sign (r 1 ⬝ᵥ x) * ψ (Fin.cons u (Function.update r 1 x))) := by ring
  simp only [he, ← Finset.mul_sum]
  ring

private theorem all_css_measurement {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (u : Word n) (r : Reports n) :
    rawCSSBasis (fun x : Copies n => ∏ j : Fin 4, cssAmplitudes V s (x j)) u r =
      cssAmplitudes V s u *
        (cssAmplitudes V s (r 0) * binaryWalsh (cssAmplitudes V s) (r 1) * cssAmplitudes V s (r 2)) := by
  let a := cssAmplitudes V s
  have he (y : Word n) :
      (∏ j : Fin 4, a ((Fin.cons u (Function.update r 1 y) : Copies n) j)) =
        (a u * a (r 0) * a (r 2)) * a y := by
    have hTuple : Fin.cons u (Function.update r 1 y) = ![u, r 0, y, r 2] := by
      funext j
      fin_cases j <;> simp [Function.update, Fin.isValue]
      rfl
    rw [hTuple]
    simp only [Fin.prod_univ_four]
    change a u * a (r 0) * a y * a (r 2) = _
    ring
  unfold rawCSSBasis
  change binaryWalsh (fun y => ∏ j : Fin 4, a ((Fin.cons u (Function.update r 1 y) : Copies n) j)) (r 1) =
    a u * (a (r 0) * binaryWalsh a (r 1) * a (r 2))
  simp only [he]
  change rawCSSBasis (fun x => (a u * a (r 0) * a (r 2)) * a (x 2)) u r = _
  rw [rawCSSBasis_smul]
  have hMid : rawCSSBasis (fun x : Copies n => a (x 2)) u r = binaryWalsh a (r 1) := by
    unfold rawCSSBasis
    congr 1
  rw [hMid]
  ring

noncomputable def honestReportAmplitude {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (r : Reports n) : ℂ :=
  cssAmplitudes V s (r 0) * binaryWalsh (cssAmplitudes V s) (r 1) * cssAmplitudes V s (r 2)

private theorem honestReportAmplitude_reject_eq_zero {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (r : Reports n) (h : ¬(r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)) :
    honestReportAmplitude V s r = 0 := by
  classical
  unfold honestReportAmplitude
  by_cases h0 : r 0 ∈ V
  · by_cases h2 : r 2 ∈ V
    · have h1 : r 1 ∉ cssPhaseStabilizers V := fun h1 => h ⟨h0,h1,h2⟩
      have he := binaryWalsh_css_character V s (0 : Word n) (r 1)
      simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul, add_zero, if_neg h1] at he
      simp only [he, mul_zero, zero_mul]
    · simp [cssAmplitudes, h2]
  · simp [cssAmplitudes, h0]

/-- Every physical test on an honest CSS node accepts on its support, and the
surviving state is unchanged on every branch, with the explicit report amplitude. -/
theorem acceptedHonestNode {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (coeff : Fin 4 → ℂ) (r : Reports n) (u : Word n) :
    acceptedNode V (noMeasuredPaulis n) (fun j x => cssAmplitudes V s x * coeff j) r u =
      cssAmplitudes V s u * ((∏ j, coeff j) * honestReportAmplitude V s r) := by
  classical
  let a := cssAmplitudes V s
  let c := ∏ j : Fin 4, coeff j
  have hTensor :
      ((fun x : Copies n => ∏ j : Fin 4, a (x j) * coeff j) ∘ transversalBackward) =
        fun x : Copies n => c * ∏ j : Fin 4, a (x j) := by
    funext x
    simp only [Function.comp_apply, Finset.prod_mul_distrib, fourCSS_ideal_transversalBackward, c, a, mul_comm]
  have hPauli (f : Copies n → ℂ) : pauliCopies (0 : Copies n) (0 : Copies n) f = f := by
    funext x
    simp [pauliCopies]
  unfold acceptedNode
  change acceptedPhysicalCSS V (pauliCopies (0 : Copies n) 0
    ((fun x : Copies n => ∏ j : Fin 4, a (x j) * coeff j) ∘ transversalBackward)) u r = _
  rw [hPauli, hTensor]
  unfold acceptedPhysicalCSS
  split
  · change rawCSSBasis (fun x : Copies n => c * ∏ j : Fin 4, a (x j)) u r = _
    rw [rawCSSBasis_smul, all_css_measurement]
    simp only [honestReportAmplitude, c]
    ring
  · rename_i h
    rw [honestReportAmplitude_reject_eq_zero V s r h, mul_zero, mul_zero]

/-- The complete strict CSS report law carries unit mass for a
normalized input ciphertext. -/
theorem honestReportAmplitude_weight {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1) :
    (∑ r, ‖honestReportAmplitude V s r‖ ^ 2) = 1 := by
  let a := cssAmplitudes V s
  have hWeight : (∑ x, ‖a x‖ ^ 2) = 1 := hNorm
  have hWalsh : (∑ r, ‖binaryWalsh a r‖ ^ 2) = 1 := by
    have hScale : TrapCode.plusTrapScale (Fin n) = plusTrapAmplitude n := by
      simp [TrapCode.plusTrapScale, plusTrapAmplitude]
    have h := TrapCode.fourier_preserves_weight (ι := Fin n) (Ref := Unit) (fun y _ => a y) ()
    simpa only [TrapCode.fourier, binaryWalsh, hScale, hWeight] using h
  let e : Word n × (Word n × Word n) ≃ Reports n :=
    { toFun := fun r => ![r.1,r.2.1,r.2.2]
      invFun := fun r => (r 0,r 1,r 2)
      left_inv := fun _ => rfl
      right_inv := fun r => by funext j; fin_cases j <;> rfl }
  rw [← Equiv.sum_comp e (fun r => ‖honestReportAmplitude V s r‖ ^ 2)]
  simp only [Fintype.sum_prod_type]
  change (∑ u : Word n, ∑ v : Word n, ∑ w : Word n,
    ‖a u * binaryWalsh a v * a w‖ ^ 2) = _
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  simp only [hWeight, mul_one]
  simp_rw [← Finset.mul_sum, hWalsh, mul_one, hWeight]

private theorem honestTree_clean_support {n : ℕ} (h : ℕ) :
    (honestTree n h).supportTree.rootBad = false := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change parentBad (fun _ : Fin 4 => (honestTree n h).supportTree.rootBad) = false
    simp [parentBad, ih]

private theorem honestTree_zero_count {n : ℕ} (h : ℕ) :
    (honestTree n h).supportTree.badLeafCount = 0 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp [honestTree, AcceptedCSSTree.supportTree, DistillationTree.badLeafCount, ih]

private theorem replacementLabels_zero {n : ℕ} (i : Fin 4) :
    replacementLabels i (0 : Copies n) (0 : Copies n) = (0,0) := by
  fin_cases i <;> rfl

private theorem honestTree_replacement {n : ℕ} (h : ℕ) :
    rootReplacement (honestTree n h) = (0,0) := by
  cases h with
  | zero => rfl
  | succ h =>
    change replacementLabels _ (0 : Copies n) (0 : Copies n) = _
    exact replacementLabels_zero _

/-- The unnormalized amplitude indexed by each complete honest report. -/
noncomputable def honestTreeReportAmplitude {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) :
    (h : ℕ) → TreeReports n h → ℂ
  | 0, _ => 1
  | h + 1, r => (∏ j, honestTreeReportAmplitude V s h (r.1 j)) * honestReportAmplitude V s r.2

private theorem honestTree_framed {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (h : ℕ) (r : TreeReports n h) :
    framedTree V s (honestTree n h) r = fun x => cssAmplitudes V s x * honestTreeReportAmplitude V s h r := by
  induction h with
  | zero => simp [framedTree, honestTree, honestTreeReportAmplitude]
  | succ h ih =>
    let bad := fun j : Fin 4 => (honestTree n h).supportTree.rootBad
    let coeff := fun j : Fin 4 => honestTreeReportAmplitude V s h (r.1 j)
    let children := fun j => framedTree V s (honestTree n h) (r.1 j)
    have hGood : parentBad bad = false := by simp [bad, honestTree_clean_support, parentBad]
    have hChild : children = fun j x => cssAmplitudes V s x * coeff j :=
      funext fun j => ih (r.1 j)
    have ha : acceptedNodeScalar V s (noMeasuredPaulis n) bad children r.2 =
        (∏ j, coeff j) * honestReportAmplitude V s r.2 := by
      unfold acceptedNodeScalar
      have hp : replacementLabels (selectedBadChild bad) (noMeasuredPaulis n).x (noMeasuredPaulis n).z = (0,0) :=
        replacementLabels_zero _
      rw [hp, hChild, acceptedHonestNode]
      change cssAmplitudes V s 0 * _ / s = _
      simp only [cssAmplitudes, V.zero_mem, if_true]
      rw [mul_comm, mul_div_cancel_right₀ _ hs]
    funext x
    change framedNode V s (noMeasuredPaulis n) bad children r.2 x = _
    simp only [framedNode, hGood, Bool.false_eq_true, ↓reduceIte, ha, honestTreeReportAmplitude, coeff]

theorem honestTreeReportAmplitude_weight {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1) (h : ℕ) :
    (∑ r : TreeReports n h, ‖honestTreeReportAmplitude V s h r‖ ^ 2) = 1 := by
  induction h with
  | zero =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | succ h ih =>
    change (∑ r : (Fin 4 → TreeReports n h) × Reports n,
      ‖(∏ j, honestTreeReportAmplitude V s h (r.1 j)) * honestReportAmplitude V s r.2‖ ^ 2) = 1
    rw [Fintype.sum_prod_type]
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, honestReportAmplitude_weight V s hNorm, mul_one]
    simp only [norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) r => ‖honestTreeReportAmplitude V s h r‖ ^ 2)]
    simp only [ih, Finset.prod_const_one]

/-- Every honest recursive CSS distillation accepts with probability one. -/
theorem honestTree_mass {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1) (h : ℕ) : treeMass V s (honestTree n h) = 1 := by
  unfold treeMass
  simp only [honestTree_framed V s hs, vectorWeight, norm_mul, mul_pow, ← Finset.sum_mul]
  have hOne := hNorm
  unfold vectorWeight at hOne
  simp only [hOne, one_mul]
  exact honestTreeReportAmplitude_weight V s hNorm h

private theorem honestTree_common {w : ℕ} (p : Fin w → Bool) (h : ℕ) :
    gadgetTreeCommon p (honestTree w h) = honestTree w h := by
  have hz : publicFrameMaskSwap p 0 0 = (0,0) := by simp [publicFrameMaskSwap]
  have hP : commonFramePaulis p (noMeasuredPaulis w) = noMeasuredPaulis w := by
    simp [commonFramePaulis, noMeasuredPaulis, hz]
    rfl
  induction h with
  | zero => rfl
  | succ k ih => simp only [honestTree, gadgetTreeCommon, hP, ih]

/-- In an honest execution there is no residual Pauli or frame phase at any
intermediate root, so its literal physical output can feed the next round. -/
theorem rawGadgetTreeRoot_honest_eq_framed {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) (h : ℕ)
    (r : TreeReports w h) :
    rawGadgetTreeRoot layout secret targetH (honestTree w h) r =
      framedGadgetTree layout secret targetH (honestTree w h) r := by
  let p := gadgetPublicPattern layout targetH
  cases h with
  | zero =>
    have he := rawGadgetTreeRoot_common layout secret targetH (honestTree w 0) r
    change mixedSingleWalsh (publicFrameSplit p) (rawGadgetTreeRoot layout secret targetH
      (honestTree w 0) r) = (1 : ℂ) • _ at he
    rw [one_smul] at he
    have ht := congrArg (mixedSingleWalsh (publicFrameSplit p)) he
    rw [mixedSingleWalsh_involutive] at ht
    exact ht
  | succ k =>
    have he := rawGadgetTreeRoot_node_frame layout secret targetH (noMeasuredPaulis w)
      (fun _ => honestTree w k) r
    have hc : gadgetTreeCommon (gadgetPublicPattern layout targetH)
        (.node (noMeasuredPaulis w) (fun _ => honestTree w k)) = honestTree w (k+1) :=
      honestTree_common _ _
    have hs : gadgetTreeFrameSign (gadgetPublicPattern layout targetH)
        (.node (noMeasuredPaulis w) (fun _ => honestTree w k)) = 1 := by
      simp [gadgetTreeFrameSign, noMeasuredPaulis, framePadSign]
    have hSign : framePadSign (gadgetPublicPattern layout targetH) (0,0) = 1 := by simp [framePadSign]
    have hPad : publicFrameMaskSwap (gadgetPublicPattern layout targetH) 0 0 = (0,0) := by
      simp [publicFrameMaskSwap]
    simp only [hc, honestTree_clean_support, Bool.false_eq_true, ↓reduceIte, hs,
      honestTree_replacement, hSign, one_mul, one_smul, hPad] at he
    funext x
    simpa only [honestTree, wordPadMatrix_apply, zero_dotProduct, PauliBinary.sign_zero, one_mul, add_zero] using
      congrFun he x

/-- The honest Bell/Hadamard gadget pair is retained exactly. This is the
physical mixed-basis output before the optional final free CNOT. -/
theorem honestGadgetTree_physical {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) (h : ℕ) :
    let T := honestTree w h
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
    (∑ r : TreeReports w h, vectorWeight (rawGadgetTreeRoot layout secret targetH T r)) = 1 ∧
      ∀ u y, (∑ r : TreeReports w h, rawGadgetTreeRoot layout secret targetH T r u *
        star (rawGadgetTreeRoot layout secret targetH T r y)) = ideal u * star (ideal y) := by
  dsimp only
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  have hNorm : vectorWeight (cssAmplitudes V s) = 1 := by
    change vectorWeight (cssAmplitudes (gadgetWholePairSpace layout secret targetH)
      (gadgetTreeScale v m targetH)) = 1
    unfold gadgetTreeScale
    rw [← gadgetWholePairAmplitudes_css]
    exact gadgetWholePair_normalized layout secret targetH
  have hs : s ≠ 0 := by
    intro hz
    simp [hz, vectorWeight, cssAmplitudes] at hNorm
  have hm := (rawGadgetTreeRoot_physical_mass layout secret targetH (honestTree w h)).1
  change _ = treeMass V s (gadgetTreeCommon (gadgetPublicPattern layout targetH) (honestTree w h)) at hm
  rw [honestTree_common, honestTree_mass V s hs hNorm h] at hm
  refine ⟨hm, fun u y => ?_⟩
  have hCount : (honestTree w h).supportTree.badLeafCount < 2 ^ h := by
    rw [honestTree_zero_count]
    positivity
  have he := (rawGadgetTreeRoot_density_below_threshold layout secret targetH (honestTree w h) hCount).1 u y
  change _ = _ * (↑(∑ r : TreeReports w h, vectorWeight
    (rawGadgetTreeRoot layout secret targetH (honestTree w h) r)) : ℂ) at he
  rw [hm, Complex.ofReal_one, mul_one, honestTree_common, honestTree_replacement] at he
  have hz : publicFrameMaskSwap (gadgetPublicPattern layout targetH) 0 0 = (0,0) := by
    simp [publicFrameMaskSwap]
  simpa only [hz, wordPadMatrix_apply, zero_dotProduct, PauliBinary.sign_zero, one_mul, add_zero] using he

end QSampVerif.Distillation
