import Theorems.Lem_QSampVerif_DistillationHadamardFrame

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Measured (n : ℕ) := Fin 3 → Word n

/-- Insert an arbitrary faulty vector on a single input, retaining the honest vectors on the
other three copies. -/
noncomputable def oneFaultInput {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (badCopy : Fin 4) (bad : Word n → ℂ) (x : Copies n) : ℂ :=
  ∏ j : Fin 4, if j = badCopy then bad (x j) else cssAmplitudes V s (x j)

/-- Apply one binary Pauli per copy to a joint four-copy amplitude vector. -/
def pauliCopies {n : ℕ} (a z : Copies n) (ψ : Copies n → ℂ) (x : Copies n) : ℂ :=
  (∏ j : Fin 4, PauliBinary.sign (z j ⬝ᵥ (x j + a j))) * ψ (x + a)

/-- The accepted amplitude in the physical outcome basis. Copies 2 and 4 are read in Z,
and copy 3 in X. The first copy remains quantum. -/
noncomputable def acceptedPhysicalCSS {n : ℕ} (V : AddSubgroup (Word n)) (ψ : Copies n → ℂ)
    (u : Word n) (v : Measured n) : ℂ :=
  open Classical in
  if v 0 ∈ V ∧ v 1 ∈ cssPhaseStabilizers V ∧ v 2 ∈ V then
    binaryWalsh (fun y => ψ (Fin.cons u (Function.update v 1 y))) (v 1)
  else 0

private theorem word_add_self {n : ℕ} (x : Word n) : x + x = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x j)

private theorem pauli_css_compose {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (a z b w x : Word n) :
    PauliBinary.sign (w ⬝ᵥ (x + b)) * cssWithPauli V s a z (x + b) =
      PauliBinary.sign (w ⬝ᵥ a) * cssWithPauli V s (a + b) (z + w) x := by
  unfold cssWithPauli
  have he : x + b + a = x + (a + b) := by abel
  have hCancel : a + (x + b + a) = x + b := by
    calc
      _ = x + b + (a + a) := by abel
      _ = _ := by rw [word_add_self, add_zero]
  have hPhase : w ⬝ᵥ (x + b) + z ⬝ᵥ (x + b + a) =
      w ⬝ᵥ a + (z + w) ⬝ᵥ (x + (a + b)) := by
    have hw : w ⬝ᵥ (x + b) = w ⬝ᵥ a + w ⬝ᵥ (x + b + a) := by
      rw [← dotProduct_add, hCancel]
    rw [← he, add_dotProduct, hw]
    abel
  rw [← he]
  simp only [← mul_assoc, ← PauliBinary.sign_add]
  rw [hPhase, he]

private theorem pauliCopies_fourCSS {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (a z b w : Copies n) :
    pauliCopies b w (fourCSSWithPauli V s a z) =
      fun x => (∏ j : Fin 4, PauliBinary.sign (w j ⬝ᵥ (a j))) *
        fourCSSWithPauli V s (a + b) (z + w) x := by
  funext x
  simp only [pauliCopies, fourCSSWithPauli, ← Finset.prod_mul_distrib, Pi.add_apply]
  exact Finset.prod_congr rfl (fun j _ => pauli_css_compose V s _ _ _ _ _)

private theorem oneFaultInput_withPauli {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (i : Fin 4) (a z : Word n) :
    oneFaultInput V s i (cssWithPauli V s a z) =
      fourCSSWithPauli V s (oneCopy i a) (oneCopy i z) := by
  funext x
  unfold oneFaultInput fourCSSWithPauli
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i <;>
    simp [oneCopy, hj, cssWithPauli]

private theorem binaryWalsh_mul_const {n : ℕ} (c : ℂ) (f : Word n → ℂ) (y : Word n) :
    binaryWalsh (fun x => c * f x) y = c * binaryWalsh f y := by
  unfold binaryWalsh
  calc
    _ = plusTrapAmplitude n * ∑ x : Word n, c * (PauliBinary.sign (y ⬝ᵥ x) * f x) := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem acceptedPhysicalCSS_mul_const {n : ℕ} (V : AddSubgroup (Word n)) (c : ℂ) (ψ : Copies n → ℂ)
    (u : Word n) (v : Measured n) :
    acceptedPhysicalCSS V (fun y => c * ψ y) u v = c * acceptedPhysicalCSS V ψ u v := by
  unfold acceptedPhysicalCSS
  split <;> simp [binaryWalsh_mul_const]

private theorem acceptedPhysicalCSS_fourCSS {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (a z : Copies n) (u : Word n) (v : Measured n) :
    acceptedPhysicalCSS V (fourCSSWithPauli V s a z) u v =
      cssWithPauli V s (a 0) (z 0) u *
      cssCheckZ V (cssWithPauli V s (a 1) (z 1)) (v 0) *
      binaryWalsh (cssCheckX V (cssWithPauli V s (a 2) (z 2))) (v 1) *
      cssCheckZ V (cssWithPauli V s (a 3) (z 3)) (v 2) := by
  classical
  let c := cssWithPauli V s (a 0) (z 0) u * cssWithPauli V s (a 1) (z 1) (v 0) *
    cssWithPauli V s (a 3) (z 3) (v 2)
  have hFactor : (fun y => fourCSSWithPauli V s a z (Fin.cons u (Function.update v 1 y))) =
      fun y => c * cssWithPauli V s (a 2) (z 2) y := by
    funext y
    unfold fourCSSWithPauli
    rw [Fin.prod_univ_four]
    change cssWithPauli V s (a 0) (z 0) u *
      cssWithPauli V s (a 1) (z 1) (Function.update v 1 y 0) *
      cssWithPauli V s (a 2) (z 2) (Function.update v 1 y 1) *
      cssWithPauli V s (a 3) (z 3) (Function.update v 1 y 2) = _
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), c]
    ring
  rw [acceptedPhysicalCSS, hFactor, binaryWalsh_mul_const, binaryWalsh_cssCheckX_withPauli]
  unfold cssCheckZ
  dsimp only [c]
  by_cases h₁ : v 0 ∈ V <;> by_cases h₂ : v 1 ∈ cssPhaseStabilizers V <;>
    by_cases h₃ : v 2 ∈ V
  all_goals simp [h₁, h₂, h₃]
  all_goals ring

private theorem cssOneBadComponent_measured {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (i : Fin 4) (a z : Word n) (qx qz : Copies n) (u : Word n) (v : Measured n) :
    let ax := propagateXLabels (oneCopy i a) + qx
    let az := propagateZLabels (oneCopy i z) + qz
    qx 0 = 0 → qz 0 = 0 →
    acceptedPhysicalCSS V (fourCSSWithPauli V s ax az) u v =
      binaryWalsh (fun y => cssOneBadComponent V s i a z qx qz u (Function.update v 1 y)) (v 1) := by
  dsimp only
  intro hqx hqz
  let ax := propagateXLabels (oneCopy i a)
  let az := propagateZLabels (oneCopy i z)
  rw [acceptedPhysicalCSS_fourCSS]
  simp only [Pi.add_apply, hqx, hqz, add_zero]
  let c := cssWithPauli V s (ax 0) (az 0) u *
    cssCheckZ V (cssWithPauli V s (ax 1 + qx 1) (az 1 + qz 1)) (v 0) *
    cssCheckZ V (cssWithPauli V s (ax 3 + qx 3) (az 3 + qz 3)) (v 2)
  have hFactor : (fun y => cssOneBadComponent V s i a z qx qz u (Function.update v 1 y)) =
      fun y => c * cssCheckX V (cssWithPauli V s (ax 2 + qx 2) (az 2 + qz 2)) y := by
    funext y
    simp only [cssOneBadComponent, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), c, ax, az]
    ring
  rw [hFactor, binaryWalsh_mul_const]
  dsimp only [c, ax, az]
  ring

/-- The physical one-bad branch factors through the paper's output Pauli for a single Pauli
component, with the actual three CNOTs and the three checked measurement bases. -/
theorem physicalCSS_oneBad_pauli {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (i : Fin 4) (a z : Word n) (qx qz : Copies n) (hx : qx 0 = 0) (hz : qz 0 = 0) :
    let r := replacementLabels i qx qz
    ∃ measured : Measured n → ℂ, ∀ u v,
      acceptedPhysicalCSS V (pauliCopies qx qz
        (oneFaultInput V s i (cssWithPauli V s a z) ∘ transversalBackward)) u v =
          cssWithPauli V s r.1 r.2 u * measured v := by
  dsimp only
  let ax := propagateXLabels (oneCopy i a)
  let az := propagateZLabels (oneCopy i z)
  let c := ∏ j : Fin 4, PauliBinary.sign (qz j ⬝ᵥ ax j)
  have hPropagated : (oneFaultInput V s i (cssWithPauli V s a z) ∘ transversalBackward) =
      fourCSSWithPauli V s ax az := by
    rw [oneFaultInput_withPauli]
    funext x
    exact fourCSSWithPauli_transversalBackward V s _ _ x
  obtain ⟨m, hm⟩ := cssOneBad_accepted_survivor V s i a z qx qz
  refine ⟨fun v => c * binaryWalsh (fun y => m (Function.update v 1 y)) (v 1), ?_⟩
  intro u v
  rw [hPropagated, pauliCopies_fourCSS, acceptedPhysicalCSS_mul_const]
  rw [cssOneBadComponent_measured V s i a z qx qz u v hx hz]
  simp_rw [hm, binaryWalsh_mul_const]
  ring

private theorem oneFaultInput_factor {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (i : Fin 4) (bad : Word n → ℂ) (x : Copies n) :
    oneFaultInput V s i bad x = bad (x i) * ∏ j ∈ Finset.univ.erase i, cssAmplitudes V s (x j) := by
  unfold oneFaultInput
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact if_neg (Finset.mem_erase.mp hj).1

private theorem oneFaultInput_linear {n : ℕ} {α : Type*} [Fintype α] (V : AddSubgroup (Word n)) (s : ℂ)
    (i : Fin 4) (coeff : α → ℂ) (f : α → Word n → ℂ) (x : Copies n) :
    oneFaultInput V s i (fun y => ∑ j, coeff j * f j y) x =
      ∑ j, coeff j * oneFaultInput V s i (f j) x := by
  simp only [oneFaultInput_factor, Finset.sum_mul, mul_assoc]

private theorem binaryWalsh_linear {n : ℕ} {α : Type*} [Fintype α]
    (coeff : α → ℂ) (f : α → Word n → ℂ) (y : Word n) :
    binaryWalsh (fun x => ∑ j, coeff j * f j x) y = ∑ j, coeff j * binaryWalsh (f j) y := by
  unfold binaryWalsh
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem acceptedPhysicalCSS_linear {n : ℕ} {α : Type*} [Fintype α] (V : AddSubgroup (Word n))
    (coeff : α → ℂ) (f : α → Copies n → ℂ) (u : Word n) (v : Measured n) :
    acceptedPhysicalCSS V (fun x => ∑ j, coeff j * f j x) u v =
      ∑ j, coeff j * acceptedPhysicalCSS V (f j) u v := by
  classical
  unfold acceptedPhysicalCSS
  by_cases h : v 0 ∈ V ∧ v 1 ∈ cssPhaseStabilizers V ∧ v 2 ∈ V
  · simp only [if_pos h]
    exact binaryWalsh_linear coeff _ _
  · simp [h]

/-- The checked physical acceptance branch has a fixed survivor for an arbitrary coherent
fault on one copy. The measured residue may vanish, and it keeps all interference terms. -/
theorem physicalCSS_oneBad {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (i : Fin 4) (bad : Word n → ℂ) (qx qz : Copies n) (hx : qx 0 = 0) (hz : qz 0 = 0) :
    let r := replacementLabels i qx qz
    ∃ measured : Measured n → ℂ, ∀ u v,
      acceptedPhysicalCSS V (pauliCopies qx qz (oneFaultInput V s i bad ∘ transversalBackward)) u v =
        cssWithPauli V s r.1 r.2 u * measured v := by
  dsimp only
  obtain ⟨c, hc⟩ := cssWithPauli_span_all V s hs bad
  let f : (Word n × Word n) → Word n → ℂ := fun p => cssWithPauli V s p.1 p.2
  let coeff : Word n × Word n → ℂ := fun p => c p.1
  have hBad : bad = fun y => ∑ j, coeff j * f j y := by
    funext y
    rw [Fintype.sum_prod_type]
    exact hc y
  let ψ : (Word n × Word n) → Copies n → ℂ :=
    fun j => pauliCopies qx qz (oneFaultInput V s i (f j) ∘ transversalBackward)
  have hExp : pauliCopies qx qz (oneFaultInput V s i bad ∘ transversalBackward) =
      fun x => ∑ j, coeff j * ψ j x := by
    funext x
    simp only [hBad, ψ, pauliCopies, Function.comp_apply, oneFaultInput_linear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  choose measured hM using fun j : Word n × Word n =>
    physicalCSS_oneBad_pauli V s i j.1 j.2 qx qz hx hz
  refine ⟨fun v => ∑ j, coeff j * measured j v, ?_⟩
  intro u v
  rw [hExp, acceptedPhysicalCSS_linear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change coeff j * acceptedPhysicalCSS V (pauliCopies qx qz
    (oneFaultInput V s i (cssWithPauli V s j.1 j.2) ∘ transversalBackward)) u v = _
  rw [hM j u v]
  ring

/-- Summing over the measured outcomes gives a nonnegative multiple of the same
rank-one survivor. Its scalar includes interference among plaintext fault components. -/
theorem physicalCSS_oneBad_density {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (i : Fin 4) (bad : Word n → ℂ) (qx qz : Copies n) (hx : qx 0 = 0) (hz : qz 0 = 0) :
    let r := replacementLabels i qx qz
    let kept := cssWithPauli V s r.1 r.2
    let branch := acceptedPhysicalCSS V (pauliCopies qx qz (oneFaultInput V s i bad ∘ transversalBackward))
    ∃ w : ℝ, 0 ≤ w ∧ ∀ u u',
      (∑ v : Measured n, branch u v * star (branch u' v)) = (kept u * star (kept u')) * (w : ℂ) := by
  dsimp only
  obtain ⟨m, hm⟩ := physicalCSS_oneBad V s hs i bad qx qz hx hz
  refine ⟨∑ v : Measured n, ‖m v‖ ^ 2, by positivity, ?_⟩
  intro u u'
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [hm u v, hm u' v, star_mul]
  have hSquare : m v * star (m v) = (‖m v‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hSquare]
  ring

end QSampVerif.Distillation
