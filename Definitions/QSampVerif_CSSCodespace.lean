import Definitions.QSampVerif_CSSDistance

/-!
# The concatenated Steane codespace

The CSS checks force amplitudes to vanish outside the binary dual and to be
constant on cosets of the check space. The two parity cosets give an
orthonormal logical basis. Bitwise X and Z and the coordinatewise controlled
NOT act on this basis by the corresponding logical gates.
-/

set_option autoImplicit false

namespace QSampVerif.CSS

open QAlgorithms QAlgorithms.Stabilizer PauliBinary Steane
open scoped Matrix ComplexConjugate

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Qubits n)
private abbrev Operator (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev Unitary (n : ℕ) := Matrix.unitaryGroup (Qubits n) ℂ

private lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

private lemma act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) ψ = ψ := by simp [act]

private lemma mem_stabilizedSpace_iff {n : ℕ} (S : Subgroup (Unitary n)) (ψ : Space n) :
    ψ ∈ stabilizedSpace S ↔ ∀ U ∈ S, act (U : Operator n) ψ = ψ := by
  simp only [stabilizedSpace, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
    sub_eq_zero]
  congr! 3
  exact act_one ψ

private def fixingGroup {n : ℕ} (ψ : Space n) : Subgroup (Unitary n) where
  carrier := {U | act (U : Operator n) ψ = ψ}
  one_mem' := act_one ψ
  mul_mem' := by
    intro A B hA hB
    change act ((A : Operator n) * (B : Operator n)) ψ = ψ
    rw [act_mul, hB, hA]
  inv_mem' := by
    intro A hA
    change act (A : Operator n) ψ = ψ at hA
    change act ((A⁻¹ : Unitary n) : Operator n) ψ = ψ
    calc
      act ((A⁻¹ : Unitary n) : Operator n) ψ =
          act ((A⁻¹ : Unitary n) : Operator n) (act (A : Operator n) ψ) := by rw [hA]
      _ = act (((A⁻¹ * A : Unitary n) : Operator n)) ψ := (act_mul _ _ _).symm
      _ = ψ := by rw [inv_mul_cancel]; exact act_one ψ

private lemma mem_css_space_iff {n : ℕ} (C : Submodule (ZMod 2) (Word n)) (ψ : Space n) :
    ψ ∈ stabilizedSpace (cssGroup C C) ↔
      (∀ u ∈ C, act (xString u).toMatrix ψ = ψ) ∧ (∀ w ∈ C, act (zString w).toMatrix ψ = ψ) := by
  rw [mem_stabilizedSpace_iff]
  constructor
  · intro h
    exact ⟨fun u hu => h (toUnitary (xString u)) (Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)),
      fun w hw => h (toUnitary (zString w)) (Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩))⟩
  · intro h
    have hLe : cssGroup C C ≤ fixingGroup ψ := (Subgroup.closure_le _).2 (by
      rintro U (⟨u, hu, hU⟩ | ⟨w, hw, hU⟩) <;> change act (U : Operator n) ψ = ψ
      · rw [hU]; exact h.1 u hu
      · rw [hU]; exact h.2 w hw)
    exact fun U hU => hLe hU

private lemma state_ext_binary {n : ℕ} {ψ φ : Space n}
    (h : ∀ x : Word n, ψ.ofLp (bitsOfZMod x) = φ.ofLp (bitsOfZMod x)) : ψ = φ := by
  apply WithLp.ofLp_injective 2
  funext y
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective y
  exact h x

private lemma act_X_apply {n : ℕ} (u x : Word n) (ψ : Space n) :
    (act (xString u).toMatrix ψ).ofLp (bitsOfZMod x) = ψ.ofLp (bitsOfZMod (x + u)) := by
  simp [act_apply]

private lemma act_Z_apply {n : ℕ} (w x : Word n) (ψ : Space n) :
    (act (zString w).toMatrix ψ).ofLp (bitsOfZMod x) =
      sign (w ⬝ᵥ x) * ψ.ofLp (bitsOfZMod x) := by
  simp [act_apply]

/-- Stabilized amplitudes vanish outside the binary dual and are constant under check translations. -/
lemma mem_css_space_iff_amplitudes {n : ℕ} (C : Submodule (ZMod 2) (Word n)) (ψ : Space n) :
    ψ ∈ stabilizedSpace (cssGroup C C) ↔
      (∀ x : Word n, x ∉ binDual C → ψ.ofLp (bitsOfZMod x) = 0) ∧
      ∀ u ∈ C, ∀ x : Word n, ψ.ofLp (bitsOfZMod (x + u)) = ψ.ofLp (bitsOfZMod x) := by
  rw [mem_css_space_iff]
  constructor
  · rintro ⟨hX, hZ⟩
    refine ⟨?_, fun u hu x => ?_⟩
    · intro x hx
      change ¬∀ w ∈ C, w ⬝ᵥ x = 0 at hx
      push Not at hx
      obtain ⟨w, hw, hPair⟩ := hx
      have h := congrArg (fun φ : Space n => φ.ofLp (bitsOfZMod x)) (hZ w hw)
      rw [act_Z_apply, sign, if_neg hPair, neg_one_mul] at h
      linear_combination -h / 2
    · have h := congrArg (fun φ : Space n => φ.ofLp (bitsOfZMod x)) (hX u hu)
      rwa [act_X_apply] at h
  · rintro ⟨hSupport, hPeriod⟩
    refine ⟨fun u hu => state_ext_binary fun x => ?_, fun w hw => state_ext_binary fun x => ?_⟩
    · rw [act_X_apply, hPeriod u hu x]
    · rw [act_Z_apply]
      by_cases hx : x ∈ binDual C
      · rw [hx w hw, sign_zero, one_mul]
      · rw [hSupport x hx, mul_zero]

private def parity {n : ℕ} (x : Word n) : ZMod 2 := ∑ i, x i
/-- The binary parity of a computational-basis label. -/
def logicalParity {n : ℕ} (x : Word n) : Bool := decide (parity x = 1)

private lemma parity_add {n : ℕ} (x y : Word n) : parity (x + y) = parity x + parity y := by
  simp [parity, Finset.sum_add_distrib]

private lemma bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma logicalParity_eq {n : ℕ} {x y : Word n} : logicalParity x = logicalParity y ↔ parity x = parity y := by
  rcases bit_cases (parity x) with hx | hx <;> rcases bit_cases (parity y) with hy | hy <;>
    simp [logicalParity, hx, hy]

private lemma logicalParity_add {n : ℕ} (x y : Word n) :
    logicalParity (x + y) = xor (logicalParity x) (logicalParity y) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases bit_cases (parity x) with hx | hx <;> rcases bit_cases (parity y) with hy | hy <;>
    simp [logicalParity, parity_add, hx, hy, h]

private lemma parity_checks {v : ℕ} {u : Word (7 ^ v)} (hu : u ∈ checks v) : parity u = 0 :=
  ((mem_checks_iff v u).1 hu).2

private def logicalRep (v : ℕ) (b : Bool) : Word (7 ^ v) := if b then fun _ => 1 else 0

private lemma logicalRep_mem_dual (v : ℕ) (b : Bool) : logicalRep v b ∈ binDual (checks v) := by
  cases b
  · exact (binDual (checks v)).zero_mem
  · exact (allOnes_is_logical v).1

private lemma parity_logicalRep (v : ℕ) (b : Bool) : parity (logicalRep v b) = if b then 1 else 0 := by
  cases b <;> simp [parity, logicalRep, Nat.cast_pow, show (7 : ZMod 2) = 1 by decide]

private lemma logicalParity_logicalRep (v : ℕ) (b : Bool) : logicalParity (logicalRep v b) = b := by
  cases b <;> simp [logicalParity, parity_logicalRep]

private lemma check_translation {v : ℕ} {x y : Word (7 ^ v)}
    (hx : x ∈ binDual (checks v)) (hy : y ∈ binDual (checks v)) (hp : logicalParity x = logicalParity y) :
    x - y ∈ checks v := by
  apply (mem_checks_iff v _).2
  refine ⟨(binDual (checks v)).sub_mem hx hy, ?_⟩
  change parity (x - y) = 0
  rw [sub_eq_add_neg, parity_add]
  have hneg : parity (-y) = -parity y := by simp [parity]
  rw [hneg, (logicalParity_eq.1 hp), add_neg_cancel]

private noncomputable def coefficientMap (v : ℕ) : (Bool → ℂ) →ₗ[ℂ] Space (7 ^ v) where
  toFun f := open Classical in WithLp.toLp 2 fun q =>
    let x := (bitsEquiv (7 ^ v)).symm q
    if x ∈ binDual (checks v) then f (logicalParity x) else 0
  map_add' f g := by
    apply WithLp.ofLp_injective 2
    funext x
    classical
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a f := by
    apply WithLp.ofLp_injective 2
    funext x
    classical
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private lemma coefficientMap_apply (v : ℕ) (f : Bool → ℂ) (x : Word (7 ^ v)) :
    (coefficientMap v f).ofLp (bitsOfZMod x) =
      open Classical in if x ∈ binDual (checks v) then f (logicalParity x) else 0 := by
  classical
  change (if (bitsEquiv (7 ^ v)).symm (bitsEquiv (7 ^ v) x) ∈ binDual (checks v) then
    f (logicalParity ((bitsEquiv (7 ^ v)).symm (bitsEquiv (7 ^ v) x))) else 0) = _
  simp only [Equiv.symm_apply_apply]

private lemma coefficientMap_injective (v : ℕ) : Function.Injective (coefficientMap v) := by
  intro f g h
  funext b
  have hb := congrArg (fun ψ : Space (7 ^ v) => ψ.ofLp (bitsOfZMod (logicalRep v b))) h
  simpa [coefficientMap_apply, logicalRep_mem_dual, logicalParity_logicalRep] using hb

private lemma coefficientMap_range (v : ℕ) :
    LinearMap.range (coefficientMap v) = stabilizedSpace (cssGroup (checks v) (checks v)) := by
  ext ψ
  rw [mem_css_space_iff_amplitudes]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun x hx => by rw [coefficientMap_apply, if_neg hx], fun u hu x => ?_⟩
    have huD := checks_le_binDual v hu
    have hDual : x + u ∈ binDual (checks v) ↔ x ∈ binDual (checks v) :=
      (binDual (checks v)).add_mem_iff_left huD
    have hp : logicalParity (x + u) = logicalParity x := by
      apply logicalParity_eq.2
      rw [parity_add, parity_checks hu, add_zero]
    rw [coefficientMap_apply, coefficientMap_apply]
    by_cases hx : x ∈ binDual (checks v)
    · rw [if_pos hx, if_pos (hDual.2 hx), hp]
    · rw [if_neg hx, if_neg (fun h => hx (hDual.1 h))]
  · rintro ⟨hSupport, hPeriod⟩
    let f : Bool → ℂ := fun b => ψ.ofLp (bitsOfZMod (logicalRep v b))
    refine ⟨f, state_ext_binary fun x => ?_⟩
    rw [coefficientMap_apply]
    by_cases hx : x ∈ binDual (checks v)
    · let y := logicalRep v (logicalParity x)
      have hy : y ∈ binDual (checks v) := logicalRep_mem_dual _ _
      have hp : logicalParity x = logicalParity y := (logicalParity_logicalRep _ _).symm
      have hu := check_translation hx hy hp
      have hxy := hPeriod (x - y) hu y
      rw [add_comm, sub_add_cancel] at hxy
      exact (if_pos hx).trans hxy.symm
    · exact (if_neg hx).trans (hSupport x hx).symm

/-- The concatenated Steane codespace has one independent amplitude per parity class. -/
lemma steane_codespace_dimension (v : ℕ) :
    Module.finrank ℂ (stabilizedSpace (cssGroup (checks v) (checks v))) = 2 ^ 1 := by
  rw [← coefficientMap_range, LinearMap.finrank_range_of_inj (coefficientMap_injective v)]
  norm_num

private noncomputable def checkSupport (v : ℕ) : Finset (Word (7 ^ v)) :=
  open Classical in Finset.univ.filter fun x => x ∈ checks v

private noncomputable def cosetSupport (v : ℕ) (b : Bool) : Finset (Word (7 ^ v)) :=
  open Classical in Finset.univ.filter fun x => x ∈ binDual (checks v) ∧ logicalParity x = b

private lemma cosetSupport_card (v : ℕ) (b : Bool) :
    (cosetSupport v b).card = (checkSupport v).card := by
  let r := logicalRep v b
  symm
  apply Finset.card_equiv (Equiv.addRight r)
  intro x
  change x ∈ checkSupport v ↔ x + r ∈ cosetSupport v b
  simp only [checkSupport, cosetSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_checks_iff v x, ← (binDual (checks v)).add_mem_iff_left (logicalRep_mem_dual v b)]
  change (_ ∧ parity x = 0) ↔ _
  have hp : logicalParity (x + r) = b ↔ parity x = 0 := by
    calc
      _ ↔ logicalParity (x + r) = logicalParity r := by rw [show logicalParity r = b from logicalParity_logicalRep v b]
      _ ↔ parity (x + r) = parity r := logicalParity_eq
      _ ↔ _ := by simp [parity_add]
  rw [hp]

private lemma checkSupport_card_pos (v : ℕ) : 0 < (checkSupport v).card := by
  apply Finset.card_pos.2
  refine ⟨0, ?_⟩
  simp [checkSupport]

/-- The common positive amplitude of the two normalized parity-coset states. -/
noncomputable def logicalNormalization (v : ℕ) : ℂ :=
  ((Real.sqrt ((checkSupport v).card : ℝ))⁻¹ : ℝ)

/-- The ideal normalized logical state has constant amplitude on its dual parity coset. -/
noncomputable def logicalState (v : ℕ) (b : Bool) : Space (7 ^ v) :=
  coefficientMap v fun p => if p = b then logicalNormalization v else 0

lemma logicalState_amplitude (v : ℕ) (b : Bool) (x : Word (7 ^ v)) :
    (logicalState v b).ofLp (bitsOfZMod x) = open Classical in
      if x ∈ binDual (checks v) ∧ logicalParity x = b then logicalNormalization v else 0 := by
  rw [logicalState, coefficientMap_apply]
  split_ifs <;> simp_all

lemma logicalState_mem (v : ℕ) (b : Bool) :
    logicalState v b ∈ stabilizedSpace (cssGroup (checks v) (checks v)) := by
  rw [← coefficientMap_range]
  exact LinearMap.mem_range_self _ _

/-- The two ideal logical states span the stabilized space. -/
lemma logicalStates_span (v : ℕ) :
    Submodule.span ℂ (Set.range (logicalState v)) = stabilizedSpace (cssGroup (checks v) (checks v)) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨b, rfl⟩
    exact logicalState_mem v b
  · intro ψ hψ
    rw [← coefficientMap_range] at hψ
    obtain ⟨f, rfl⟩ := hψ
    have hn : 0 < ((checkSupport v).card : ℝ) := by exact_mod_cast checkSupport_card_pos v
    have hNorm : logicalNormalization v ≠ 0 := by
      exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 hn))
    have h : coefficientMap v f = (f false / logicalNormalization v) • logicalState v false +
        (f true / logicalNormalization v) • logicalState v true := by
      rw [logicalState, logicalState, ← map_smul, ← map_smul, ← map_add]
      apply congrArg (coefficientMap v)
      funext b
      cases b <;> simp [div_mul_cancel₀ _ hNorm]
    rw [h]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨false, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩)

lemma logicalState_norm (v : ℕ) (b : Bool) : ‖logicalState v b‖ = 1 := by
  classical
  rw [EuclideanSpace.norm_eq, ← Equiv.sum_comp (bitsEquiv (7 ^ v))
    (fun q => ‖(logicalState v b).ofLp q‖ ^ 2)]
  simp only [bitsEquiv_apply]
  simp_rw [logicalState_amplitude, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero,
    zero_pow (show (2 : ℕ) ≠ 0 by decide)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  change √((cosetSupport v b).card * ‖logicalNormalization v‖ ^ 2) = 1
  rw [cosetSupport_card]
  have hn : 0 < ((checkSupport v).card : ℝ) := by exact_mod_cast checkSupport_card_pos v
  simp only [logicalNormalization, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn.le]
  rw [mul_inv_cancel₀ hn.ne', Real.sqrt_one]

lemma logicalState_orthogonal (v : ℕ) :
    inner ℂ (logicalState v false) (logicalState v true) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  rw [← Equiv.sum_comp (bitsEquiv (7 ^ v))
    (fun q => (logicalState v true).ofLp q * star ((logicalState v false).ofLp q))]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [bitsEquiv_apply, logicalState_amplitude]
  cases logicalParity x <;> simp

private lemma allPauli_X (n : ℕ) : allPauli n .X = (xString (fun _ => 1 : Word n)).toMatrix := by
  have h : xOps (fun _ => 1 : Word n) = fun _ => .X := by funext i; simp [xOps]
  simp [allPauli, pauliOps, xString, h]

private lemma allPauli_Z (n : ℕ) : allPauli n .Z = (zString (fun _ => 1 : Word n)).toMatrix := by
  have h : zOps (fun _ => 1 : Word n) = fun _ => .Z := by funext i; simp [zOps]
  simp [allPauli, pauliOps, zString, h]

/-- Bitwise X flips the logical parity coset. -/
lemma logicalState_X (v : ℕ) (b : Bool) :
    act (allPauli (7 ^ v) .X) (logicalState v b) = logicalState v (!b) := by
  classical
  apply state_ext_binary
  intro x
  rw [allPauli_X, act_X_apply, logicalState_amplitude, logicalState_amplitude]
  have hd : x + logicalRep v true ∈ binDual (checks v) ↔ x ∈ binDual (checks v) :=
    (binDual (checks v)).add_mem_iff_left (logicalRep_mem_dual v true)
  have hp : logicalParity (x + logicalRep v true) = !logicalParity x := by
    rw [logicalParity_add, logicalParity_logicalRep]
    cases logicalParity x <;> rfl
  change (if _ ∧ logicalParity (x + logicalRep v true) = b then _ else 0) = _
  have hb : logicalParity (x + logicalRep v true) = b ↔ logicalParity x = !b := by
    rw [hp]
    cases logicalParity x <;> cases b <;> decide
  exact if_congr (and_congr hd hb) rfl rfl

/-- Bitwise Z multiplies the logical state by the sign of its parity. -/
lemma logicalState_Z (v : ℕ) (b : Bool) :
    act (allPauli (7 ^ v) .Z) (logicalState v b) =
      (if b then (-1 : ℂ) else 1) • logicalState v b := by
  apply state_ext_binary
  intro x
  rw [allPauli_Z, act_Z_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, logicalState_amplitude]
  have hDot : (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ x = parity x := by
    simp [dotProduct, parity]
  rw [hDot]
  by_cases hx : x ∈ binDual (checks v) ∧ logicalParity x = b
  · rw [if_pos hx]
    have hs : sign (parity x) = if b then (-1 : ℂ) else 1 := by
      rcases bit_cases (parity x) with hp | hp <;> cases b <;> simp_all [logicalParity]
    rw [hs]
  · simp [hx]

private lemma bitsOfZMod_add {n : ℕ} (x y : Word n) :
    bitsOfZMod (x + y) = fun i => xor (bitsOfZMod x i) (bitsOfZMod y i) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  funext i
  rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (y i) with hy | hy <;>
    simp [bitsOfZMod, hx, hy, h]

private lemma word_double {n : ℕ} (x : Word n) : x + x = 0 := by
  have hb : ∀ a : ZMod 2, a + a = 0 := by decide
  exact funext fun i => hb (x i)

private lemma act_transversalCNOT_apply {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n × Qubits n))
    (x y : Word n) :
    (act (transversalCNOT n) ψ).ofLp (bitsOfZMod x, bitsOfZMod y) =
      ψ.ofLp (bitsOfZMod x, bitsOfZMod (y + x)) := by
  change (∑ p : Qubits n × Qubits n,
    transversalCNOT n (bitsOfZMod x, bitsOfZMod y) p * ψ.ofLp p) = _
  rw [Finset.sum_eq_single (bitsOfZMod x, bitsOfZMod (y + x))]
  · have h : y + x + x = y := by rw [add_assoc, word_double, add_zero]
    simp [transversalCNOT, ← bitsOfZMod_add, h]
  · rintro ⟨u, w⟩ _ hne
    obtain ⟨a, rfl⟩ := (bitsEquiv n).surjective u
    obtain ⟨b, rfl⟩ := (bitsEquiv n).surjective w
    simp only [bitsEquiv_apply, transversalCNOT, Matrix.of_apply, ← bitsOfZMod_add]
    split_ifs with h
    · have ha : x = a := (bitsEquiv n).injective h.1
      have hb : y = b + a := (bitsEquiv n).injective h.2
      have he : b = y + x := by rw [ha, hb, add_assoc, word_double, add_zero]
      exact (hne (by rw [← ha, he]; rfl)).elim
    · exact zero_mul _
  · simp

/-- Coordinatewise CNOT performs the logical CNOT on the ideal parity-coset states. -/
lemma logicalState_CNOT (v : ℕ) (a b : Bool) :
    act (transversalCNOT (7 ^ v)) (tensorVec (logicalState v a) (logicalState v b)) =
      tensorVec (logicalState v a) (logicalState v (xor a b)) := by
  classical
  apply WithLp.ofLp_injective 2
  funext p
  obtain ⟨u, w⟩ := p
  obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ v)).surjective u
  obtain ⟨y, rfl⟩ := (bitsEquiv (7 ^ v)).surjective w
  simp only [bitsEquiv_apply, act_transversalCNOT_apply]
  change (logicalState v a).ofLp (bitsOfZMod x) * (logicalState v b).ofLp (bitsOfZMod (y + x)) =
    (logicalState v a).ofLp (bitsOfZMod x) * (logicalState v (xor a b)).ofLp (bitsOfZMod y)
  by_cases hx : x ∈ binDual (checks v) ∧ logicalParity x = a
  · apply congrArg ((logicalState v a).ofLp (bitsOfZMod x) * ·)
    rw [logicalState_amplitude, logicalState_amplitude]
    have hd := (binDual (checks v)).add_mem_iff_left (x := y) hx.1
    have hp : logicalParity (y + x) = b ↔ logicalParity y = xor a b := by
      rw [logicalParity_add, hx.2]
      cases logicalParity y <;> cases a <;> cases b <;> decide
    exact if_congr (and_congr hd hp) rfl rfl
  · rw [logicalState_amplitude, if_neg hx, zero_mul, zero_mul]

end QSampVerif.CSS
