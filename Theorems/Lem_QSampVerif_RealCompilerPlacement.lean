import Theorems.Lem_QSampVerif_RealCompilerLayout
import Theorems.Lem_QSampVerif_RealClifford

set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Keep the data wires first, then the shared phase wire, then the common clean workspace. -/
def ambientWidth (n bits : ℕ) : ℕ := n + 1 + (3 * (bits + 1) + 5)

def ambientData (n bits : ℕ) : Fin n ↪ Fin (ambientWidth n bits) :=
  Fin.castLEEmb (by unfold ambientWidth; omega)

def ambientPhase (n bits : ℕ) : Fin (ambientWidth n bits) :=
  ⟨n, by unfold ambientWidth; omega⟩

def ambientBlank (n bits : ℕ) : Finset (Fin (ambientWidth n bits)) :=
  Finset.univ.filter (fun j => n < j.val)

def ambientZero (n bits : ℕ) : Fin (ambientWidth n bits) :=
  ⟨n + 1 + (3 * (bits + 1) + 3), by unfold ambientWidth; omega⟩

def ambientSpare (n bits : ℕ) : Fin (ambientWidth n bits) :=
  ⟨n + 1 + (3 * (bits + 1) + 4), by unfold ambientWidth; omega⟩

@[simp] theorem ambientData_val (n bits : ℕ) (i : Fin n) : (ambientData n bits i).val = i.val := rfl
@[simp] theorem ambientPhase_val (n bits : ℕ) : (ambientPhase n bits).val = n := rfl
@[simp] theorem ambientZero_val (n bits : ℕ) : (ambientZero n bits).val = n + 1 + (3 * (bits + 1) + 3) := rfl
@[simp] theorem ambientSpare_val (n bits : ℕ) :
    (ambientSpare n bits).val = n + 1 + (3 * (bits + 1) + 4) := rfl

@[simp] theorem ambientData_ne_phase (n bits : ℕ) (i : Fin n) : ambientData n bits i ≠ ambientPhase n bits := by
  intro h
  have he := congrArg Fin.val h
  exact (Nat.ne_of_lt i.isLt) he

@[simp] theorem ambientData_not_mem_blank (n bits : ℕ) (i : Fin n) :
    ambientData n bits i ∉ ambientBlank n bits := by
  simp [ambientBlank, Nat.not_lt_of_ge i.isLt.le]

@[simp] theorem ambientPhase_not_mem_blank (n bits : ℕ) : ambientPhase n bits ∉ ambientBlank n bits := by
  simp [ambientBlank]

@[simp] theorem ambientZero_mem_blank (n bits : ℕ) : ambientZero n bits ∈ ambientBlank n bits := by
  simp [ambientBlank]
  omega

@[simp] theorem ambientSpare_mem_blank (n bits : ℕ) : ambientSpare n bits ∈ ambientBlank n bits := by
  simp [ambientBlank]
  omega

@[simp] theorem ambientData_ne_spare (n bits : ℕ) (i : Fin n) : ambientData n bits i ≠ ambientSpare n bits :=
  fun h => ambientData_not_mem_blank n bits i (h ▸ ambientSpare_mem_blank n bits)

@[simp] theorem ambientPhase_ne_spare (n bits : ℕ) : ambientPhase n bits ≠ ambientSpare n bits :=
  fun h => ambientPhase_not_mem_blank n bits (h ▸ ambientSpare_mem_blank n bits)

@[simp] theorem ambientZero_ne_spare (n bits : ℕ) : ambientZero n bits ≠ ambientSpare n bits := by
  intro h
  have he := congrArg Fin.val h
  simp only [ambientZero_val, ambientSpare_val] at he
  omega

private def placeIndex {n : ℕ} (bits : ℕ) (i : Fin n) (j : Fin (width bits)) : ℕ :=
  if j.val < 3 * (bits + 1) + 3 then n + 1 + j.val else
  if j = data bits then i.val else if j = phase bits then n else n + 1 + (j.val - 2)

/-- Place the local compiler on the chosen data wire, the shared phase wire, and the common
workspace. The original data wires other than `i` are spectators. -/
def placement {n : ℕ} (bits : ℕ) (i : Fin n) : Fin (width bits) ↪ Fin (ambientWidth n bits) where
  toFun j := ⟨placeIndex bits i j, by
    have hI := i.isLt
    have hJ := j.isLt
    simp only [width] at hJ
    unfold placeIndex ambientWidth
    split_ifs <;> omega⟩
  inj' := by
    intro j k hjk
    have h := congrArg Fin.val hjk
    change placeIndex bits i j = placeIndex bits i k at h
    have hI := i.isLt
    have hJ := j.isLt
    have hK := k.isLt
    simp only [placeIndex, Fin.ext_iff, data_val, phase_val] at h
    apply Fin.ext
    split_ifs at h <;> omega

@[simp] theorem placement_data {n : ℕ} (bits : ℕ) (i : Fin n) :
    placement bits i (data bits) = ambientData n bits i := by
  apply Fin.ext
  simp [placement, placeIndex, ambientData]

@[simp] theorem placement_phase {n : ℕ} (bits : ℕ) (i : Fin n) :
    placement bits i (phase bits) = ambientPhase n bits := by
  apply Fin.ext
  simp [placement, placeIndex, ambientPhase, (data_ne_phase bits).symm]

@[simp] theorem placement_zero {n : ℕ} (bits : ℕ) (i : Fin n) :
    placement bits i (zero bits) = ambientZero n bits := by
  apply Fin.ext
  simp [placement, placeIndex, (data_ne_zero bits).symm, (phase_ne_zero bits).symm]

@[simp] theorem placement_spare {n : ℕ} (bits : ℕ) (i : Fin n) :
    placement bits i (spare bits) = ambientSpare n bits := by
  apply Fin.ext
  simp [placement, placeIndex, (data_ne_spare bits).symm, (phase_ne_spare bits).symm]

theorem placement_mem_ambientBlank {n : ℕ} (bits : ℕ) (i : Fin n) (j : Fin (width bits)) :
    placement bits i j ∈ ambientBlank n bits ↔ j ≠ data bits ∧ j ≠ phase bits := by
  by_cases hd : j = data bits
  · subst j
    have h := i.isLt
    simp [placement_data, ambientBlank, ambientData, show ¬ n < i.val by omega]
  by_cases hp : j = phase bits
  · subst j
    simp [placement_phase, ambientBlank, ambientPhase]
  simp only [ambientBlank, Finset.mem_filter, Finset.mem_univ, true_and]
  change n < placeIndex bits i j ↔ _
  have hAway : j ≠ data bits ∧ j ≠ phase bits := ⟨hd, hp⟩
  rw [iff_true_intro hAway]
  have hAfter (a : ℕ) : n < n + 1 + a := by omega
  by_cases hc : j.val < 3 * (bits + 1) + 3
  · simpa only [placeIndex, if_pos hc] using iff_true_intro (hAfter j.val)
  · simpa only [placeIndex, if_neg hc, if_neg hd, if_neg hp] using iff_true_intro (hAfter (j.val - 2))

theorem mem_placementRange {n : ℕ} (bits : ℕ) (i : Fin n) (j : Fin (ambientWidth n bits)) :
    j ∈ Set.range (placement bits i) ↔ j.val = i.val ∨ n ≤ j.val := by
  constructor
  · rintro ⟨k, rfl⟩
    change placeIndex bits i k = i.val ∨ n ≤ placeIndex bits i k
    unfold placeIndex
    split_ifs <;> omega
  · rintro (h | h)
    · exact ⟨data bits, (placement_data bits i).trans (Fin.ext h.symm)⟩
    · by_cases hn : j.val = n
      · exact ⟨phase bits, (placement_phase bits i).trans (Fin.ext hn.symm)⟩
      · let a := j.val - (n + 1)
        have ha : n + 1 + a = j.val := by omega
        have hj := j.isLt
        simp only [ambientWidth] at hj
        by_cases hc : a < 3 * (bits + 1) + 3
        · refine ⟨⟨a, by unfold width; omega⟩, Fin.ext ?_⟩
          change placeIndex bits i ⟨a, by unfold width; omega⟩ = j.val
          simp only [placeIndex, if_pos hc]
          exact ha
        · refine ⟨⟨a + 2, by unfold width; omega⟩, Fin.ext ?_⟩
          change placeIndex bits i ⟨a + 2, by unfold width; omega⟩ = j.val
          simp only [placeIndex, Fin.ext_iff, data_val, phase_val]
          split_ifs <;> omega

/-- The unused ambient wires are exactly the unacted-on original data wires. -/
def placementSpectators {n : ℕ} (bits : ℕ) (i : Fin n) :
    {j : Fin n // j ≠ i} ≃ {j : Fin (ambientWidth n bits) // j ∉ Set.range (placement bits i)} where
  toFun j := ⟨ambientData n bits j.val, by
    rw [mem_placementRange]
    exact fun h => h.elim (fun hEq => j.property (Fin.ext hEq)) (Nat.not_le_of_lt j.val.isLt)⟩
  invFun j := ⟨⟨j.val.val, by
    have h := j.property
    rw [mem_placementRange, not_or] at h
    exact Nat.lt_of_not_ge h.2⟩, by
    have h := j.property
    rw [mem_placementRange, not_or] at h
    exact fun he => h.1 (congrArg Fin.val he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Interpret the two logical input bits as the selected original data bit and the shared
phase bit, and keep every other original bit in its spectator coordinate. -/
def placementInput {n : ℕ} (bits : ℕ) (i : Fin n) :
    Qubits n × Bool ≃
      (Bool × Bool) × ({j : Fin (ambientWidth n bits) // j ∉ Set.range (placement bits i)} → Bool) :=
  ((Equiv.funSplitAt i Bool).prodCongr (Equiv.refl Bool)).trans
    ((Equiv.prodAssoc Bool _ Bool).trans
      ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm _ Bool)).trans
        ((Equiv.prodAssoc Bool Bool _).symm.trans
          ((Equiv.refl (Bool × Bool)).prodCongr ((placementSpectators bits i).arrowCongr (Equiv.refl Bool))))))

@[simp] theorem placementInput_logical {n : ℕ} (bits : ℕ) (i : Fin n) (x : Qubits n × Bool) :
    (placementInput bits i x).1 = (x.1 i, x.2) := rfl

@[simp] theorem placementInput_spectator {n : ℕ} (bits : ℕ) (i : Fin n) (x : Qubits n × Bool)
    (j : {j : Fin n // j ≠ i}) :
    (placementInput bits i x).2 (placementSpectators bits i j) = x.1 j.val := by
  change x.1 (((placementSpectators bits i).symm (placementSpectators bits i j)).val) = _
  rw [Equiv.symm_apply_apply]

/-- Initialize exactly the appended ambient workspace for a local T placement. -/
noncomputable def placedInitialization {n : ℕ} (bits : ℕ) (i : Fin n) :
    Matrix (Qubits (ambientWidth n bits)) (Qubits n × Bool) ℝ :=
  localMatrixBetweenWithSpectators (wireSubsetBasisEquiv (placement bits i)) (placementInput bits i)
    (initialization bits)

/-- The chosen realified T acts on its data and shared phase wires with identical spectators. -/
theorem realify_t_with_placement {n : ℕ} (bits : ℕ) (i : Fin n) :
    localMatrixWithSpectators (placementInput bits i) (realifyMatrix tMat) =
      realifyMatrix (instrMatrix (.t i)) := by
  classical
  ext x y
  change
    (Matrix.blockDiagonal (fun _ => realifyMatrix tMat)) (placementInput bits i x) (placementInput bits i y) = _
  rw [Matrix.blockDiagonal_apply, placementInput_logical, placementInput_logical]
  have he : (placementInput bits i x).2 = (placementInput bits i y).2 ↔
      (fun j : {j : Fin n // j ≠ i} => x.1 j.val) = (fun j => y.1 j.val) := by
    constructor
    · intro h
      funext j
      simpa only [placementInput_spectator] using congrFun h (placementSpectators bits i j)
    · intro h
      funext j
      obtain ⟨k, rfl⟩ := (placementSpectators bits i).surjective j
      simpa only [placementInput_spectator] using congrFun h k
  have hT : instrMatrix (.t i) x.1 y.1 =
      if (fun j : {j : Fin n // j ≠ i} => x.1 j.val) = (fun j => y.1 j.val) then tMat (x.1 i) (y.1 i) else 0 := by
    change (if y.1 = Function.update x.1 i (y.1 i) then tMat (x.1 i) (y.1 i) else 0) = _
    have hEq : y.1 = Function.update x.1 i (y.1 i) ↔
        (fun j : {j : Fin n // j ≠ i} => x.1 j.val) = (fun j => y.1 j.val) := by
      constructor
      · intro h
        funext j
        have hj := congrFun h j.val
        simpa only [Function.update_of_ne j.property] using hj.symm
      · intro h
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · rw [Function.update_of_ne hj]
          exact (congrFun h ⟨j, hj⟩).symm
    simp only [hEq]
  change _ = realifyMatrix (instrMatrix (.t i)) x y
  simp only [realifyMatrix, Matrix.of_apply, hT]
  by_cases h : (placementInput bits i x).2 = (placementInput bits i y).2
  · simp only [if_pos h, if_pos (he.mp h)]
  · have h' := fun h' => h (he.mpr h')
    simp only [if_neg h, if_neg h', Complex.zero_re, Complex.zero_im, neg_zero, ite_self]

private theorem ambientBlank_iff_placed {n : ℕ} (bits : ℕ) (i : Fin n)
    (x : Qubits (ambientWidth n bits)) :
    (∀ j ∈ ambientBlank n bits, x j = false) ↔
      ∀ j : Fin (width bits), j ≠ data bits → j ≠ phase bits → x (placement bits i j) = false := by
  constructor
  · exact fun h j hd hp => h _ ((placement_mem_ambientBlank bits i j).mpr ⟨hd, hp⟩)
  · intro h j hj
    have hj' : n < j.val := by simpa [ambientBlank] using hj
    obtain ⟨k, rfl⟩ := (mem_placementRange bits i j).mpr (.inr hj'.le)
    obtain ⟨hd, hp⟩ := (placement_mem_ambientBlank bits i k).mp hj
    exact h k hd hp

private theorem basis_zero_other (bits : ℕ) (d : Bool × Bool) (j : Fin (width bits))
    (hd : j ≠ data bits) (hp : j ≠ phase bits) :
    basis bits d (fun _ => false) j = false := by
  simp [basis, hd, hp]

private theorem placed_basis_eq {n : ℕ} (bits : ℕ) (i : Fin n) (x : Qubits (ambientWidth n bits))
    (d : Bool × Bool) :
    x ∘ placement bits i = basis bits d (fun _ => false) ↔
      (∀ j ∈ ambientBlank n bits, x j = false) ∧ d = (x (ambientData n bits i), x (ambientPhase n bits)) := by
  constructor
  · intro h
    refine ⟨(ambientBlank_iff_placed bits i x).mpr ?_, Prod.ext ?_ ?_⟩
    · intro j hd hp
      exact (congrFun h j).trans (basis_zero_other bits d j hd hp)
    · simpa only [Function.comp_apply, placement_data, basis_data] using (congrFun h (data bits)).symm
    · simpa only [Function.comp_apply, placement_phase, basis_phase] using (congrFun h (phase bits)).symm
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hd : j = data bits
    · subst j
      simp
    · by_cases hp : j = phase bits
      · subst j
        simp
      · rw [Function.comp_apply, (ambientBlank_iff_placed bits i x).mp h j hd hp,
          basis_zero_other bits _ j hd hp]

private theorem input_split_ambient {n : ℕ} (bits : ℕ) (i : Fin n)
    (x : Qubits (ambientWidth n bits)) :
    (placementInput bits i).symm
      ((x (ambientData n bits i), x (ambientPhase n bits)), (wireSubsetBasisEquiv (placement bits i) x).2) =
      (x ∘ ambientData n bits, x (ambientPhase n bits)) := by
  apply (placementInput bits i).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · funext j
    obtain ⟨k, rfl⟩ := (placementSpectators bits i).surjective j
    rw [placementInput_spectator]
    rfl

/-- The lifted workspace inclusion initializes every appended wire and retains the full
joint amplitude function of the unpadded data and phase wires. -/
theorem placedInitialization_mulVec {n : ℕ} (bits : ℕ) (i : Fin n)
    (v : Qubits n × Bool → ℝ) (x : Qubits (ambientWidth n bits)) :
    (placedInitialization bits i *ᵥ v) x =
      if ∀ j ∈ ambientBlank n bits, x j = false
      then v (x ∘ ambientData n bits, x (ambientPhase n bits)) else 0 := by
  let out := wireSubsetBasisEquiv (placement bits i)
  let inp := placementInput bits i
  let d₀ := (x (ambientData n bits i), x (ambientPhase n bits))
  have hInit (d : Bool × Bool) : initialization bits (out x).1 d =
      if (∀ j ∈ ambientBlank n bits, x j = false) ∧ d = d₀ then 1 else 0 := by
    rw [initialization_apply]
    exact if_congr (placed_basis_eq bits i x d) rfl rfl
  rw [placedInitialization, localMatrixBetweenWithSpectators_mulVec, Matrix.mulVec, dotProduct]
  change (∑ d, initialization bits (out x).1 d * v (inp.symm (d, (out x).2))) = _
  simp_rw [hInit]
  by_cases h : ∀ j ∈ ambientBlank n bits, x j = false
  · simp only [and_iff_right h, if_pos h, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact congrArg v (input_split_ambient bits i x)
  · have hNone (d : Bool × Bool) : ¬ ((∀ j ∈ ambientBlank n bits, x j = false) ∧ d = d₀) :=
      fun hd => h hd.1
    simp only [if_neg h, if_neg (hNone _), zero_mul, Finset.sum_const_zero]

theorem placedInitialization_realifyState {n : ℕ} (bits : ℕ) (i : Fin n) (ψ : QState n) :
    placedInitialization bits i *ᵥ realifyState ψ =
      rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ := by
  funext x
  rw [placedInitialization_mulVec]
  rfl

/-- Placing a local T word on a chosen data wire and the shared phase wire preserves its
initialized approximation error, even on an entangled input state. -/
theorem norm_placed_t_word_sub_le {n : ℕ} (bits : ℕ) (i : Fin n)
    (word : List (RealInstr (width bits))) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix word) (Matrix.toEuclideanLin (initialization bits) x) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) x)‖ ≤ ε * ‖x‖)
    (x : EuclideanSpace ℝ (Qubits n × Bool)) :
    ‖Matrix.toEuclideanLin (RealInstr.wordMatrix (word.map (RealInstr.embed (placement bits i))))
        (Matrix.toEuclideanLin (placedInitialization bits i) x) -
      Matrix.toEuclideanLin (placedInitialization bits i)
        (Matrix.toEuclideanLin (realifyMatrix (instrMatrix (.t i))) x)‖ ≤ ε * ‖x‖ := by
  rw [RealInstr.wordMatrix_embed, ← realify_t_with_placement bits i]
  exact norm_initialized_sub_withSpectators_le (wireSubsetBasisEquiv (placement bits i)) (placementInput bits i)
    (RealInstr.wordMatrix word) (initialization bits) (realifyMatrix tMat) ε hε hError x

/-- The placed T-gate bound in the amplitude representation used by the circuit runner. -/
theorem norm_rebitWithWorkspace_t_sub_le {n : ℕ} (bits : ℕ) (i : Fin n)
    (word : List (RealInstr (width bits))) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix word) (Matrix.toEuclideanLin (initialization bits) x) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) x)‖ ≤ ε * ‖x‖)
    (ψ : QState n) :
    let real := rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits)
    ‖(WithLp.toLp 2 (RealInstr.evalWord (word.map (RealInstr.embed (placement bits i))) (real ψ)) :
        EuclideanSpace ℝ (Qubits (ambientWidth n bits))) -
      WithLp.toLp 2 (real ((Instr.t i).apply ψ))‖ ≤
        ε * ‖(WithLp.toLp 2 (realifyState ψ) : EuclideanSpace ℝ (Qubits n × Bool))‖ := by
  have h := norm_placed_t_word_sub_le bits i word ε hε hError (WithLp.toLp 2 (realifyState ψ))
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, placedInitialization_realifyState,
    RealInstr.mulVec_wordMatrix, realifyMatrix_mulVec, instrMatrix_mulVec] using h

theorem placedInitialization_isometry {n : ℕ} (bits : ℕ) (i : Fin n) :
    (placedInitialization bits i)ᴴ * placedInitialization bits i = 1 := by
  rw [placedInitialization, localMatrixBetweenWithSpectators_adjoint, localMatrixBetweenWithSpectators_mul,
    initialization_isometry]
  exact localMatrixWithSpectators_one (placementInput bits i)

open scoped InnerProductSpace

theorem norm_placedInitialization_apply {n : ℕ} (bits : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Qubits n × Bool)) :
    ‖Matrix.toEuclideanLin (placedInitialization bits i) x‖ = ‖x‖ := by
  let J := placedInitialization bits i
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.ofLp_toLpLin]
  change (J *ᵥ x.ofLp) ⬝ᵥ (J *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
  rw [← Matrix.dotProduct_transpose_mulVec J x.ofLp (J *ᵥ x.ofLp),
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec,
    placedInitialization_isometry bits i, Matrix.one_mulVec]

/-- The padded rebit state has the same Euclidean norm as the unpadded rebit state. -/
theorem norm_rebitWithWorkspace_eq_norm_realifyState {n : ℕ} (bits : ℕ) (i : Fin n) (ψ : QState n) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ) :
      EuclideanSpace ℝ (Qubits (ambientWidth n bits)))‖ =
    ‖(WithLp.toLp 2 (realifyState ψ) : EuclideanSpace ℝ (Qubits n × Bool))‖ := by
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, placedInitialization_realifyState] using
    norm_placedInitialization_apply bits i (WithLp.toLp 2 (realifyState ψ))

theorem norm_sq_rebitWithWorkspace {n : ℕ} (bits : ℕ) (i : Fin n) (ψ : QState n) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ) :
      EuclideanSpace ℝ (Qubits (ambientWidth n bits)))‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [norm_rebitWithWorkspace_eq_norm_realifyState bits i, EuclideanSpace.real_norm_sq_eq]
  change (∑ p : Qubits n × Bool, (realifyState ψ p) ^ 2) = _
  rw [Fintype.sum_prod_type]
  simp only [realifyState_marginal]

end QSampVerif.RealCompilerLayout
