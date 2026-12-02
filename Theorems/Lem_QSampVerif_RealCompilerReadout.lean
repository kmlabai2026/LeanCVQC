import Theorems.Lem_QSampVerif_RealCompilerPlacement

set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity

/-- Extend an original data and phase assignment by zeros on every workspace wire. -/
def ambientBasis (n bits : ℕ) : (Qubits n × Bool) ↪ Qubits (ambientWidth n bits) where
  toFun p j := if h : j.val < n then p.1 ⟨j.val, h⟩ else if j.val = n then p.2 else false
  inj' := by
    intro p q h
    apply Prod.ext
    · funext j
      have hj := congrFun h (ambientData n bits j)
      change (if h : j.val < n then p.1 ⟨j.val, h⟩ else if j.val = n then p.2 else false) =
        (if h : j.val < n then q.1 ⟨j.val, h⟩ else if j.val = n then q.2 else false) at hj
      simpa only [dif_pos j.isLt] using hj
    · have hp := congrFun h (ambientPhase n bits)
      change (if h : n < n then p.1 ⟨n, h⟩ else if n = n then p.2 else false) =
        (if h : n < n then q.1 ⟨n, h⟩ else if n = n then q.2 else false) at hp
      simpa only [dif_neg (Nat.lt_irrefl n), if_true] using hp

@[simp] theorem ambientBasis_data {n bits : ℕ} (p : Qubits n × Bool) (i : Fin n) :
    ambientBasis n bits p (ambientData n bits i) = p.1 i := by
  simp [ambientBasis, i.isLt]

@[simp] theorem ambientBasis_phase {n bits : ℕ} (p : Qubits n × Bool) :
    ambientBasis n bits p (ambientPhase n bits) = p.2 := by
  simp [ambientBasis]

theorem ambientBasis_blank {n bits : ℕ} (p : Qubits n × Bool) (j : Fin (ambientWidth n bits))
    (hj : j ∈ ambientBlank n bits) : ambientBasis n bits p j = false := by
  have h : n < j.val := by simpa [ambientBlank] using hj
  simp [ambientBasis, Nat.not_lt_of_ge h.le, h.ne.symm]

private theorem ambientBasis_onto_clean {n bits : ℕ} (x : Qubits (ambientWidth n bits))
    (h : ∀ j ∈ ambientBlank n bits, x j = false) :
    ambientBasis n bits (x ∘ ambientData n bits, x (ambientPhase n bits)) = x := by
  funext j
  by_cases hd : j.val < n
  · have hj : j = ambientData n bits ⟨j.val, hd⟩ := Fin.ext rfl
    rw [hj, ambientBasis_data]
    rfl
  · by_cases hp : j.val = n
    · have hj : j = ambientPhase n bits := Fin.ext hp
      rw [hj, ambientBasis_phase]
    · have hj : j ∈ ambientBlank n bits := by simp [ambientBlank]; omega
      rw [ambientBasis_blank _ _ hj, h j hj]

private theorem sum_eq_sum_ambientBasis {n bits : ℕ} (f : Qubits (ambientWidth n bits) → ℝ)
    (hf : ∀ x, (¬ ∀ j ∈ ambientBlank n bits, x j = false) → f x = 0) :
    ∑ x, f x = ∑ p : Qubits n × Bool, f (ambientBasis n bits p) := by
  rw [← Finset.sum_map Finset.univ (ambientBasis n bits) f]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hf
  intro h
  apply hx
  exact Finset.mem_map.mpr ⟨(x ∘ ambientData n bits, x (ambientPhase n bits)), Finset.mem_univ _,
    ambientBasis_onto_clean x h⟩

@[simp] theorem rebitWithWorkspace_ambientBasis {n bits : ℕ} (ψ : QState n) (p : Qubits n × Bool) :
    rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ
      (ambientBasis n bits p) = realifyState ψ p := by
  unfold rebitWithWorkspace
  rw [if_pos (ambientBasis_blank p)]
  congr 1
  exact Prod.ext (funext (ambientBasis_data p)) (ambientBasis_phase p)

/-- Realifying the computational zero input initializes all wires, including the phase wire. -/
theorem rebitWithWorkspace_zeroState (n bits : ℕ) :
    rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) (zeroState n) =
      fun x => if x = (fun _ => false) then 1 else 0 := by
  funext x
  unfold rebitWithWorkspace
  rw [realifyState_zeroState]
  simp only [← ite_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨hClean, hData, hPhase⟩
    rw [← ambientBasis_onto_clean x hClean, hData, hPhase]
    funext j
    simp [ambientBasis]
  · rintro rfl
    exact ⟨fun _ _ => rfl, rfl, rfl⟩

/-- Padded realification preserves squared norm, including on a target with no data wires. -/
theorem norm_sq_ambientRebit {n : ℕ} (bits : ℕ) (ψ : QState n) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ) :
      EuclideanSpace ℝ (Qubits (ambientWidth n bits)))‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ x, (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ x) ^ 2) = _
  rw [sum_eq_sum_ambientBasis _ (fun x hx => by simp [rebitWithWorkspace, if_neg hx])]
  simp only [rebitWithWorkspace_ambientBasis]
  rw [Fintype.sum_prod_type]
  simp only [realifyState_marginal]

theorem norm_ambientRebit_zeroState (n bits : ℕ) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits)
      (zeroState n)) : EuclideanSpace ℝ (Qubits (ambientWidth n bits)))‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_ambientRebit]
  simp [zeroState, apply_ite]

theorem norm_ambientRebit_target (bits : ℕ) (C : TargetCircuit) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData C.n bits) (ambientPhase C.n bits) (ambientBlank C.n bits)
      (runLayered C.circ (zeroState C.n))) : EuclideanSpace ℝ (Qubits (ambientWidth C.n bits)))‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_ambientRebit, runLayered_preserves_born_weight]
  simp [zeroState, apply_ite]

/-- Read the requested original wires from the padded compiler, omitting all auxiliary wires. -/
def ambientReadout (bits : ℕ) (C : TargetCircuit) (x : Qubits (ambientWidth C.n bits)) : Option Str :=
  some (List.ofFn fun j => x (ambientData C.n bits (C.outW.get j)))

/-- The ideal padded real state has exactly the encoded target output law. -/
theorem realBornReadout_ambient_reference (bits : ℕ) (C : TargetCircuit) :
    realBornReadout
      (WithLp.toLp 2 (rebitWithWorkspace (ambientData C.n bits) (ambientPhase C.n bits)
        (ambientBlank C.n bits) (runLayered C.circ (zeroState C.n))) :
        EuclideanSpace ℝ (Qubits (ambientWidth C.n bits))) (ambientReadout bits C) =
      C.pushSome := by
  let ψ := runLayered C.circ (zeroState C.n)
  let v := rebitWithWorkspace (ambientData C.n bits) (ambientPhase C.n bits) (ambientBlank C.n bits) ψ
  funext z
  have hSum :
      (∑ x, if ambientReadout bits C x = z then (v x) ^ 2 else 0) =
        ∑ x : Qubits C.n, if some (List.ofFn fun j => x (C.outW.get j)) = z then ‖ψ x‖ ^ 2 else 0 := by
    rw [sum_eq_sum_ambientBasis _ (fun x hx => by simp [v, rebitWithWorkspace, if_neg hx])]
    simp only [ambientReadout, ambientBasis_data, v, rebitWithWorkspace_ambientBasis]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : some (List.ofFn fun j => x (C.outW.get j)) = z
    · simpa only [if_pos hx] using realifyState_marginal ψ x
    · simp only [if_neg hx, Finset.sum_const_zero]
  change (∑ x, if ambientReadout bits C x = z then (v x) ^ 2 else 0) = C.pushSome z
  rw [hSum]
  cases z with
  | none => simp [TargetCircuit.pushSome]
  | some s =>
    simp only [TargetCircuit.pushSome, Option.some.injEq]
    by_cases hs : ∃ y : Qubits C.outW.length, List.ofFn y = s
    · obtain ⟨y, rfl⟩ := hs
      simp only [List.ofFn_inj, Fintype.sum_ite_eq', TargetCircuit.outputDist]
      congr 1
      funext x
      simp only [funext_iff, ψ]
    · push Not at hs
      simp only [if_neg (hs _), Finset.sum_const_zero]

end QSampVerif.RealCompilerLayout
