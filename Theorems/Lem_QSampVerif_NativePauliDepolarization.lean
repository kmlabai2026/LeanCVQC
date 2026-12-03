import Theorems.Lem_QSampVerif_HNNativeTwirlChannels

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePauliTag
open scoped Matrix

private def flipMatrix {m : ℕ} (i : Fin m) : Matrix (Qubits m) (Qubits m) ℂ :=
  Matrix.of fun x y => if flipAt i x = y then 1 else 0

private theorem bitFlip_matrix {m : ℕ} (i : Fin m) :
    (nativeCircuitLinear (bitFlipWord i)).toMatrix' = flipMatrix i := by
  apply Matrix.mulVec_injective
  funext v
  rw [show (nativeCircuitLinear (bitFlipWord i)).toMatrix' *ᵥ v = runLayered (bitFlipWord i) v
    from wordOperator_mulVec _ _, run_bitFlipWord]
  funext x
  simp [Matrix.mulVec, dotProduct, flipMatrix, bitFlip, ite_mul]

private theorem bitPhase_matrix {m : ℕ} (i : Fin m) :
    (nativeCircuitLinear (bitPhaseWord i)).toMatrix' =
      Matrix.diagonal (fun x : Qubits m => answerSign (x i)) := by
  apply Matrix.mulVec_injective
  funext v
  rw [show (nativeCircuitLinear (bitPhaseWord i)).toMatrix' *ᵥ v = runLayered (bitPhaseWord i) v
    from wordOperator_mulVec _ _, run_bitPhaseWord]
  funext x
  rw [Matrix.mulVec_diagonal]
  rfl

theorem nativeBitFlipChannel_apply {m : ℕ} (i : Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ)
    (x y : Qubits m) :
    nativeWordChannel (bitFlipWord i) ρ x y = ρ (flipAt i x) (flipAt i y) := by
  change ((nativeCircuitLinear (bitFlipWord i)).toMatrix' * ρ *
    ((nativeCircuitLinear (bitFlipWord i)).toMatrix')ᴴ) x y = _
  rw [bitFlip_matrix]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flipMatrix, mul_ite]

theorem nativeBitPhaseChannel_apply {m : ℕ} (i : Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ)
    (x y : Qubits m) :
    nativeWordChannel (bitPhaseWord i) ρ x y = answerSign (x i) * answerSign (y i) * ρ x y := by
  change ((nativeCircuitLinear (bitPhaseWord i)).toMatrix' * ρ *
    ((nativeCircuitLinear (bitPhaseWord i)).toMatrix')ᴴ) x y = _
  rw [bitPhase_matrix]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  cases hx : x i <;> cases hy : y i <;> simp [answerSign, hy, Pi.star_apply]

/-- Average applying a native Pauli word with applying the identity. -/
noncomputable def fairNativeWord {m : ℕ} (c : Layered m) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] Matrix (Qubits m) (Qubits m) ℂ :=
  (1 / 2 : ℝ) • (LinearMap.id + nativeWordChannel c)

theorem fairNativeWord_apply {m : ℕ} (c : Layered m) (ρ : Matrix (Qubits m) (Qubits m) ℂ)
    (x y : Qubits m) :
    fairNativeWord c ρ x y = (1 / 2 : ℂ) * (ρ x y + nativeWordChannel c ρ x y) := by
  simp [fairNativeWord, Matrix.smul_apply, Complex.real_smul, Matrix.add_apply, mul_add]

/-- The native Z average erases exactly the off-diagonal blocks of its wire. -/
theorem nativeBitDephase_apply {m : ℕ} (i : Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ) (x y : Qubits m) :
    fairNativeWord (bitPhaseWord i) ρ x y = if x i = y i then ρ x y else 0 := by
  rw [fairNativeWord_apply, nativeBitPhaseChannel_apply]
  cases x i <;> cases y i <;> simp [answerSign] <;> ring

/-- Two native Pauli averages replace the chosen wire with the uniform bit,
retaining all other density entries and correlations with the spectator wires. -/
theorem nativeBitDepolarize_apply {m : ℕ} (i : Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ)
    (x y : Qubits m) :
    fairNativeWord (bitFlipWord i) (fairNativeWord (bitPhaseWord i) ρ) x y =
      if x i = y i then (1 / 2 : ℂ) * (∑ b : Bool, ρ (Function.update x i b) (Function.update y i b)) else 0 := by
  rw [fairNativeWord_apply, nativeBitFlipChannel_apply, nativeBitDephase_apply, nativeBitDephase_apply]
  simp only [flipAt_apply_eq]
  have hx := Function.update_eq_self i x
  have hy := Function.update_eq_self i y
  cases ex : x i <;> cases ey : y i
  all_goals
    rw [ex] at hx
    rw [ey] at hy
    simp [flipAt, ex, ey, hx, hy, add_comm]

/-- Uniform replacement of the selected data register. The outside register is
left in the partial trace of the input, with its entire matrix retained. -/
noncomputable def uniformOnWires {k m : ℕ} (e : Fin k ↪ Fin m)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) : Matrix (Qubits m) (Qubits m) ℂ := by
  classical
  exact Matrix.of fun x y => if x ∘ e = y ∘ e then (1 / 2 : ℂ) ^ k *
    ∑ r : Qubits k, ρ (Steane.replaceBits e x r) (Steane.replaceBits e y r) else 0

private theorem replaceBits_snoc {k m : ℕ} (e : Fin k ↪ Fin m) (i : Fin m) (hi : i ∉ Set.range e)
    (x : Qubits m) (r : Qubits k) (bit : Bool) :
    Steane.replaceBits (Fin.Embedding.snoc e hi) x (Fin.snoc r bit) =
      Function.update (Steane.replaceBits e x r) i bit := by
  funext j
  by_cases hij : j = i
  · subst j
    rw [Function.update_self]
    let f := Fin.Embedding.snoc e hi
    let rb : Qubits (k + 1) := Fin.snoc r bit
    have hFin : f (Fin.last k) = i := Fin.Embedding.snoc_last
    have hPoint : Steane.replaceBits f x rb (f (Fin.last k)) = rb (Fin.last k) :=
      Steane.replaceBits_inside f x rb (Fin.last k)
    exact ((congrArg (Steane.replaceBits f x rb) hFin.symm).trans hPoint).trans (by simp [rb])
  · rw [Function.update_of_ne hij]
    by_cases he : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := he
      have h : Steane.replaceBits (Fin.Embedding.snoc e hi) x (Fin.snoc r bit) (e a) = r a := by
        rw [← Fin.Embedding.snoc_castSucc (ha := hi) (i := a), Steane.replaceBits_inside, Fin.snoc_castSucc]
      rw [h, Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside e _ _ _ he]
      apply Steane.replaceBits_outside
      rintro ⟨a, ha⟩
      revert ha
      refine Fin.lastCases ?_ (fun b => ?_) a
      · rw [Fin.Embedding.snoc_last]
        exact fun h => hij h.symm
      · rw [Fin.Embedding.snoc_castSucc]
        exact fun h => he ⟨b, h⟩

private theorem restrict_snoc_eq {k m : ℕ} (e : Fin k ↪ Fin m) (i : Fin m) (hi : i ∉ Set.range e)
    (x y : Qubits m) :
    (x ∘ Fin.Embedding.snoc e hi = y ∘ Fin.Embedding.snoc e hi) ↔
      (x ∘ e = y ∘ e ∧ x i = y i) := by
  constructor
  · intro h
    constructor
    · funext a
      simpa only [Function.comp_apply, Fin.Embedding.snoc_castSucc] using congrFun h a.castSucc
    · simpa only [Function.comp_apply, Fin.Embedding.snoc_last] using congrFun h (Fin.last k)
  · rintro ⟨h, hLast⟩
    funext a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simpa only [Function.comp_apply, Fin.Embedding.snoc_last] using hLast
    · simpa only [Function.comp_apply, Fin.Embedding.snoc_castSucc] using congrFun h b

private theorem uniformOnWires_empty {m : ℕ} (e : Fin 0 ↪ Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ) :
    uniformOnWires e ρ = ρ := by
  classical
  ext x y
  have hXY : x ∘ e = y ∘ e := Subsingleton.elim _ _
  let t : Qubits 0 := fun i => i.elim0
  have hSum : (Finset.univ : Finset (Qubits 0)) = {t} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim i t
  have hr (z : Qubits m) : Steane.replaceBits e z t = z := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, _⟩ => i.elim0)
  simp only [uniformOnWires, Matrix.of_apply, if_pos hXY, pow_zero, one_mul,
    hSum, Finset.sum_singleton, hr]

private theorem uniformOnWires_snoc {k m : ℕ} (e : Fin k ↪ Fin m) (i : Fin m) (hi : i ∉ Set.range e)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) :
    uniformOnWires (Fin.Embedding.snoc e hi) ρ =
      uniformOnWires e (fairNativeWord (bitFlipWord i) (fairNativeWord (bitPhaseWord i) ρ)) := by
  classical
  ext x y
  simp only [uniformOnWires, Matrix.of_apply, restrict_snoc_eq]
  by_cases hxy : x ∘ e = y ∘ e
  · by_cases hSite : x i = y i
    · have hTerm (r : Qubits k) :
          (fairNativeWord (bitFlipWord i)) ((fairNativeWord (bitPhaseWord i)) ρ)
            (Steane.replaceBits e x r) (Steane.replaceBits e y r) =
          (1 / 2 : ℂ) * (∑ b : Bool, ρ
            (Steane.replaceBits (Fin.Embedding.snoc e hi) x (Fin.snoc r b))
            (Steane.replaceBits (Fin.Embedding.snoc e hi) y (Fin.snoc r b))) := by
        rw [nativeBitDepolarize_apply, Steane.replaceBits_outside e _ _ _ hi,
          Steane.replaceBits_outside e _ _ _ hi, if_pos hSite]
        simp only [replaceBits_snoc]
      simp only [hxy, hSite, and_self, if_true, hTerm]
      rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ]
      apply congrArg (fun z => ((1 / 2 : ℂ) ^ (k + 1)) * z)
      let g (t : Qubits (k + 1)) := ρ (Steane.replaceBits (Fin.Embedding.snoc e hi) x t)
        (Steane.replaceBits (Fin.Embedding.snoc e hi) y t)
      let f (p : Bool × Qubits k) := g (Fin.snoc p.2 p.1)
      calc
        _ = ∑ p : Bool × Qubits k, f p :=
          (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)) f g (fun _ => rfl)).symm
        _ = _ := (Fintype.sum_prod_type f).trans Finset.sum_comm
    · have hTerm (r : Qubits k) :
          (fairNativeWord (bitFlipWord i)) ((fairNativeWord (bitPhaseWord i)) ρ)
            (Steane.replaceBits e x r) (Steane.replaceBits e y r) = 0 := by
        rw [nativeBitDepolarize_apply, Steane.replaceBits_outside e _ _ _ hi,
          Steane.replaceBits_outside e _ _ _ hi, if_neg hSite]
      simp [hxy, hSite, hTerm]
  · simp [hxy]

/-- Data-wire embedding shared by the retained state and all native source
continuations. -/
def retainedDataEmbedding (n : ℕ) : Fin 9 ↪ Fin (regularTagWidth n) where
  toFun := retainedDataWire n
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change i.val + 1 + 1 = j.val + 1 + 1 at he
    omega

private def dataPrefixEmbedding (n : ℕ) {k : ℕ} (hk : k ≤ 9) : Fin k ↪ Fin (regularTagWidth n) :=
  (Fin.castLEEmb hk).trans (retainedDataEmbedding n)

private theorem prefixWire_snoc {n k : ℕ} (hk : k + 1 ≤ 9) :
    let e := dataPrefixEmbedding n (Nat.le_of_succ_le hk)
    let i := retainedDataWire n ⟨k, hk⟩
    ∃ h : i ∉ Set.range e, dataPrefixEmbedding n hk = Fin.Embedding.snoc e h := by
  dsimp only
  have h : retainedDataWire n (⟨k, hk⟩ : Fin 9) ∉
      Set.range (dataPrefixEmbedding n (Nat.le_of_succ_le hk)) := by
    rintro ⟨j, hj⟩
    change retainedDataEmbedding n (Fin.castLE (Nat.le_of_succ_le hk) j) =
      retainedDataEmbedding n ⟨k, hk⟩ at hj
    have he := congrArg Fin.val ((retainedDataEmbedding n).injective hj)
    change j.val = k at he
    omega
  refine ⟨h, ?_⟩
  apply Function.Embedding.ext
  intro j
  refine Fin.lastCases ?_ (fun a => ?_) j
  · rw [Fin.Embedding.snoc_last]
    rfl
  · rw [Fin.Embedding.snoc_castSucc]
    rfl

private theorem nativeGenerator_even {n k : ℕ} (hk : k < 9) :
    nativeTwirlGenerator n (2 * k) = nativeWordChannel (bitFlipWord (retainedDataWire n ⟨k, hk⟩)) := by
  have h : 2 * k < 19 := by omega
  change nativeWordChannel (if h : 2 * k < 19 then nativeSourceTwirlWord n ⟨2 * k, h⟩ else []) = _
  rw [dif_pos h]
  unfold nativeSourceTwirlWord
  simp only [show 2 * k < 18 by omega, dif_pos, show 2 * k % 2 = 0 by omega, if_true]
  congr
  omega

private theorem nativeGenerator_odd {n k : ℕ} (hk : k < 9) :
    nativeTwirlGenerator n (2 * k + 1) = nativeWordChannel (bitPhaseWord (retainedDataWire n ⟨k, hk⟩)) := by
  have h : 2 * k + 1 < 19 := by omega
  change nativeWordChannel (if h : 2 * k + 1 < 19 then nativeSourceTwirlWord n ⟨2 * k + 1, h⟩ else []) = _
  rw [dif_pos h]
  unfold nativeSourceTwirlWord
  simp only [show 2 * k + 1 < 18 by omega, dif_pos, show (2 * k + 1) % 2 ≠ 0 by omega, if_false]
  congr
  omega

private theorem nativeSourceTwirlPrefix_data {n k : ℕ} (hk : k ≤ 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    sourceTwirlPrefix (nativeTwirlGenerator n) (2 * k) ρ = uniformOnWires (dataPrefixEmbedding n hk) ρ := by
  induction k generalizing ρ with
  | zero => exact (uniformOnWires_empty _ _).symm
  | succ k ih =>
    have hk' : k ≤ 9 := Nat.le_of_succ_le hk
    have hh : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hh]
    simp only [sourceTwirlPrefix, LinearMap.comp_apply, nativeGenerator_even hk, nativeGenerator_odd hk]
    change sourceTwirlPrefix (nativeTwirlGenerator n) (2 * k)
      (fairNativeWord (bitFlipWord (retainedDataWire n ⟨k, hk⟩))
        (fairNativeWord (bitPhaseWord (retainedDataWire n ⟨k, hk⟩)) ρ)) = _
    rw [ih hk']
    obtain ⟨h, he⟩ := prefixWire_snoc (n := n) hk
    rw [he, uniformOnWires_snoc]

/-- The full native eighteen-stage source twirl is literally uniform replacement
of the nine data wires, with all residual and flag matrix entries retained. -/
theorem nativeFullTwirl_uniformData {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ = uniformOnWires (retainedDataEmbedding n) ρ := by
  have h := nativeSourceTwirlPrefix_data (n := n) (k := 9) le_rfl ρ
  have hE : dataPrefixEmbedding n (le_rfl : 9 ≤ 9) = retainedDataEmbedding n := by
    apply Function.Embedding.ext
    intro i
    rfl
  simpa only [hE] using h

/-- The physical flag average erases only its off-diagonal blocks, after
uniformly replacing the nine data wires. -/
theorem nativeFullTwirl_uniformData_dephasedFlag {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) (x y : Qubits (regularTagWidth n)) :
    fairNativeWord (bitPhaseWord (retainedFlagWire n)) (sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ) x y =
      if x (retainedFlagWire n) = y (retainedFlagWire n)
      then uniformOnWires (retainedDataEmbedding n) ρ x y else 0 := by
  rw [nativeBitDephase_apply, nativeFullTwirl_uniformData]


end QSampVerif.HNTest
