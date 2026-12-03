import Theorems.Lem_QSampVerif_HNNativeParityTensor
import Theorems.Lem_QSampVerif_HNNativeProbeKernel

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

theorem replacePrefix {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (x : Qubits c) (y : Qubits a) :
    Steane.replaceBits (Fin.castLEEmb (hab.trans hbc)) x y ∘ Fin.castLEEmb hbc =
      Steane.replaceBits (Fin.castLEEmb hab) (x ∘ Fin.castLEEmb hbc) y := by
  funext j
  let e := Fin.castLEEmb hab
  let f := Fin.castLEEmb hbc
  let u := Fin.castLEEmb (hab.trans hbc)
  change Steane.replaceBits u x y (f j) = Steane.replaceBits e (x ∘ f) y j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    change Steane.replaceBits u x y (u i) = Steane.replaceBits e (x ∘ f) y (e i)
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · have hU : ¬∃ i, u i = f j := fun ⟨i, hi⟩ => hj ⟨i, f.injective hi⟩
    rw [Steane.replaceBits_outside _ _ _ _ hU, Steane.replaceBits_outside _ _ _ _ hj]
    rfl

private theorem castPrefix_outside {k n : ℕ} (h : k ≤ n) (j : Fin n) (hj : k ≤ j.val) :
    ¬∃ i, Fin.castLEEmb h i = j := by
  rintro ⟨i, he⟩
  have hval := congrArg Fin.val he
  change i.val = j.val at hval
  have hi := i.isLt
  omega

/-- A native word on an initial subregister preserves the auxiliary padding
and acts exactly on the originally seeded live register. -/
theorem runEmbedded_auxiliarySeed {r k n : ℕ} (hr : r ≤ k) (hk : k ≤ n)
    (C : Layered r) (ψ : QState k) :
    runLayered (Steane.embedCircuit (Fin.castLEEmb (hr.trans hk)) C) (auxiliarySeed hk ψ) =
      auxiliarySeed hk (runLayered (Steane.embedCircuit (Fin.castLEEmb hr) C) ψ) := by
  funext x
  let e := Fin.castLEEmb (hr.trans hk)
  let f := Fin.castLEEmb hk
  let u := Fin.castLEEmb hr
  let ok (x : Qubits n) := ∀ j : Fin n, k ≤ j.val → x j = false
  have hStay (y : Qubits r) : ok (Steane.replaceBits e x y) ↔ ok x := by
    have hOff (j : Fin n) (hj : k ≤ j.val) : Steane.replaceBits e x y j = x j :=
      Steane.replaceBits_outside _ _ _ _ (castPrefix_outside (hr.trans hk) j (hr.trans hj))
    exact ⟨fun h j hj => (hOff j hj).symm.trans (h j hj), fun h j hj => (hOff j hj).trans (h j hj)⟩
  have hRead : (x ∘ f) ∘ u = x ∘ e := rfl
  rw [Steane.runEmbedded_apply]
  change runLayered C (fun y => auxiliarySeed hk ψ (Steane.replaceBits e x y)) (x ∘ e) = _
  by_cases hx : ok x
  · have hInput : (fun y => auxiliarySeed hk ψ (Steane.replaceBits e x y)) =
        fun y => ψ (Steane.replaceBits u (x ∘ f) y) := by
      funext y
      exact (if_pos ((hStay y).mpr hx)).trans (congrArg ψ (replacePrefix hr hk x y))
    have hOut : auxiliarySeed hk (runLayered (Steane.embedCircuit u C) ψ) x =
        runLayered (Steane.embedCircuit u C) ψ (x ∘ f) := if_pos hx
    rw [hInput, hOut, Steane.runEmbedded_apply, hRead]
  · have hInput : (fun y => auxiliarySeed hk ψ (Steane.replaceBits e x y)) = 0 := by
      funext y
      exact if_neg (fun hy => hx ((hStay y).mp hy))
    have hOut : auxiliarySeed hk (runLayered (Steane.embedCircuit u C) ψ) x = 0 := if_neg hx
    rw [hInput, hOut]
    change runLayered C (fun _ => 0) _ = 0
    rw [Steane.runLayered_zero]

private def bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)

private def restEqual (a b : Qubits 11) : Prop :=
  ∀ j : Fin 11, 9 ≤ j.val → a j = b j

private theorem replaceBits_bank_eq (x i : Qubits 11) (y : Qubits 9) :
    Steane.replaceBits bankPrefix x y = i ↔ y = i ∘ bankPrefix ∧ restEqual x i := by
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · funext a
      exact (Steane.replaceBits_inside bankPrefix x y a).symm.trans (congrFun h (bankPrefix a))
    · exact (Steane.replaceBits_outside _ _ _ _ (castPrefix_outside _ _ hj)).symm.trans (congrFun h j)
  · rintro ⟨h, hRest⟩
    funext j
    by_cases hj : j.val < 9
    · let a : Fin 9 := ⟨j.val, hj⟩
      have he : bankPrefix a = j := Fin.ext rfl
      rw [← he, Steane.replaceBits_inside]
      exact congrFun h a
    · have hOff : ¬∃ a, bankPrefix a = j := castPrefix_outside (by decide : 9 ≤ 11) j (by omega)
      rw [Steane.replaceBits_outside _ _ _ _ hOff]
      exact hRest j (by omega)

/-- Word matrix on the live EPR input, carrying the untouched two auxiliary
bits through without changing their labels. -/
def parityWithAux (b : Basis 9) (mask : Qubits 9) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  Matrix.of fun x i => if restEqual x i then parityMatrix b mask (x ∘ bankPrefix) (i ∘ bankPrefix) else 0

theorem parityWithAux_native (b : Basis 9) (mask : Qubits 9) (x i : Qubits 11) :
    runLayered (Steane.embedCircuit bankPrefix [parityWord (b, mask)]) (Pi.single i 1) x =
      parityWithAux b mask x i := by
  rw [Steane.runEmbedded_apply]
  change runLayer (parityWord (b, mask)) (fun y =>
    (Pi.single i 1 : QState 11) (Steane.replaceBits bankPrefix x y)) (x ∘ bankPrefix) = _
  unfold parityWithAux
  rw [Matrix.of_apply]
  by_cases hR : restEqual x i
  · rw [if_pos hR]
    have hInput : (fun y => (Pi.single i 1 : QState 11) (Steane.replaceBits bankPrefix x y)) =
        Pi.single (i ∘ bankPrefix) 1 := by
      funext y
      by_cases hy : y = i ∘ bankPrefix
      · rw [(replaceBits_bank_eq x i y).mpr ⟨hy, hR⟩, hy]
        simp
      · rw [Pi.single_eq_of_ne hy]
        exact Pi.single_eq_of_ne (fun h => hy ((replaceBits_bank_eq x i y).mp h).1) 1
    rw [hInput]
    exact parityWord_tensor b mask (x ∘ bankPrefix) (i ∘ bankPrefix)
  · rw [if_neg hR]
    have hInput : (fun y => (Pi.single i 1 : QState 11) (Steane.replaceBits bankPrefix x y)) =
        fun _ => 0 := by
      funext y
      exact Pi.single_eq_of_ne (fun h => hR ((replaceBits_bank_eq x i y).mp h).2) 1
    rw [hInput]
    exact congrFun (Steane.runLayered_zero [parityWord (b, mask)]) (x ∘ bankPrefix)

theorem parityWithAux_hermitian (b : Basis 9) (mask : Qubits 9) :
    (parityWithAux b mask)ᴴ = parityWithAux b mask := by
  ext x y
  have he : restEqual x y ↔ restEqual y x := ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp only [Matrix.conjTranspose_apply, parityWithAux, Matrix.of_apply]
  by_cases h : restEqual x y
  · rw [if_pos h, if_pos (he.mp h)]
    exact congrFun (congrFun (parityMatrix_hermitian b mask) (x ∘ bankPrefix)) (y ∘ bankPrefix)
  · rw [if_neg h, if_neg (fun hh => h (he.mpr hh)), star_zero]

theorem parityWithAux_aux_ne (b : Basis 9) (m : Qubits 9) (x y : Qubits 11)
    (i : Fin 11) (hi : 9 ≤ i.val) (h : x i ≠ y i) : parityWithAux b m x y = 0 := by
  unfold parityWithAux
  rw [Matrix.of_apply, if_neg (fun hR => h (hR i hi))]

theorem parityWithAux_flip_aux (b : Basis 9) (m : Qubits 9) (x y : Qubits 11)
    (i : Fin 11) (hi : 9 ≤ i.val) :
    parityWithAux b m (Function.update x i (!x i)) (Function.update y i (!y i)) = parityWithAux b m x y := by
  let u := Function.update x i (!x i)
  let v := Function.update y i (!y i)
  have hRestrict (z : Qubits 11) : Function.update z i (!z i) ∘ bankPrefix = z ∘ bankPrefix := by
    funext j
    apply Function.update_of_ne
    intro h
    have hv := congrArg Fin.val h
    change j.val = i.val at hv
    have hj := j.isLt
    omega
  have hRest : restEqual u v ↔ restEqual x y := by
    have hPoint (j : Fin 11) : u j = v j ↔ x j = y j := by
      by_cases hj : j = i
      · subst j
        change Function.update x i (!x i) i = Function.update y i (!y i) i ↔ _
        simp only [Function.update_self]
        cases x i <;> cases y i <;> decide
      · change Function.update x i (!x i) j = Function.update y i (!y i) j ↔ _
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact ⟨fun h j hj => (hPoint j).mp (h j hj), fun h j hj => (hPoint j).mpr (h j hj)⟩
  unfold parityWithAux
  simp only [Matrix.of_apply, hRestrict]
  exact if_congr hRest rfl rfl

theorem parityWithAux_matrix_native (b : Basis 9) (m : Qubits 9) :
    nativeSeedMatrix (Nat.le_refl 11) (Steane.embedCircuit bankPrefix [parityWord (b, m)]) =
      parityWithAux b m := by
  ext x i
  rw [nativeSeedMatrix_apply, auxiliarySeed_single]
  have hi : auxiliaryBasis (Nat.le_refl 11) i = i := by
    funext j
    exact Steane.replaceBits_inside (Fin.castLEEmb (Nat.le_refl 11)) (fun _ => false) i j
  rw [hi]
  exact parityWithAux_native b m x i

theorem parityWithAux_run (b : Basis 9) (m : Qubits 9) (ψ : QState 11) :
    runLayered (Steane.embedCircuit bankPrefix [parityWord (b, m)]) ψ =
      parityWithAux b m *ᵥ ψ := by
  rw [← parityWithAux_matrix_native, nativeSeedMatrix_mulVec]
  have h : auxiliarySeed (Nat.le_refl 11) ψ = ψ := by
    funext x
    have hClean : ∀ j : Fin 11, 11 ≤ j.val → x j = false := by
      intro j hj
      exact False.elim ((Nat.not_le_of_lt j.isLt) hj)
    exact if_pos hClean
  rw [h]

private def sourceAuxSplit : Qubits 11 ≃ Qubits 9 × Qubits 2 where
  toFun x := (x ∘ bankPrefix, fun j => x (Fin.natAdd 9 j))
  invFun p := @Fin.addCases 9 2 (fun _ => Bool) p.1 p.2
  left_inv x := by
    funext j
    exact Fin.addCases_castAdd_natAdd x j
  right_inv p := by
    apply Prod.ext
    · funext j
      exact @Fin.addCases_left 9 2 (fun _ => Bool) p.1 p.2 j
    · funext j
      exact @Fin.addCases_right 9 2 (fun _ => Bool) p.1 p.2 j

/-- Extend a source data operator by identity on the two live auxiliary bits. -/
def liftBankMatrix (P : Matrix (Qubits 9) (Qubits 9) ℂ) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  (P ⊗ₖ (1 : Matrix (Qubits 2) (Qubits 2) ℂ)).submatrix sourceAuxSplit sourceAuxSplit

theorem liftBankMatrix_mul (P Q : Matrix (Qubits 9) (Qubits 9) ℂ) :
    liftBankMatrix (P * Q) = liftBankMatrix P * liftBankMatrix Q := by
  rw [liftBankMatrix, liftBankMatrix, liftBankMatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

theorem liftBankMatrix_smul (u : ℂ) (P : Matrix (Qubits 9) (Qubits 9) ℂ) :
    liftBankMatrix (u • P) = u • liftBankMatrix P := by
  rw [liftBankMatrix, liftBankMatrix, Matrix.smul_kronecker]
  rfl

theorem parityWithAux_tensor (b : Basis 9) (m : Qubits 9) :
    parityWithAux b m = liftBankMatrix (parityMatrix b m) := by
  ext x y
  have hTail : restEqual x y ↔ (sourceAuxSplit x).2 = (sourceAuxSplit y).2 := by
    constructor
    · intro h
      funext j
      exact h _ (Nat.le_add_right _ _)
    · intro h j hj
      let t : Fin 2 := ⟨j.val - 9, by omega⟩
      have ht : Fin.natAdd 9 t = j := Fin.ext (by change 9 + (j.val - 9) = j.val; omega)
      rw [← ht]
      exact congrFun h t
  simp only [parityWithAux, Matrix.of_apply, liftBankMatrix, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : restEqual x y
  · rw [if_pos h, if_pos (hTail.mp h), mul_one]
    rfl
  · rw [if_neg h, if_neg (fun hh => h (hTail.mpr hh)), mul_zero]

private theorem basisSeed_factor (b : Basis 9) (v i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b) (basisOutcome v) i =
      if restEqual v i then bankRotation b (v ∘ bankPrefix) (i ∘ bankPrefix) else 0 := by
  rw [basisSeed_tensor, Fin.prod_univ_add (a := 9) (b := 2) (fun t : Fin 11 =>
    basisLocal b t (v t) (i t))]
  have hActive : (∏ t : Fin 9, basisLocal b (Fin.castAdd 2 t) (v (Fin.castAdd 2 t)) (i (Fin.castAdd 2 t))) =
      bankRotation b (v ∘ bankPrefix) (i ∘ bankPrefix) := by
    unfold bankRotation
    rw [Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro t _
    exact congrFun (congrFun (basisLocal_bank b t) _) _
  rw [hActive]
  by_cases hR : restEqual v i
  · rw [if_pos hR]
    have hIdle : (∏ t : Fin 2, basisLocal b (Fin.natAdd 9 t) (v (Fin.natAdd 9 t)) (i (Fin.natAdd 9 t))) = 1 := by
      apply Finset.prod_eq_one
      intro t _
      rw [basisLocal_tail, Matrix.one_apply, if_pos (hR (Fin.natAdd 9 t) (by simp))]
    rw [hIdle, mul_one]
  · rw [if_neg hR]
    unfold restEqual at hR
    push Not at hR
    obtain ⟨j, hj, he⟩ := hR
    let t : Fin 2 := ⟨j.val - 9, by omega⟩
    have ht : Fin.natAdd 9 t = j := Fin.ext (by change 9 + (j.val - 9) = j.val; omega)
    have hIdle : (∏ t : Fin 2, basisLocal b (Fin.natAdd 9 t) (v (Fin.natAdd 9 t)) (i (Fin.natAdd 9 t))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      rw [basisLocal_tail, ht]
      exact Matrix.one_apply_ne he
    rw [hIdle, mul_zero]

/-- The exact full native basis report diagonalizes the implemented
source parity, while preserving the two auxiliary coordinates. -/
theorem basisSeed_parity_measured (b : Basis 9) (mask : Qubits 9) (v i : Qubits 11) :
    let U := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)
    (∑ j, U (basisOutcome v) j * parityWithAux b mask j i) =
      answerSign (dotBits (v ∘ bankPrefix) mask) * U (basisOutcome v) i := by
  dsimp only
  simp_rw [basisSeed_factor b v]
  simp only [parityWithAux, Matrix.of_apply]
  by_cases hv : restEqual v i
  · rw [if_pos hv]
    let e : Qubits 9 ↪ Qubits 11 :=
      ⟨fun j => Steane.replaceBits bankPrefix v j, by
        intro a b he
        funext j
        have hh := congrFun he (bankPrefix j)
        change Steane.replaceBits bankPrefix v a (bankPrefix j) = Steane.replaceBits bankPrefix v b (bankPrefix j) at hh
        rwa [Steane.replaceBits_inside, Steane.replaceBits_inside] at hh⟩
    let f (j : Qubits 11) :=
      (if restEqual v j then bankRotation b (v ∘ bankPrefix) (j ∘ bankPrefix) else 0) *
        (if restEqual j i then parityMatrix b mask (j ∘ bankPrefix) (i ∘ bankPrefix) else 0)
    let image := Finset.univ.map e
    have hImage : (∑ j ∈ image, f j) = ∑ j, f j := by
      apply Finset.sum_subset (Finset.subset_univ image)
      intro j _ hj
      have hEq : ¬restEqual v j := by
        intro he
        apply hj
        refine Finset.mem_map.mpr ⟨j ∘ bankPrefix, Finset.mem_univ _, ?_⟩
        exact (replaceBits_bank_eq v j (j ∘ bankPrefix)).mpr ⟨rfl, he⟩
      unfold f
      rw [if_neg hEq, zero_mul]
    change (∑ j, f j) = _
    rw [← hImage, Finset.sum_map]
    have hTerm (j : Qubits 9) :
        f (e j) = bankRotation b (v ∘ bankPrefix) j * parityMatrix b mask j (i ∘ bankPrefix) := by
      have hj (t : Fin 11) (ht : 9 ≤ t.val) : e j t = v t :=
        Steane.replaceBits_outside _ _ _ _ (castPrefix_outside _ _ ht)
      have hRead : e j ∘ bankPrefix = j := funext (Steane.replaceBits_inside bankPrefix v j)
      have hf : restEqual v (e j) := fun t ht => (hj t ht).symm
      have hg : restEqual (e j) i := fun t ht => (hj t ht).trans (hv t ht)
      unfold f
      rw [if_pos hf, if_pos hg, hRead]
    simp_rw [hTerm]
    change (bankRotation b * parityMatrix b mask) (v ∘ bankPrefix) (i ∘ bankPrefix) = _
    rw [parityMatrix_measured, Matrix.diagonal_mul]
  · rw [if_neg hv, mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : restEqual v j
    · have hji : ¬restEqual j i := fun h => hv (fun t ht => (hj t ht).trans (h t ht))
      rw [if_neg hji, mul_zero]
    · rw [if_neg hj, zero_mul]

end

end QSampVerif.HNTest.NativeMeasurement
