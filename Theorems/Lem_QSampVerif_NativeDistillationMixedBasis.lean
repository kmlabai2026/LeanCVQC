import Theorems.Lem_QSampVerif_NativeDistillationRoundAction
import Theorems.Lem_QSampVerif_GadgetPhysicalMeasurement
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary NativeFixedTranscript
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n

/-- The wires outside a native distillation node are retained in their
original computational basis. -/
abbrev DistillationReference {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) :=
  {q : Fin ambient // q ∉ Set.range place} → Bool

private def distillationWireOrder {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) :
    ((Fin 4 × Fin n) ⊕ {q : Fin ambient // q ∉ Set.range place}) ≃ Fin ambient :=
  ((Equiv.ofInjective place place.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)

/-- Change coordinates from the full prover basis to the four aligned
binary words and the unmodified reference wires. -/
def distillationBasisChart {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) :
    Qubits ambient ≃ Copies n × DistillationReference place :=
  let wires := distillationWireOrder place
  let chart := (Equiv.arrowCongr wires.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let copies := (Equiv.curry (Fin 4) (Fin n) Bool).trans (Equiv.piCongrRight fun _ : Fin 4 => (bitsEquiv n).symm)
  chart.trans (copies.prodCongr (Equiv.refl _))

theorem distillationBasisChart_copy {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient)
    (x : Qubits ambient) (j : Fin 4) :
    bitsEquiv n ((distillationBasisChart place x).1 j) = fun i => x (place (j,i)) := by
  change bitsEquiv n ((bitsEquiv n).symm (fun i => x (place (j,i)))) = _
  exact (bitsEquiv n).apply_symm_apply _

theorem distillationBasisChart_reference {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient)
    (x : Qubits ambient) (q : {q : Fin ambient // q ∉ Set.range place}) :
    (distillationBasisChart place x).2 q = x q.val := rfl

private theorem distillationBasisChart_pullback {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x : Qubits ambient) :
    distillationBasisChart place (distillationNodeBasis pattern place x) =
      (mixedControlBackward (publicFrameSplit pattern) (distillationBasisChart place x).1,
        (distillationBasisChart place x).2) := by
  apply Prod.ext
  · funext j
    apply (bitsEquiv n).injective
    funext i
    rw [distillationBasisChart_copy]
    dsimp only
    rw [distillationNodeBasis_at]
    change _ = decide (mixedControlBackward (publicFrameSplit pattern) (distillationBasisChart place x).1 j i = 1)
    rw [mixedControlBackward_publicFrame_coordinate]
    cases pattern i with
    | false =>
      simp only [distillationColumnBasis,Bool.false_eq_true,if_false,transversalBackward_coordinate]
      congr 1
      funext k
      exact (congrFun (distillationBasisChart_copy place x k) i).symm
    | true =>
      simp only [distillationColumnBasis,if_true,transversalBackwardReverse_coordinate]
      congr 1
      funext k
      exact (congrFun (distillationBasisChart_copy place x k) i).symm
  · funext q
    rw [distillationBasisChart_reference,distillationBasisChart_reference,distillationNodeBasis_outside _ _ _ _ q.property]

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem hMat_wordEntry (a b : ZMod 2) :
    hMat (decide (a = 1)) (decide (b = 1)) = ((Real.sqrt 2)⁻¹ : ℝ) * sign (a*b) := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;> simp [ha,hb,hMat,sign]

private theorem identity_wordEntry (a b : ZMod 2) :
    (1 : Matrix Bool Bool ℂ) (decide (a = 1)) (decide (b = 1)) = if a = b then 1 else 0 := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;> simp [ha,hb,Matrix.one_apply]

private theorem wordHadamard_product {n : ℕ} (x y : Word n) :
    (∏ i : Fin n, hMat (bitsEquiv n x i) (bitsEquiv n y i)) = wordHadamard n x y := by
  change (∏ i : Fin n, hMat (decide (x i = 1)) (decide (y i = 1))) = _
  simp only [hMat_wordEntry,Finset.prod_mul_distrib,← sign_sum,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,wordHadamard,Matrix.of_apply,plusTrapAmplitude,dotProduct]

private theorem wordIdentity_product {n : ℕ} (x y : Word n) :
    (∏ i : Fin n, (1 : Matrix Bool Bool ℂ) (bitsEquiv n x i) (bitsEquiv n y i)) = (1 : Matrix (Word n) (Word n) ℂ) x y := by
  change (∏ i : Fin n, (1 : Matrix Bool Bool ℂ) (decide (x i = 1)) (decide (y i = 1))) = _
  simp only [identity_wordEntry]
  simp only [Finset.prod_ite_zero,Finset.mem_univ,true_implies,funext_iff,
    Matrix.one_apply,Finset.prod_const,one_pow]

private def patternWires {n : ℕ} (pattern : Fin n → Bool) :
    Fin (Fintype.card {i // pattern i = false}) ⊕ Fin (Fintype.card {i // pattern i = true}) ≃ Fin n :=
  let q := Equiv.subtypeEquivRight (fun j : Fin n => show pattern j = true ↔ ¬ pattern j = false by cases pattern j <;> simp)
  let a := (Fintype.equivFin {i // pattern i = false}).symm
  let b := (Fintype.equivFin {i // pattern i = true}).symm.trans q
  (a.sumCongr b).trans (Equiv.sumCompl (fun i => pattern i = false))

private theorem patternMeasurement_product {n : ℕ} (pattern : Fin n → Bool) (x y : Word n) :
    (∏ i : Fin n, (if pattern i then hMat else 1) (bitsEquiv n x i) (bitsEquiv n y i)) =
      basisRotate (publicFrameSplit pattern) x y ∧
    (∏ i : Fin n, (if pattern i then 1 else hMat) (bitsEquiv n x i) (bitsEquiv n y i)) =
      basisComplement (publicFrameSplit pattern) x y := by
  let E := patternWires pattern
  let p := publicFrameSplit pattern
  let hx (i : Fin n) := bitsEquiv n x i
  let hy (i : Fin n) := bitsEquiv n y i
  have ha (i : Fin (Fintype.card {i // pattern i = false})) :
      pattern (E (.inl i)) = false :=
    ((Fintype.equivFin {i // pattern i = false}).symm i).property
  have hb (i : Fin (Fintype.card {i // pattern i = true})) :
      pattern (E (.inr i)) = true :=
    ((Fintype.equivFin {i // pattern i = true}).symm i).property
  have ha' (w : Word n) (i : Fin (Fintype.card {i // pattern i = false})) :
      bitsEquiv n w (E (.inl i)) = bitsEquiv _ (p w).1 i := rfl
  have hb' (w : Word n) (i : Fin (Fintype.card {i // pattern i = true})) :
      bitsEquiv n w (E (.inr i)) = bitsEquiv _ (p w).2 i := rfl
  constructor
  · rw [← E.prod_comp (fun i => (if pattern i then hMat else 1) (hx i) (hy i)),Fintype.prod_sum_type]
    simp only [ha,hb,Bool.false_eq_true,if_false,if_true,hx,hy,ha',hb',wordIdentity_product,wordHadamard_product,
      basisRotate,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,p]
  · rw [← E.prod_comp (fun i => (if pattern i then 1 else hMat) (hx i) (hy i)),Fintype.prod_sum_type]
    simp only [ha,hb,Bool.false_eq_true,if_false,if_true,hx,hy,ha',hb',wordIdentity_product,wordHadamard_product,
      basisComplement,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,p]

/-- Pulling back the wire coordinates pulls back the public partial
Hadamard pattern on exactly the same wires. -/
theorem mixedSingleWalsh_wireReindex {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin m → Bool)
    (ψ : Word n → ℂ) (x : Word m) :
    mixedSingleWalsh (publicFrameSplit p) (fun y => ψ (y ∘ e)) x =
      mixedSingleWalsh (publicFrameSplit (p ∘ e)) ψ (x ∘ e) := by
  have hEntry (y : Word m) :
      basisRotate (publicFrameSplit p) x y = basisRotate (publicFrameSplit (p ∘ e)) (x ∘ e) (y ∘ e) := by
    rw [← (patternMeasurement_product p x y).1,← (patternMeasurement_product (p ∘ e) (x ∘ e) (y ∘ e)).1]
    exact (Equiv.prod_comp e (fun i => (if p i then hMat else 1) (bitsEquiv m x i) (bitsEquiv m y i))).symm
  rw [← productSplit_word,← productSplit_word]
  simp only [Matrix.mulVec,dotProduct,hEntry]
  let E : Word m ≃ Word n := Equiv.arrowCongr e.symm (Equiv.refl _)
  exact Equiv.sum_comp E (fun y => basisRotate (publicFrameSplit (p ∘ e)) (x ∘ e) y * ψ y)

theorem mixedSingleWalsh_allFalse {n : ℕ} (ψ : Word n → ℂ) :
    mixedSingleWalsh (publicFrameSplit (fun _ : Fin n => false)) ψ = ψ := by
  have h : basisRotate (publicFrameSplit (fun _ : Fin n => false)) = 1 := by
    ext x y
    rw [← (patternMeasurement_product (fun _ : Fin n => false) x y).1]
    exact wordIdentity_product x y
  funext x
  rw [← productSplit_word,h,Matrix.one_mulVec]

theorem mixedSingleWalsh_allTrue {n : ℕ} (ψ : Word n → ℂ) :
    mixedSingleWalsh (publicFrameSplit (fun _ : Fin n => true)) ψ = binaryWalsh ψ := by
  have h : basisRotate (publicFrameSplit (fun _ : Fin n => true)) = wordHadamard n := by
    ext x y
    rw [← (patternMeasurement_product (fun _ : Fin n => true) x y).1]
    exact wordHadamard_product x y
  funext x
  rw [← productSplit_word,h,wordHadamard_apply]

private theorem distillationReadMatrix_outside {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (q : Fin ambient) (h : q ∉ Set.range place) :
    distillationReadMatrix pattern place q = 1 := by
  unfold distillationReadMatrix
  rw [if_neg]
  rintro ⟨i,hi,_⟩
  exact h ⟨_,hi⟩

private theorem distillationReadMatrix_survivor {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) :
    distillationReadMatrix pattern place (place (0,i)) = 1 := by
  unfold distillationReadMatrix
  rw [if_neg]
  rintro ⟨j,hj,_⟩
  have he := congrArg Prod.fst (place.injective hj)
  exact (Fin.succ_ne_zero _) he

private theorem distillationReadMatrix_report {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (j : Fin 3) (i : Fin n) :
    distillationReadMatrix pattern place (place (j.succ,i)) =
      if (if j = 1 then !pattern i else pattern i) then hMat else 1 := by
  have h : fourCopyReadout place (finProdFinEquiv (j,i)) = place (j.succ,i) :=
    congrArg (fun p : Fin 3 × Fin n => place (p.1.succ,p.2)) (finProdFinEquiv.symm_apply_apply (j,i))
  rw [← h,distillationReadMatrix_at]
  simp only [measuredPattern,Equiv.symm_apply_apply]

private theorem distillationReadBank_product {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x y : Qubits ambient) :
    (∏ j : Fin 4, ∏ i : Fin n, distillationReadMatrix pattern place (place (j,i))
      (x (place (j,i))) (y (place (j,i)))) =
      mixedPhysicalMeasurement (publicFrameSplit pattern)
        (distillationBasisChart place x).1 (distillationBasisChart place y).1 := by
  let a := (distillationBasisChart place x).1
  let b := (distillationBasisChart place y).1
  simp only [mixedPhysicalMeasurement,measurementBank,Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro j _
  have hX (i : Fin n) : x (place (j,i)) = bitsEquiv n (a j) i :=
    (congrFun (distillationBasisChart_copy place x j) i).symm
  have hY (i : Fin n) : y (place (j,i)) = bitsEquiv n (b j) i :=
    (congrFun (distillationBasisChart_copy place y j) i).symm
  simp only [hX,hY]
  fin_cases j
  · change (∏ i : Fin n, distillationReadMatrix pattern place (place (0,i))
        (bitsEquiv n (a 0) i) (bitsEquiv n (b 0) i)) = (1 : Matrix (Word n) (Word n) ℂ) (a 0) (b 0)
    simpa only [distillationReadMatrix_survivor] using wordIdentity_product (a 0) (b 0)
  · change (∏ i : Fin n, distillationReadMatrix pattern place (place ((0 : Fin 3).succ,i))
        (bitsEquiv n (a 1) i) (bitsEquiv n (b 1) i)) = basisRotate (publicFrameSplit pattern) (a 1) (b 1)
    simpa only [distillationReadMatrix_report,show (0 : Fin 3) ≠ 1 by decide,if_false] using
      (patternMeasurement_product pattern (a 1) (b 1)).1
  · change (∏ i : Fin n, distillationReadMatrix pattern place (place ((1 : Fin 3).succ,i))
        (bitsEquiv n (a 2) i) (bitsEquiv n (b 2) i)) = basisComplement (publicFrameSplit pattern) (a 2) (b 2)
    simp only [distillationReadMatrix_report,if_true]
    have h (c : Bool) : (if !c then hMat else 1) = if c then 1 else hMat := by cases c <;> rfl
    simpa only [h] using (patternMeasurement_product pattern (a 2) (b 2)).2
  · change (∏ i : Fin n, distillationReadMatrix pattern place (place ((2 : Fin 3).succ,i))
        (bitsEquiv n (a 3) i) (bitsEquiv n (b 3) i)) = basisRotate (publicFrameSplit pattern) (a 3) (b 3)
    simpa only [distillationReadMatrix_report,show (2 : Fin 3) ≠ 1 by decide,if_false] using
      (patternMeasurement_product pattern (a 3) (b 3)).1

private theorem distillationReadMatrix_fiber {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x y : Qubits ambient) :
    rowTensor (distillationReadMatrix pattern place) x y =
      if (distillationBasisChart place x).2 = (distillationBasisChart place y).2 then
        mixedPhysicalMeasurement (publicFrameSplit pattern)
          (distillationBasisChart place x).1 (distillationBasisChart place y).1
      else 0 := by
  let E := distillationWireOrder place
  let f q := distillationReadMatrix pattern place q (x q) (y q)
  change (∏ q, f q) = _
  rw [← E.prod_comp f,Fintype.prod_sum_type]
  change ((∏ p : Fin 4 × Fin n, f (place p)) *
    ∏ q : {q : Fin ambient // q ∉ Set.range place}, f q.val) = _
  rw [Fintype.prod_prod_type]
  change ((∏ j : Fin 4, ∏ i : Fin n, distillationReadMatrix pattern place (place (j,i))
    (x (place (j,i))) (y (place (j,i)))) *
      ∏ q : {q : Fin ambient // q ∉ Set.range place}, f q.val) = _
  rw [distillationReadBank_product]
  have hAt (q : {q : Fin ambient // q ∉ Set.range place}) :
      distillationReadMatrix pattern place q.val = 1 := distillationReadMatrix_outside pattern place q.val q.property
  have hRef : (∏ q : {q : Fin ambient // q ∉ Set.range place}, f q.val) =
      if (distillationBasisChart place x).2 = (distillationBasisChart place y).2 then 1 else 0 := by
    simp only [f,hAt,Matrix.one_apply,Finset.prod_ite_zero,
      Finset.mem_univ,true_implies,Finset.prod_const,one_pow,funext_iff,distillationBasisChart_reference]
  rw [hRef]
  split <;> simp

/-- The literal distillation circuit applies the mixed CSS measurement
bank after the specified CNOT pullback in each unchanged reference fiber. -/
theorem nativeDistillationRound_mixedBasis {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) :
    runLayered (nativeDistillationRound pattern place).circ ψ x =
      let C := distillationBasisChart place
      (mixedPhysicalMeasurement (publicFrameSplit pattern) *ᵥ
        (fun y => ψ (C.symm (mixedControlBackward (publicFrameSplit pattern) y,(C x).2)))) (C x).1 := by
  let C := distillationBasisChart place
  rw [nativeDistillationRound_action]
  simp only [Matrix.mulVec,dotProduct,distillationReadMatrix_fiber]
  let f (y : Qubits ambient) :=
    (if (C x).2 = (C y).2 then mixedPhysicalMeasurement (publicFrameSplit pattern) (C x).1 (C y).1 else 0) *
      ψ (distillationNodeBasis pattern place y)
  change (∑ y, f y) = _
  rw [← C.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have hPullback (s : DistillationReference place) :
      distillationNodeBasis pattern place (C.symm (y,s)) =
        C.symm (mixedControlBackward (publicFrameSplit pattern) y,s) := by
    apply C.injective
    simpa only [C,Equiv.apply_symm_apply] using distillationBasisChart_pullback pattern place (C.symm (y,s))
  simp only [f,Equiv.apply_symm_apply,hPullback,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

/-- Read the actual three measured words in the original wire order. -/
def distillationRawBits {n : ℕ} (r : Fin 3 → Word n) : Qubits (3*n) := fun i =>
  let p := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i
  bitsEquiv n (r p.1) p.2

/-- Encode the actual three measured words as the native reply string. -/
def distillationRawReport {n : ℕ} (r : Fin 3 → Word n) : Str := List.ofFn (distillationRawBits r)

/-- The measured three-copy words enumerate each native report once. -/
def distillationRawEquiv (n : ℕ) : (Fin 3 → Word n) ≃ Qubits (3*n) :=
  (Equiv.piCongrRight (fun _ : Fin 3 => bitsEquiv n)).trans
    ((Equiv.curry (Fin 3) (Fin n) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))

theorem distillationRawEquiv_apply {n : ℕ} (r : Fin 3 → Word n) :
    distillationRawEquiv n r = distillationRawBits r := rfl

theorem distillationRawReport_injective {n : ℕ} : Function.Injective (@distillationRawReport n) := by
  intro a b h
  funext j
  apply (bitsEquiv n).injective
  funext i
  have he := congrFun (List.ofFn_injective h) (finProdFinEquiv (j,i))
  simpa only [distillationRawBits,Equiv.symm_apply_apply] using he

/-- The native prover reports copies two through four from the exact
same physical basis chart as the mixed measurement. -/
theorem nativeDistillationRound_readout {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x : Qubits ambient) :
    (nativeDistillationRound pattern place).outW.map x =
      distillationRawReport (fun j => (distillationBasisChart place x).1 j.succ) := by
  change (List.ofFn (fourCopyReadout place)).map x = _
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let p := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i
  exact (congrFun (distillationBasisChart_copy place x p.1.succ) p.2).symm

/-- A literal reported native branch is a projection onto its three
measured words, with the compatible amplitudes given by the same mixed
measurement on the untouched reference fiber. -/
theorem nativeDistillationRound_rawMixedBasis {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (r : Fin 3 → Word n) (ψ : QState ambient)
    (msg : Str) (x : Qubits ambient) :
    rawResponse (some (nativeDistillationRound pattern place)) msg (distillationRawReport r) ψ x =
      let C := distillationBasisChart place
      if (fun j : Fin 3 => (C x).1 j.succ) = r then
        (mixedPhysicalMeasurement (publicFrameSplit pattern) *ᵥ
          (fun y => ψ (C.symm (mixedControlBackward (publicFrameSplit pattern) y,(C x).2)))) (C x).1
      else 0 := by
  simp only [rawResponse,nativeDistillationRound_readout,distillationRawReport_injective.eq_iff]
  have hLoad : loadX (nativeDistillationRound pattern place).inW (padEnc msg) ψ = ψ := by
    unfold loadX
    have hm (j : Fin ambient) : xmask (nativeDistillationRound pattern place).inW (padEnc msg) j = false := rfl
    simp only [hm,Bool.xor_false]
  rw [hLoad,nativeDistillationRound_mixedBasis]

end

end QSampVerif.Distillation
