import Theorems.Lem_QSampVerif_NativeSourceTagContinued
import Theorems.Lem_QSampVerif_NativeSourceTagTapeDefect
import Theorems.Lem_QSampVerif_NativeSourceAttemptPaths

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

/-- The selected original retained preparation at one fixed encrypted
first record, with its actual postprocessing on the physical workspace. -/
structure NativeSourceFixedIdealCall (S : QFHEScheme) (κ L n : ℕ) where
  first : RoundStep n
  next : RoundStep n
  choice : NativeSourceChoice
  ideal : choice.ideal = true
  record : SourceRecord S κ L first
  label : Qubits 9
  before : Matrix (Qubits n) (Qubits n) ℂ
  after : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ

private theorem fixedSourceBefore {A B C I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (pre : Matrix B A ℂ) (K : I → Matrix C B ℂ) (ρ : Matrix A A ℂ) :
    krausApply (fun i => K i * pre) ρ = krausApply K (pre * ρ * preᴴ) := by
  simp only [krausApply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem fixedSourceBefore_bank {A T : Type*} [Fintype A] [Fintype T] [DecidableEq T]
    (pre ρ : Matrix A A ℂ) (τ : Matrix T T ℂ) :
    (pre ⊗ₖ (1 : Matrix T T ℂ)) * (ρ ⊗ₖ τ) * (pre ⊗ₖ (1 : Matrix T T ℂ))ᴴ = (pre * ρ * preᴴ) ⊗ₖ τ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

namespace NativeSourceFixedIdealCall

variable {S : QFHEScheme} {κ L n : ℕ}

noncomputable def original (J : NativeSourceFixedIdealCall S κ L n) :
    IdealTwirlCoins → Matrix (Qubits (regularTagWidth n)) (Qubits n) ℂ :=
  fun c => J.after * (nativeCompleteSourceCall S κ L J.first J.next J.choice).op (J.label,.inr (c,J.record)) * J.before

noncomputable def supplied (J : NativeSourceFixedIdealCall S κ L n) (b : Bool) :
    Qubits 9 → Matrix (Qubits (regularTagWidth n)) (Qubits n × Qubits 9) ℂ :=
  let A := retainedRecordOperator S κ L J.first J.next J.choice.anchor J.choice.reference J.record
  fun q => J.after.submatrix id (retainedLayoutBasis n).symm * nativeSourceSupplyBankKraus A b q *
    (J.before ⊗ₖ (1 : Matrix (Qubits 9) (Qubits 9) ℂ))

noncomputable def bank (J : NativeSourceFixedIdealCall S κ L n) (b : Bool) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  let B := sourceBankState J.choice.axes J.label
  if b then B.map star else B

theorem bank_apply (J : NativeSourceFixedIdealCall S κ L n) (b : Bool) (x y : Qubits 9) :
    J.bank b x y = ∏ j, orientedSourceTagState b (J.choice.axes j, J.label j) (x j) (y j) := by
  cases b <;> simp only [bank, orientedSourceTagState, Bool.false_eq_true, if_false, if_true,
    Matrix.map_apply, sourceBankState, Matrix.of_apply, star_prod]

/-- Change the private input labels while retaining the exact encrypted
source record, operator, and surrounding original work. -/
def withLabels (J : NativeSourceFixedIdealCall S κ L n) (label : Fin 9 → Axis × Bool) :
    NativeSourceFixedIdealCall S κ L n :=
  { J with choice := { J.choice with axes := fun j => (label j).1 }, label := fun j => (label j).2 }

theorem withLabels_supplied (J : NativeSourceFixedIdealCall S κ L n) (label : Fin 9 → Axis × Bool)
    (b : Bool) : (J.withLabels label).supplied b = J.supplied b := rfl

/-- Summing the original native twirl coins yields exactly the two
copied-orientation source calls on their respective supplied banks. -/
theorem sum_orientation (J : NativeSourceFixedIdealCall S κ L n) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    krausApply J.original ρ = (1 / 512 : ℂ) • ∑ b : Bool, krausApply (J.supplied b) (ρ ⊗ₖ J.bank b) := by
  unfold original supplied bank
  rw [fixedSourceBefore]
  simp_rw [fixedSourceBefore ((J.before ⊗ₖ (1 : Matrix (Qubits 9) (Qubits 9) ℂ))), fixedSourceBefore_bank]
  exact nativeCompleteSourceCall_fixedRecord_continued S κ L J.first J.next J.choice J.ideal J.label J.record
    (J.before * ρ * J.beforeᴴ) J.after

end NativeSourceFixedIdealCall

private noncomputable def fixedSourceKrausLinear {A B I : Type*} [Fintype A] [Fintype I]
    (K : I → Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun ρ := krausApply K ρ
  map_add' x y := by simp only [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

private noncomputable def fixedSourceBankLinear {A B T I : Type*} [Fintype A] [Fintype T] [Fintype I]
    (K : I → Matrix B (A × T) ℂ) (t : Matrix T T ℂ) : Matrix A A ℂ →ₗ[ℝ] Matrix B B ℂ :=
  let addTag : Matrix A A ℂ →ₗ[ℝ] Matrix (A × T) (A × T) ℂ := {
    toFun x := x ⊗ₖ t
    map_add' x y := Matrix.add_kronecker x y t
    map_smul' c x := Matrix.smul_kronecker c x t }
  (fixedSourceKrausLinear K).comp addTag

private theorem nativeSourceFixedIdealCall_linear_orientation {S : QFHEScheme} {κ L n : ℕ}
    (J : NativeSourceFixedIdealCall S κ L n) :
    fixedSourceKrausLinear J.original =
      ∑ b : Bool, (1 / 512 : ℝ) • fixedSourceBankLinear (J.supplied b) (J.bank b) := by
  ext ρ : 1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change krausApply J.original ρ = ∑ b : Bool, (1 / 512 : ℝ) • krausApply (J.supplied b) (ρ ⊗ₖ J.bank b)
  have hScale : ((1 / 512 : ℝ) : ℂ) = 1 / 512 := by norm_num
  rw [← Finset.smul_sum]
  change krausApply J.original ρ =
    ((1 / 512 : ℝ) : ℂ) • ∑ b, krausApply (J.supplied b) (ρ ⊗ₖ J.bank b)
  rw [hScale]
  exact J.sum_orientation ρ

private theorem tagHistory_krausLeft {A B T I J : Type*} [Fintype A] [Fintype T] [Fintype I] [Fintype J]
    (K : I → Matrix B (A × T) ℂ) (t : Matrix T T ℂ) :
    fixedSourceBankLinear (Sum.elim K (fun _ : J => 0)) t = fixedSourceBankLinear K t := by
  ext ρ : 1
  simp only [fixedSourceBankLinear, fixedSourceKrausLinear, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, krausApply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.zero_mul, Finset.sum_const_zero, add_zero]

private theorem tagHistory_krausRight {A B T I J : Type*} [Fintype A] [Fintype T] [Fintype I] [Fintype J]
    (K : J → Matrix B (A × T) ℂ) (t : Matrix T T ℂ) :
    fixedSourceBankLinear (Sum.elim (fun _ : I => 0) K) t = fixedSourceBankLinear K t := by
  ext ρ : 1
  simp only [fixedSourceBankLinear, fixedSourceKrausLinear, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, krausApply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.zero_mul, Finset.sum_const_zero, zero_add]

private theorem tagHistory_defect {A B T I : Type*} [Fintype A] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq A]
    (K : I → Matrix B A ℂ) (τ : Matrix T T ℂ) (hTrace : τ.trace = 1) :
    fixedSourceBankLinear (nativeTagTapeIgnoreBankKraus K) τ = fixedSourceKrausLinear K := by
  ext ρ : 1
  change krausApply (nativeTagTapeIgnoreBankKraus K) (ρ ⊗ₖ τ) = krausApply K ρ
  rw [nativeTagTapeIgnoreBankKraus_apply, hTrace, one_smul]

/-- The source responses to supplied states depend on the original
fixed records and copied orientations. The ideal input labels only
specify the incoming fresh states. -/
noncomputable def nativeSourceFixedTagHistoryKraus {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*)
    (bad : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (s : Fin K → Bool) (i : Fin K) :
    (Qubits 9 ⊕ (I i × Qubits 9)) →
      Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val) × Qubits 9) ℂ :=
  if i ∈ D then Sum.elim (fun _ => 0) (nativeTagTapeIgnoreBankKraus (bad i))
  else Sum.elim ((J i).supplied (s i)) (fun _ => 0)

theorem nativeSourceFixedTagHistoryKraus_withLabels {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*)
    (bad : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (s : Fin K → Bool) (label : Fin K → Fin 9 → Axis × Bool) :
    nativeSourceFixedTagHistoryKraus (fun i => (J i).withLabels (label i)) D I bad s =
      nativeSourceFixedTagHistoryKraus J D I bad s := rfl

/-- Keep the original preparation branch at pristine calls and the
specified physical response at designated defects. -/
noncomputable def nativeSourceFixedHistoryOriginalStep {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (bad : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (i : Fin K) : Matrix (Qubits (nativeSourceWidth n i.val)) (Qubits (nativeSourceWidth n i.val)) ℂ →ₗ[ℝ]
      Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n (i.val+1))) ℂ :=
  if i ∈ D then fixedSourceKrausLinear (bad i) else fixedSourceKrausLinear (J i).original

noncomputable def nativeSourceFixedOrientationWeight {K : ℕ} (D : Finset (Fin K)) : ℝ :=
  ∏ i : Fin K, if i ∈ D then 1 / 2 else 1 / 512

/-- On a fixed original raw history, resolve copied orientations at the
pristine calls and preload the fresh physical banks. A specified defect's
original branch acts on the same live state and has no fresh ideal tag.
The same original postprocessing acts in each retained branch. -/
theorem nativeSourceFixedTagHistory_copiedOrientations {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (bad : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (τ : Matrix (Qubits 9) (Qubits 9) ℂ) (hTrace : τ.trace = 1)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let A (j : ℕ) := Qubits (nativeSourceWidth n j)
    let Q (j : ℕ) := NativeSourceUnreadBank K j → Qubits 9
    let F := nativeSourceFixedHistoryOriginalStep J D I bad
    let input (s : Fin K → Bool) (i : Fin K) := if i ∈ D then τ else (J i).bank (s i)
    let sourceKraus := nativeSourceFixedTagHistoryKraus J D I bad
    dependentChronologicalApply (fun i => Matrix (A i) (A i) ℂ) ρ K F ⊗ₖ
      nativeSourceUnreadBankInput (fun _ : Fin K => τ) K =
      ∑ s : Fin K → Bool, nativeSourceFixedOrientationWeight D •
        dependentChronologicalApply (fun i => Matrix (A i × Q i) (A i × Q i) ℂ)
          (ρ ⊗ₖ nativeSourceUnreadBankInput (input s) 0) K
          (fun i => nativeSourceTagTapeStage (nativeSourceTagTapeSplit _ i) (sourceKraus s i)) := by
  intro A Q F input sourceKraus
  let W (i : Fin K) : ℝ := if i ∈ D then 1 / 2 else 1 / 512
  let localMap (i : Fin K) (b : Bool) :=
    fixedSourceBankLinear (sourceKraus (fun _ => b) i) (input (fun _ => b) i)
  have hStep (i : Fin K) : F i = ∑ b : Bool, W i • localMap i b := by
    by_cases hd : i ∈ D
    · simp only [F, nativeSourceFixedHistoryOriginalStep, W, sourceKraus, nativeSourceFixedTagHistoryKraus,
        input, localMap, hd, if_true, tagHistory_krausRight,
        tagHistory_defect (bad i) τ hTrace, Fintype.sum_bool, ← add_smul]
      norm_num
    · simpa only [F, nativeSourceFixedHistoryOriginalStep, W, sourceKraus, nativeSourceFixedTagHistoryKraus,
        input, localMap, hd, if_false, tagHistory_krausLeft] using
        nativeSourceFixedIdealCall_linear_orientation (J i)
  have hChron := dependentChronologicalApply_independentChoices
    (V := fun j => Matrix (A j) (A j) ℂ) K ρ (fun _ => Bool) (fun i _ => W i) localMap
  rw [funext hStep, hChron, rspTag_sum_kronecker]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.smul_kronecker]
  congr 1
  have hLast : nativeSourceUnreadBankInput (input s) K = nativeSourceUnreadBankInput (fun _ : Fin K => τ) K := by
    ext x y
    rw [nativeSourceUnreadBankInput_done, nativeSourceUnreadBankInput_done]
  rw [← hLast]
  exact (nativeSourceScheduledTagTape_chronological (A := A) K (fun i => Qubits 9 ⊕ (I i × Qubits 9))
    (input s) ρ (sourceKraus s) (fun i => localMap i (s i)) fun _ _ => rfl).symm

end QSampVerif.HNTest.NativeLabel
