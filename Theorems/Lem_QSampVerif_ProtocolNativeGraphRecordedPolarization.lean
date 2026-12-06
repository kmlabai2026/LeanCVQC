import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCipherGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedCipherSlice
import Theorems.Lem_QSampVerif_NativeQPIPTensorFusion
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCrossBound

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection MBQCPadWord
open scoped Matrix Classical Kronecker

noncomputable section

/-- Join one retained clear terminal word to the original public
ciphertext operator column after applying the selected binary pad. -/
def graphTerminalPadFusion {A O : Type*} (pad : Matrix A A ℂ) : Matrix O (A × (O × A)) ℂ :=
  Matrix.of fun o w => if w.2.1 = o then pad w.2.2 w.1 else 0

private theorem graphTerminalPadFusion_mulVec {A O : Type*} [Fintype A] [Fintype O]
    (pad : Matrix A A ℂ) (G : Matrix O A ℂ) (u : A → ℂ) :
    graphTerminalPadFusion pad *ᵥ (fun x => u x.1 * ciphertextCoefficients G x.2) = G *ᵥ (pad *ᵥ u) := by
  ext o
  simp only [graphTerminalPadFusion,Matrix.mulVec,Matrix.of_apply,dotProduct,ciphertextCoefficients,Fintype.sum_prod_type]
  have hRow (a : A) :
      (∑ o' : O, ∑ c : A, (if o' = o then pad c a else 0) * (u a * G o' c)) =
        ∑ c : A, G o c * (pad c a * u a) := by
    rw [Finset.sum_eq_single o]
    · simp only [if_true]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro o' _ ho'
      simp only [if_neg ho',zero_mul,Finset.sum_const_zero]
    · simp
  simp only [hRow,Finset.mul_sum]
  exact Finset.sum_comm

/-- The original retained pad and ciphertext reproduce the selected
branch dyad with the exact complex phase on both independent arms. -/
theorem graphTerminalPadFusion_cross {A O : Type*} [Fintype A] [Fintype O]
    (pad : Matrix A A ℂ) (G H : Matrix O A ℂ) (u v : A → ℂ) :
    nativeTensorDensity (graphTerminalPadFusion pad) (Matrix.vecMulVec u (star v))
      (Matrix.vecMulVec (ciphertextCoefficients G) (star (ciphertextCoefficients H))) =
      Matrix.vecMulVec (G *ᵥ (pad *ᵥ u)) (star (H *ᵥ (pad *ᵥ v))) := by
  have hProd : (Matrix.vecMulVec u (star v) ⊗ₖ
      Matrix.vecMulVec (ciphertextCoefficients G) (star (ciphertextCoefficients H))) =
        Matrix.vecMulVec (fun x => u x.1 * ciphertextCoefficients G x.2)
          (star (fun x => v x.1 * ciphertextCoefficients H x.2)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.kronecker_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_mul]
    ring
  rw [nativeTensorDensity,hProd,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
    graphTerminalPadFusion_mulVec,graphTerminalPadFusion_mulVec]

private def restrictDensity {A B : Type*} (i : B → A) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun X := X.submatrix i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictDensity_dyad {A B : Type*} (i : B → A) (u v : A → ℂ) :
    restrictDensity i (Matrix.vecMulVec u (star v)) = Matrix.vecMulVec (u ∘ i) (star (v ∘ i)) := rfl

private theorem copywiseOuterProduct_dyad {I : Type*} [Fintype I] {R : I → Type*} [∀ i, Fintype (R i)]
    (u v : ∀ i, EuclideanSpace ℂ (R i)) : copywiseOuterProduct u v =
      Matrix.vecMulVec (fun x => ∏ i, (u i).ofLp (x i)) (star (fun x => ∏ i, (v i).ofLp (x i))) := by
  ext a b
  simp only [copywiseOuterProduct,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_prod,Finset.prod_mul_distrib]

/-- One actual retained leaf readout is bilinear in the co-recorded
clear product and the vectorized rectangular ciphertext density. The
supplied charts keep the same private decoded and discarded labels. -/
def graphRecordedBranchBilinear {K A Q O Z : Type*} [Fintype A] [Fintype O]
    (clear : A → K) (cipher : A → Q) (pad : Matrix A A ℂ) (read : Matrix O O ℂ →ₗ[ℂ] (Z → ℂ)) :
    Matrix K K ℂ →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ)) where
  toFun X := read.comp (((nativeTensorDensityBilinear (graphTerminalPadFusion pad)) (restrictDensity clear X)).comp
    (restrictDensity (fun x : O × A => (x.1,cipher x.2))))
  map_add' X Y := by
    ext Z o
    simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply,Pi.add_apply]
  map_smul' c X := by
    ext Z o
    simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,Pi.smul_apply,RingHom.id_apply]

/-- The selected branch bilinear map recovers its original dyad on
canonical factor vectors and explicit physical ciphertext arms. -/
theorem graphRecordedBranchBilinear_cross {I A Q O Z : Type*} [Fintype I] {R : I → Type*}
    [∀ i, Fintype (R i)] [Fintype A] [Fintype O]
    (clear : A → ∀ i, R i) (cipher : A → Q) (pad : Matrix A A ℂ)
    (read : Matrix O O ℂ →ₗ[ℂ] (Z → ℂ)) (a b : ∀ i, EuclideanSpace ℂ (R i)) (G H : Matrix O Q ℂ) :
    graphRecordedBranchBilinear clear cipher pad read (copywiseOuterProduct a b)
      (Matrix.vecMulVec (ciphertextCoefficients G) (star (ciphertextCoefficients H))) =
    read (Matrix.vecMulVec ((G.submatrix id cipher) *ᵥ (pad *ᵥ fun x => ∏ i, (a i).ofLp (clear x i)))
      (star ((H.submatrix id cipher) *ᵥ (pad *ᵥ fun x => ∏ i, (b i).ofLp (clear x i))))) := by
  change read (nativeTensorDensityBilinear (graphTerminalPadFusion pad)
    (restrictDensity clear (copywiseOuterProduct a b))
    (restrictDensity (fun x : O × A => (x.1,cipher x.2))
      (Matrix.vecMulVec (ciphertextCoefficients G) (star (ciphertextCoefficients H))))) = _
  rw [copywiseOuterProduct_dyad,restrictDensity_dyad,restrictDensity_dyad,nativeTensorDensityBilinear_apply]
  exact congrArg read (graphTerminalPadFusion_cross pad (G.submatrix id cipher) (H.submatrix id cipher) _ _)

private theorem terminalRowTensor_geometry {I J A B : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (u : I → Matrix B A ℂ) :
    rowTensor u = (rowTensor (u ∘ e.symm)).submatrix
      (Equiv.arrowCongr e (Equiv.refl B)) (Equiv.arrowCongr e (Equiv.refl A)) := by
  ext a b
  let C := Equiv.arrowCongr e (Equiv.refl B)
  let D := Equiv.arrowCongr e (Equiv.refl A)
  let term (j : J) := u (e.symm j) (C a j) (D b j)
  have ht (i : I) : term (e i) = u i (a i) (b i) := by
    simp only [term,C,D,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply,Equiv.symm_apply_apply]
  change (∏ i, u i (a i) (b i)) = ∏ j, term j
  exact (Finset.prod_congr rfl fun i _ => (ht i).symm).trans (e.prod_comp term)

/-- The phase and terminal bank gauge are on the same common row
coordinates as the original ciphertext, even when the private ranked
roster selects a different subset of the terminal rows. -/
theorem graphTerminalChargedMatrix_geometry {I J S O : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype S] [DecidableEq S]
    (e : I ≃ J) (τ : I → ZMod 4) (f : I → MBQCOriginalKeyCharacter)
    (H : Matrix O ((J → Bool) × S) ℂ) :
    let E := (Equiv.arrowCongr e (Equiv.refl Bool)).prodCongr (Equiv.refl S)
    graphTerminalChargedMatrix τ (H.submatrix id E) f =
      (graphTerminalChargedMatrix (τ ∘ e.symm) H (f ∘ e.symm)).submatrix id E := by
  intro E
  have hPhase : (∏ i, equatorCharacter (f i).1 (-(τ i).val)) =
      ∏ j, equatorCharacter ((f ∘ e.symm) j).1 (-((τ ∘ e.symm) j).val) := by
    let phase (j : J) := equatorCharacter (f (e.symm j)).1 (-(τ (e.symm j)).val)
    have hp (i : I) : phase (e i) = equatorCharacter (f i).1 (-(τ i).val) := by
      simp only [phase,Equiv.symm_apply_apply]
    exact (Finset.prod_congr rfl fun i _ => (hp i).symm).trans (e.prod_comp phase)
  have hGauge : mbqcOriginalTerminalCharacterGauge (S := S) f =
      (mbqcOriginalTerminalCharacterGauge (S := S) (f ∘ e.symm)).submatrix E E := by
    unfold mbqcOriginalTerminalCharacterGauge
    ext ⟨x,s⟩ ⟨y,t⟩
    simp only [E,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Equiv.prodCongr_apply]
    apply congrArg (fun c : ℂ => c * (1 : Matrix S S ℂ) s t)
    exact congrFun (congrFun (terminalRowTensor_geometry e _) x) y
  let c : ℂ := ∏ j, equatorCharacter ((f ∘ e.symm) j).1 (-((τ ∘ e.symm) j).val)
  let Q : Matrix ((J → Bool) × S) ((J → Bool) × S) ℂ := mbqcOriginalTerminalCharacterGauge (f ∘ e.symm)
  have hMul : H.submatrix id E * Q.submatrix E E = (H * Q).submatrix id E :=
    Matrix.submatrix_mul_equiv H Q id E E
  unfold graphTerminalChargedMatrix
  dsimp only
  rw [hPhase,hGauge]
  exact congrArg (fun M : Matrix O ((I → Bool) × S) ℂ => c • M) hMul


private theorem padProduct_mulVec {A S : Type*} [Fintype A] [Fintype S]
    (pad : Matrix A A ℂ) (aux : Matrix S S ℂ) (u : A → ℂ) (η : S → ℂ) :
    (pad ⊗ₖ aux) *ᵥ (fun x : A × S => u x.1 * η x.2) =
      (fun x : A × S => (pad *ᵥ u) x.1 * (aux *ᵥ η) x.2) := by
  ext ⟨a,s⟩
  change (∑ x : A × S, (pad ⊗ₖ aux) (a,s) x * (u x.1 * η x.2)) =
    (∑ x : A, pad a x * u x) * (∑ y : S, aux s y * η y)
  rw [Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.kronecker_apply]
  ring

private theorem auxAttach_mulVec {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S]
    (η : S → ℂ) (u : A → ℂ) :
    ciphertextAuxAttach A η *ᵥ u = fun x => u x.1 * η x.2 := by
  ext ⟨a,s⟩
  simp only [ciphertextAuxAttach,Matrix.mulVec,Matrix.of_apply,dotProduct,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact mul_comm _ _

private theorem discardedResourceResidual_submatrix {D A O : Type*}
    [Fintype D] [Fintype A] [DecidableEq D] [DecidableEq A]
    (G : Matrix O (D × A) ℂ) (z : D) :
    discardedResourceResidual G z = ((Real.sqrt (Fintype.card D) : ℂ)⁻¹) • G.submatrix id (fun x => (z,x)) := by
  ext o a
  unfold discardedResourceResidual
  simp only [Matrix.smul_apply,Matrix.submatrix_apply,id_eq,discardedBasisInclusion,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.of_apply,mul_ite,mul_one,mul_zero]
  congr 1
  rw [Finset.sum_eq_single z]
  · simp only [true_and,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · intro x _ hx
    simp only [hx,false_and,if_false,Finset.sum_const_zero]
  · simp

private theorem auxAttach_submatrix {A B S O : Type*} [Fintype A] [Fintype B] [Fintype S] [DecidableEq A] [DecidableEq B]
    (G : Matrix O (B × S) ℂ) (η : S → ℂ) (E : A → B) :
    ((G.submatrix id (fun x : A × S => (E x.1,x.2))) * ciphertextAuxAttach A η) =
      (G * ciphertextAuxAttach B η).submatrix id E := by
  ext o a
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.submatrix_apply,id_eq,ciphertextAuxAttach,
    Matrix.of_apply,mul_ite,mul_zero]
  rw [Finset.sum_eq_single a,Finset.sum_eq_single (E a)]
  · simp only [if_true]
  · intro b _ hb
    simp only [if_neg hb,Finset.sum_const_zero]
  · simp
  · intro b _ hb
    simp only [if_neg hb,Finset.sum_const_zero]
  · simp

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- Attach the original fixed spectator once and retain every public
ciphertext output row. Its normalized Hilbert weight is the source's
actual mixed reference. -/
def graphTerminalEffectiveCipher {I S O : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (τ : I → ZMod 4) (G : Matrix O ((I → Bool) × S) ℂ) (f : I → MBQCOriginalKeyCharacter) (η : S → ℂ) :
    Matrix O (I → Bool) ℂ :=
  graphTerminalChargedMatrix τ G f * ciphertextAuxAttach (I → Bool) η

/-- The charged terminal and its fixed spectator leave precisely the
original reference mass on all physical ciphertext rows. -/
theorem graphTerminalEffectiveCipher_mass {I S O : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O]
    (τ : I → ZMod 4) (G : Matrix O ((I → Bool) × S) ℂ) (f : I → MBQCOriginalKeyCharacter) (η : S → ℂ) :
    graphEffectiveCipherMass (graphTerminalEffectiveCipher τ G f η) =
      refMass (liveReference (I → Bool) (Matrix.vecMulVec η (star η))) G := by
  unfold graphTerminalEffectiveCipher
  rw [graphEffectiveCipherMass_attach]
  exact mbqcOriginalTerminalCharacterGauge_refMass f τ G (Matrix.vecMulVec η (star η))

/-- The common rectangular ciphertext columns remain the same
after attaching the original fixed spectator. -/
theorem graphTerminalEffectiveCipher_geometry {I J S O : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype S] [DecidableEq S]
    (e : I ≃ J) (τ : I → ZMod 4) (f : I → MBQCOriginalKeyCharacter)
    (H : Matrix O ((J → Bool) × S) ℂ) (η : S → ℂ) :
    let E := Equiv.arrowCongr e (Equiv.refl Bool)
    graphTerminalEffectiveCipher τ (H.submatrix id (E.prodCongr (Equiv.refl S))) f η =
      (graphTerminalEffectiveCipher (τ ∘ e.symm) H (f ∘ e.symm) η).submatrix id E := by
  intro E
  unfold graphTerminalEffectiveCipher
  rw [graphTerminalChargedMatrix_geometry]
  exact auxAttach_submatrix (graphTerminalChargedMatrix (τ ∘ e.symm) H (f ∘ e.symm)) η E

/-- Each original discarded ciphertext coordinate is a literal column
slice of the same effective rectangular ciphertext. The only scalar
is the exact uniform discarded-pad refinement. -/
theorem graphTerminalSelectedOperator_effective {I A S O : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (G : Matrix O ((I → Bool) × S) ℂ) (f : I → MBQCOriginalKeyCharacter)
    (z : Drop e → Bool) (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ) (η : S → ℂ) (u : (A → Bool) → ℂ) :
    let _ : Fintype (Drop e) := Fintype.ofFinite _
    let _ : DecidableEq (Drop e) := Classical.decEq _
    let P : Matrix (A → Bool) (A → Bool) ℂ := rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val)
    let embed (x : A → Bool) := ((mbqcOriginalTerminalSelectionBasis e Unit).symm (z,x,())).1
    let K := graphTerminalEffectiveCipher τ G f (aux *ᵥ η)
    mbqcOriginalTerminalSelectedOperator e τ G f z *ᵥ
      (mbqcOriginalTerminalBankPauli p aux *ᵥ fun x : (A → Bool) × S => u x.1 * η x.2) =
      ((Real.sqrt (Fintype.card (Drop e → Bool)) : ℂ)⁻¹) • ((K.submatrix id embed) *ᵥ (P *ᵥ u)) := by
  intro _ _ P embed K
  let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
  let _ : DecidableEq ((A → Bool) × S) := Classical.decEq _
  let E := mbqcOriginalTerminalSelectionBasis e S
  let H := graphTerminalChargedMatrix τ G f
  have hSelected : mbqcOriginalTerminalSelectedOperator e τ G f z =
      discardedResourceResidual (H.submatrix id E.symm) z :=
    mbqcOriginalTerminalSelectedOperator_slice e τ G f z
  rw [hSelected,discardedResourceResidual_submatrix,Matrix.smul_mulVec]
  have hPad := padProduct_mulVec P aux u η
  change (P ⊗ₖ aux) *ᵥ _ = _ at hPad
  change _ • (((H.submatrix id E.symm).submatrix id (fun x => (z,x))) *ᵥ ((P ⊗ₖ aux) *ᵥ _)) = _
  rw [hPad,← auxAttach_mulVec,Matrix.mulVec_mulVec]
  have hEmb : (H.submatrix id E.symm).submatrix id (fun x => (z,x)) =
      H.submatrix id (fun x : (A → Bool) × S => (embed x.1,x.2)) := rfl
  rw [hEmb,auxAttach_submatrix]
  rfl


/-- Extend a selected terminal word by its original discarded
terminal coordinates. -/
def mbqcOriginalTerminalMergedWord {A I : Type*} (e : A ↪ I) (a : Drop e → Bool) (x : A → Bool) : I → Bool :=
  ((mbqcOriginalTerminalSelectionBasis e Unit).symm (a,x,())).1

/-- The complete selected-pad observer on one original graph record,
including the shared private decoded record and both discarded words. -/
def graphRecordedGaugedBilinear {D K A I O Z Q : Type*} [Fintype D] [Fintype A] [Fintype I]
    [Fintype O] [DecidableEq I] (selected : A ↪ I) (clear : D → (I → Bool) → K) (cipher : (I → Bool) → Q)
    (observe : (A → ZMod 2 × ZMod 2) → Matrix O O ℂ →ₗ[ℂ] (Z → ℂ)) :
    Matrix K K ℂ →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ)) :=
  let _ : Fintype (Drop selected) := Fintype.ofFinite _
  let _ : DecidableEq (Drop selected) := Classical.decEq _
  let Pad := A → ZMod 2 × ZMod 2
  let Discard := Drop selected → Bool
  ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) • ∑ p : Pad, ∑ d : D, ∑ z : Discard, ∑ a : Discard,
    graphRecordedBranchBilinear (clear d ∘ mbqcOriginalTerminalMergedWord selected a) (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
      (rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val)) (observe p)

private theorem terminalDyad_scaled {O : Type*} (c : ℝ) (u v : O → ℂ) :
    Matrix.vecMulVec ((c : ℂ) • u) (star ((c : ℂ) • v)) =
      ((c^2 : ℝ) : ℂ) • Matrix.vecMulVec u (star v) := by
  ext a b
  simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul,Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_apply,Complex.ofReal_pow]
  ring

/-- The new bilinear readout is exactly the original selected graph
mean. The rectangular ciphertext can be expressed in a common raw
chart as the rank and its private selection vary. -/
theorem graphRecordedGaugedBilinear_cross {J D A I O Z Q S : Type*} [Fintype J] [Fintype D] [Fintype A]
    [Fintype I] [DecidableEq I] [Fintype O] [Fintype S] [DecidableEq S] {R : J → Type*} [∀ j, Fintype (R j)]
    (selected : A ↪ I) (clear : D → (I → Bool) → ∀ j, R j) (cipher : (I → Bool) → Q)
    (τ : I → ZMod 4) (G H : Matrix O ((I → Bool) × S) ℂ) (f g : I → MBQCOriginalKeyCharacter)
    (U V : Matrix O Q ℂ) (aux : Matrix S S ℂ) (η : S → ℂ)
    (hU : graphTerminalEffectiveCipher τ G f (aux *ᵥ η) = U.submatrix id cipher)
    (hV : graphTerminalEffectiveCipher τ H g (aux *ᵥ η) = V.submatrix id cipher)
    (a b : ∀ j, EuclideanSpace ℂ (R j))
    (observe : (A → ZMod 2 × ZMod 2) → Matrix O O ℂ →ₗ[ℂ] (Z → ℂ)) :
    let left (d : D) (x : (I → Bool) × S) := (∏ j, (a j).ofLp (clear d x.1 j)) * η x.2
    let right (d : D) (x : (I → Bool) × S) := (∏ j, (b j).ofLp (clear d x.1 j)) * η x.2
    graphRecordedGaugedBilinear selected clear cipher observe (copywiseOuterProduct a b)
      (Matrix.vecMulVec (ciphertextCoefficients U) (star (ciphertextCoefficients V))) =
    (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2, ∑ d : D,
      observe p (mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli p aux)
        (mbqcOriginalTerminalSelectedOperator selected τ G f) (mbqcOriginalTerminalSelectedOperator selected τ H g)
        (left d) (right d)) := by
  intro left right
  let _ : Fintype (Drop selected) := Fintype.ofFinite _
  let _ : DecidableEq (Drop selected) := Classical.decEq _
  let Discard := Drop selected → Bool
  let Pad := A → ZMod 2 × ZMod 2
  let w : ℝ := (Real.sqrt (Fintype.card Discard))⁻¹
  have hScale : ((w^2 : ℝ) : ℂ) = (Fintype.card Discard : ℂ)⁻¹ := by
    have hw : w^2 = (Fintype.card Discard : ℝ)⁻¹ := by
      simp only [w,inv_pow,Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card Discard)]
    rw [hw,Complex.ofReal_inv,Complex.ofReal_natCast]
  unfold graphRecordedGaugedBilinear mbqcOriginalTerminalSelectedGauged
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr (s₁ := (Finset.univ : Finset Pad)) rfl fun p _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset D)) rfl fun d _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset Discard)) rfl fun z _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset Discard)) rfl fun c _ => ?_
  let P := rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val)
  let s := fun x : A → Bool => ∏ j, (a j).ofLp (clear d (mbqcOriginalTerminalMergedWord selected c x) j)
  let t := fun x : A → Bool => ∏ j, (b j).ofLp (clear d (mbqcOriginalTerminalMergedWord selected c x) j)
  have hL := graphTerminalSelectedOperator_effective selected τ G f z p aux η s
  have hR := graphTerminalSelectedOperator_effective selected τ H g z p aux η t
  dsimp only at hL hR
  rw [hU] at hL
  rw [hV] at hR
  change _ = _ • observe p (Matrix.vecMulVec
    (mbqcOriginalTerminalSelectedOperator selected τ G f z *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ fun x => s x.1 * η x.2))
    (star (mbqcOriginalTerminalSelectedOperator selected τ H g z *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ fun x => t x.1 * η x.2))))
  rw [hL,hR]
  have hNorm : ((Real.sqrt (Fintype.card Discard) : ℂ)⁻¹) = ((w : ℝ) : ℂ) := by simp only [w,Complex.ofReal_inv]
  rw [hNorm,terminalDyad_scaled,map_smul]
  rw [graphRecordedBranchBilinear_cross]
  change _ = _ • (((w^2 : ℝ) : ℂ) • _)
  rw [smul_smul,hScale]
  rfl


end

end QSampVerif
