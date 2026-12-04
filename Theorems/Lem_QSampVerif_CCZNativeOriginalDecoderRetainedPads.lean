import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderKeyTape
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedChart
import Theorems.Lem_QSampVerif_TriorthogonalSyndromePacketPads
import Theorems.Lem_QSampVerif_TriorthogonalDecoderIncomingPauli

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Data (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Fresh (v : ℕ) := Fin 11 → Report v

abbrev OriginalDecoderPadReference (v : ℕ) (Ref : Type*) := Data v × (Fresh v × Ref)

private noncomputable def registerPadPhase {ι : Type*} [Fintype ι] {v : ℕ}
    (p : ι → Pad (Positions v)) (a : ι → Report v) : ℂ :=
  ∏ i, sign ((p i).z ⬝ᵥ (a i + (p i).x))

private def registerPadPull {ι : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : ι → Pad (Positions v)) (a : ι → Report v) : ι → Report v :=
  fun i => rawZIndex π (p i) (a i)

/-- The original pads on every unmeasured data packet and every
unmeasured Hadamard recipient at the end of the decoder. The same
arbitrary external operator is carried through the complete read. -/
noncomputable def originalDecoderRetainedPad {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ) :
    Matrix (OriginalDecoderPadReference v Ref) (OriginalDecoderPadReference v Ref) ℂ :=
  Matrix.of fun a b =>
    if b.1 = registerPadPull π o.1 a.1 ∧ b.2.1 = registerPadPull π o.2 a.2.1 then
      (registerPadPhase o.1 a.1 * registerPadPhase o.2 a.2.1) * T a.2.2 b.2.2 else 0

theorem originalDecoderRetainedPad_apply {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ)
    (ξ : OriginalDecoderPadReference v Ref → ℂ) (a : OriginalDecoderPadReference v Ref) :
    (originalDecoderRetainedPad π o T *ᵥ ξ) a =
      (registerPadPhase o.1 a.1 * registerPadPhase o.2 a.2.1) *
        (T *ᵥ fun r => ξ (registerPadPull π o.1 a.1,registerPadPull π o.2 a.2.1,r)) a.2.2 := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [originalDecoderRetainedPad,Matrix.of_apply]
  rw [Finset.sum_eq_single (registerPadPull π o.1 a.1)]
  · simp only [true_and]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (registerPadPull π o.2 a.2.1)]
    · simp only [if_true,mul_assoc,← Finset.mul_sum]
    · intro j _ h
      simp only [h,if_false,zero_mul,Finset.sum_const_zero]
    · simp
  · intro i _ h
    simp only [h,false_and,if_false,zero_mul,Finset.sum_const_zero]
  · simp

private noncomputable def decoderDataJoin {v : ℕ} (a : Fin 11 → Report v) (r : Data v) : RegisterBasis v 42 :=
  (selectedRegister originalDecoderDataSlots (Report v)).symm (a,r)

/-- At the original decoder boundary, regroup the data and the
original fresh Bell pairs into measured input pairs and retained data. -/
noncomputable def originalDecoderPackedInput {v : ℕ} {Ref : Type*}
    (φ : RegisterBasis v 42 → (Fin 11 → BellRecord v) → Ref → ℂ)
    (x : OriginalDecoderBasis v (OriginalDecoderPadReference v Ref) 0) : ℂ :=
  let a := fun i : Fin 11 => x.1 ⟨i,Nat.zero_le _⟩
  φ (decoderDataJoin (fun j => (a j).1) x.2.1) (fun j => ((a j).2,x.2.2.1 j)) x.2.2.2

private theorem decoderDataJoin_padPull {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (a : Fin 11 → Report v) (r : Data v) :
    registerPadPull π k (decoderDataJoin a r) =
      decoderDataJoin (registerPadPull π (k ∘ originalDecoderDataSlots) a)
        (registerPadPull π (k ∘ Subtype.val) r) := by
  apply (selectedRegister originalDecoderDataSlots (Report v)).injective
  unfold decoderDataJoin
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    rw [selectedRegister_apply_used]
    change rawZIndex π (k (originalDecoderDataSlots j))
      ((selectedRegister originalDecoderDataSlots (Report v)).symm (a,r) (originalDecoderDataSlots j)) = _
    rw [selectedRegister_symm_used]
    rfl
  · funext i
    rw [selectedRegister_apply_unused]
    change rawZIndex π (k i.val) ((selectedRegister originalDecoderDataSlots (Report v)).symm (a,r) i.val) = _
    rw [selectedRegister_symm_unused]
    rfl

private theorem decoderDataJoin_padPhase {v : ℕ} (k : RegisterKeys v 42)
    (a : Fin 11 → Report v) (r : Data v) :
    registerPadPhase k (decoderDataJoin a r) =
      registerPadPhase (k ∘ originalDecoderDataSlots) a * registerPadPhase (k ∘ Subtype.val) r := by
  let E : Fin 11 ⊕ OriginalDecoderOutsideData ≃ Fin 42 :=
    ((Equiv.ofInjective originalDecoderDataSlots originalDecoderDataSlots.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  let f (i : Fin 42) := sign ((k i).z ⬝ᵥ (decoderDataJoin a r i+(k i).x))
  change (∏ i, f i) = _
  rw [← E.prod_comp f,Fintype.prod_sum_type]
  have hLeft (j : Fin 11) : f (E (.inl j)) = sign ((k (originalDecoderDataSlots j)).z ⬝ᵥ (a j+(k (originalDecoderDataSlots j)).x)) := by
    change sign ((k (originalDecoderDataSlots j)).z ⬝ᵥ (decoderDataJoin a r (originalDecoderDataSlots j)+(k (originalDecoderDataSlots j)).x)) = _
    rw [decoderDataJoin,selectedRegister_symm_used]
  have hRight (j : OriginalDecoderOutsideData) : f (E (.inr j)) = sign ((k j.val).z ⬝ᵥ (r j+(k j.val).x)) := by
    change sign ((k j.val).z ⬝ᵥ (decoderDataJoin a r j.val+(k j.val).x)) = _
    rw [decoderDataJoin,selectedRegister_symm_unused]
  simp only [hLeft,hRight,registerPadPhase,Function.comp_apply]

/-- Factoring the already propagated original key book on the packed
decoder input yields exactly its measured Bell pads and the separate
unmeasured data/recipient pad. Arbitrary joint amplitudes are retained. -/
theorem originalDecoderPackedInput_applyPads {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (p : DecoderPairKeys v)
    (T : Matrix Ref Ref ℂ) (φ : RegisterBasis v 42 → (Fin 11 → BellRecord v) → Ref → ℂ) :
    let measured j := (k (decoderHData j),(p j).1)
    let retained : OriginalDecoderOutsidePads v := (fun i => k i.val,fun j => (p j).2)
    let actual (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : Ref) :=
      applyRegisterPads π k (fun d => encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2)
        (fun l => T *ᵥ φ d l) b) a r
    originalDecoderPackedInput actual =
      originalDecoderPadMatrix π measured (originalDecoderRetainedPad π retained T) 0 *ᵥ originalDecoderPackedInput φ := by
  intro measured retained actual
  funext x
  rw [originalDecoderPadMatrix_apply]
  let a (j : Fin 11) := x.1 ⟨j,Nat.zero_le _⟩
  let b (j : Fin 11) := ((a j).2,x.2.2.1 j)
  let d := decoderDataJoin (fun j => (a j).1) x.2.1
  let c : OriginalDecoderRemaining 0 ≃ Fin 11 :=
    ⟨Subtype.val,fun j => ⟨j,Nat.zero_le _⟩,fun _ => rfl,fun _ => rfl⟩
  rw [originalDecoderRetainedPad_apply]
  have hPhase :
      (∏ g : OriginalDecoderRemaining 0, pairPhase (measured g.1) (x.1 g)) =
      registerPadPhase (k ∘ originalDecoderDataSlots) (fun j => (a j).1) *
      registerPadPhase (fun j => (p j).1) (fun j => (a j).2) := by
    rw [← c.symm.prod_comp (fun g => pairPhase (measured g.1) (x.1 g))]
    simp only [pairPhase,sign_add,Finset.prod_mul_distrib,registerPadPhase]
    rfl
  have hFresh :
      (∏ j : Fin 11, sign ((p j).1.z ⬝ᵥ ((b j).1+(p j).1.x) +(p j).2.z ⬝ᵥ ((b j).2+(p j).2.x))) =
      registerPadPhase (fun j => (p j).1) (fun j => (a j).2) *
      registerPadPhase (fun j => (p j).2) x.2.2.1 := by
    simp only [sign_add,Finset.prod_mul_distrib,registerPadPhase,b]
  change actual d b x.2.2.2 = _
  unfold actual
  rw [registerPads_explicit,encryptBellPackets,hPhase,hFresh]
  have hData := decoderDataJoin_padPull π k (fun j => (a j).1) x.2.1
  have hdPhase := decoderDataJoin_padPhase k (fun j => (a j).1) x.2.1
  change registerPadPhase k d * _ = _
  rw [show registerPadPhase k d = _ from hdPhase]
  change _ * (_ * (T *ᵥ φ (registerPadPull π k d) _) x.2.2.2) = _
  rw [hData]
  unfold originalDecoderPackedInput
  let A := registerPadPhase (k ∘ originalDecoderDataSlots) (fun j => (a j).1)
  let D := registerPadPhase (k ∘ Subtype.val) x.2.1
  let B := registerPadPhase (fun j => (p j).1) (fun j => (a j).2)
  let E := registerPadPhase (fun j => (p j).2) x.2.2.1
  let input := decoderDataJoin (registerPadPull π (k ∘ originalDecoderDataSlots) (fun j => (a j).1))
    (registerPadPull π (k ∘ Subtype.val) x.2.1)
  let z := (T *ᵥ φ input (fun j => (rawZIndex π (p j).1 (b j).1,rawZIndex π (p j).2 (b j).2))) x.2.2.2
  change (A*D)*(B*E*z) = (A*B)*(D*E*z)
  ring

/-- A physical Pauli on only the old data packets still present
after the original decoder. Fresh receivers and the outside reference
are fixed, including their entanglement with the old data. -/
noncomputable def originalDecoderRetainedPauli {v : ℕ} {Ref : Type*} [DecidableEq Ref]
    (d : OriginalDecoderOutsideData → Pad (Positions v)) :
    Matrix (OriginalDecoderPadReference v Ref) (OriginalDecoderPadReference v Ref) ℂ :=
  originalDecoderRetainedPad (Equiv.refl _) (d,fun _ => ⟨0,0⟩) (1 : Matrix Ref Ref ℂ)

theorem originalDecoderRetainedPauli_apply {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (d : OriginalDecoderOutsideData → Pad (Positions v)) (ξ : OriginalDecoderPadReference v Ref → ℂ)
    (x : OriginalDecoderPadReference v Ref) :
    (originalDecoderRetainedPauli d *ᵥ ξ) x =
      registerPadPhase d x.1 * ξ (registerPadPull (Equiv.refl _) d x.1,x.2) := by
  unfold originalDecoderRetainedPauli
  rw [originalDecoderRetainedPad_apply,Matrix.one_mulVec]
  have h : registerPadPull (Equiv.refl _) (fun _ : Fin 11 => ⟨0,0⟩) x.2.1 = x.2.1 := by
    funext i
    simp only [registerPadPull,rawZIndex,add_zero,Equiv.coe_refl,Function.comp_id]
  rw [h]
  simp only [registerPadPhase,zero_dotProduct,sign_zero,Finset.prod_const_one,mul_one,add_zero]

/-- Move the retained clear fault across the original retained pad.
The output fault depends on the original physical Pauli table alone.
The only key dependence is a scalar phase that cancels in the density. -/
theorem originalDecoderRetainedPad_commutePauli {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ)
    (d : OriginalDecoderOutsideData → Pad (Positions v)) :
    let clear i : Pad (Positions v) := ⟨(d i).x ∘ π,(d i).z ∘ π⟩
    let Q := originalDecoderRetainedPad π o T
    let s := ∏ i, sign ((d i).z ⬝ᵥ (o.1 i).x+(o.1 i).z ⬝ᵥ (d i).x)
    Q * originalDecoderRetainedPauli clear = s • (originalDecoderRetainedPauli d * Q) := by
  intro clear Q s
  apply Matrix.mulVec_injective
  funext ξ x
  rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  unfold Q
  rw [originalDecoderRetainedPad_apply,originalDecoderRetainedPauli_apply,originalDecoderRetainedPad_apply]
  let A := registerPadPull π o.1 x.1
  let B := registerPadPull π o.2 x.2.1
  let D := registerPadPull (Equiv.refl _) d x.1
  have hIndex : registerPadPull (Equiv.refl _) clear A = registerPadPull π o.1 D := by
    funext i j
    simp only [registerPadPull,A,D,rawZIndex,Equiv.coe_refl,Function.comp_id,Function.comp_apply,Pi.add_apply,clear,id_eq]
    abel
  have hC (i : OriginalDecoderOutsideData) : unpermutePhysicalPad π (clear i) = d i := by
    unfold unpermutePhysicalPad clear
    simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  have hPhase : registerPadPhase o.1 x.1 * registerPadPhase clear A =
      s * (registerPadPhase d x.1 * registerPadPhase o.1 D) := by
    unfold registerPadPhase s
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h := each_pad_commute π (o.1 i) (clear i) (x.1 i)
    dsimp only at h
    rw [hC i] at h
    exact h
  have hOuter : (fun z => (originalDecoderRetainedPauli clear *ᵥ ξ) (A,B,z)) =
      registerPadPhase clear A • (fun z => ξ (registerPadPull π o.1 D,B,z)) := by
    funext z
    rw [originalDecoderRetainedPauli_apply]
    change registerPadPhase clear A * ξ (registerPadPull (Equiv.refl _) clear A,B,z) = _
    rw [hIndex]
    rfl
  change (registerPadPhase o.1 x.1*registerPadPhase o.2 x.2.1)*
      (T *ᵥ (fun z => (originalDecoderRetainedPauli clear *ᵥ ξ) (A,B,z))) x.2.2 =
    s * (registerPadPhase d x.1 * ((registerPadPhase o.1 D*registerPadPhase o.2 x.2.1)*
      (T *ᵥ fun z => ξ (registerPadPull π o.1 D,B,z)) x.2.2))
  rw [hOuter,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  let Y := (T *ᵥ fun z => ξ (registerPadPull π o.1 D,B,z)) x.2.2
  calc
    _ = (registerPadPhase o.1 x.1 * registerPadPhase clear A) * (registerPadPhase o.2 x.2.1 * Y) := by ring
    _ = _ := by rw [hPhase]; ring

end QSampVerif.TriorthogonalCCZ
