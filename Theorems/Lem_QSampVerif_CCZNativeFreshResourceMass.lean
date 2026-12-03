import Theorems.Lem_QSampVerif_CCZNativeLoadedTrapRejection
import Theorems.Lem_QSampVerif_CCZNativeUseIsometry
import Theorems.Lem_QSampVerif_CCZNativeHadamardResourceNorm
import Theorems.Lem_QSampVerif_GadgetResourceAssembly
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation PauliBinary
open scoped Matrix Classical

private abbrev Sites (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) := BellResourceSite (controlledInputSites s t)
private abbrev W (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private theorem clearHadamardResource_weight (v : ℕ) :
    (∑ a : BellRecord v, ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2‖ ^ 2) = 1 := by
  have h (a : BellRecord v) : encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2 =
      hadamardOutputResource v (Equiv.refl _) ⟨0,0⟩ a.1 a.2 := by
    rw [encryptedHadamardResource_outputOnly]
    simp [rawZIndex]
  simp only [h]
  exact hadamardOutputResource_weight v (Equiv.refl _) ⟨0,0⟩

private def programMemberEquiv (v : ℕ) (π : Equiv.Perm (Positions v)) :
    (GadgetMemberEndpoint 2 → Report v) ≃ GadgetMemberBasis v 2 :=
  (Equiv.piCongrRight fun _ : GadgetMemberEndpoint 2 =>
    Equiv.arrowCongr (π.symm.trans (finProdFinEquiv : Positions v ≃ Fin (3*7^v))) (Equiv.refl (ZMod 2))).trans
    (Equiv.curry (GadgetMemberEndpoint 2) (Fin (3*7^v)) (ZMod 2)).symm

private theorem lowerColumn_weight (v : ℕ) (π : Equiv.Perm (Positions v)) (key : Fin 2 → Pad (Positions v)) :
    (∑ x : Fin 2 → Report v, ‖indexedCipherColumn π key (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)) x‖ ^ 2) = 1 := by
  let φ (b : Qubits 2) (_ : Unit) := cnotLowerTrack ((bitsEquiv 2).symm b)
  change (∑ x, ‖encodeRegister v 2 π key φ x ()‖ ^ 2) = _
  rw [encodeRegister_total_weight, ← Equiv.sum_comp (bitsEquiv 2) (fun b => ‖φ b ()‖^2)]
  change (∑ x, ‖cnotLowerTrack ((bitsEquiv 2).symm (bitsEquiv 2 x))‖ ^ 2) = 1
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (0 : BinaryWord (Fin 2))]
  · simp [cnotLowerTrack]
  · intro x _ hx
    simp [cnotLowerTrack,hx]
  · simp

private noncomputable def resourceOrder (v : ℕ) (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) :
    ((Sites s t → Report v) × (Fin 4 → Report v)) ≃
      (GadgetMemberEndpoint 2 → Report v) × (Fin 2 → Report v) :=
  (Equiv.sumArrowEquivProdArrow (Sites s t) (Fin 4) (Report v)).symm.trans
    ((Equiv.arrowCongr (controlledResourceEndpointEquiv s t) (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow (GadgetMemberEndpoint 2) (Fin 2) (Report v)))

/-- The complete controlled resource, including both later
retired packets, has unit mass for every control and original pad table. -/
theorem controlledResourceCipher_weight {v : ℕ}
    (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (c : Bool) :
    (∑ x : (Sites s t → Report v) × (Fin 4 → Report v),
      ‖controlledResourceCipher s t π p q out c x.1 x.2‖ ^ 2) = 1 := by
  let keys := controlledResourceReindex s t (packetData p q ∘ Subtype.val) out
  let mPad := keys ∘ Sum.inl
  let E := resourceOrder v s t
  let B := programMemberEquiv v π
  let M := wordGadgetMemberPad (nativeGadgetMemberBasis π (fun j => (mPad j).x))
    (nativeGadgetMemberBasis π (fun j => (mPad j).z))
    (gadgetMemberPhysicalAmplitudes c false ∘ memberTerminalCnot 0 1)
  let D := indexedCipherColumn π (keys ∘ Sum.inr) (fun b => cnotLowerTrack ((bitsEquiv 2).symm b))
  have hEntry (x : (Sites s t → Report v) × (Fin 4 → Report v)) :
      controlledResourceCipher s t π p q out c x.1 x.2 = M (B (E x).1) * D (E x).2 :=
    controlledResourceCipher_selected_member s t π p q out c x.1 x.2
  simp only [hEntry, norm_mul, mul_pow]
  rw [Equiv.sum_comp E (fun w => ‖M (B w.1)‖ ^ 2 * ‖D w.2‖ ^ 2), Fintype.sum_prod_type]
  have hDown : (∑ x, ‖D x‖ ^ 2) = 1 := lowerColumn_weight v π (keys ∘ Sum.inr)
  simp only [← Finset.mul_sum, hDown, mul_one]
  rw [Equiv.sum_comp B (fun w => ‖M w‖ ^ 2)]
  exact gadgetMemberDecoratedPad_weight 0 1 (by decide) c false _ _

private theorem normSq_to_starMul (a : ℂ) : star a * a = (↑(‖a‖ ^ 2) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem unit_star_sum {A : Type*} [Fintype A] (f : A → ℂ) (h : (∑ a, ‖f a‖^2) = 1) :
    (∑ a, star (f a) * f a) = 1 := by
  simp only [normSq_to_starMul, ← Complex.ofReal_sum, h, Complex.ofReal_one]

/-- Supply precisely the chosen physical resource for the current cut,
after its classical control is known. The unmeasured live ciphertext
and reference remain arbitrary. -/
noncomputable def nativeUseFreshSupply {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (c : Bool) :
    (g : NativeUseGroup) → Matrix (g.loadedBasis v s t Ref)
      (RegisterBasis v (nativeUseLoadedWorkingCount g) × Ref) ℂ
  | .hadamard _ => terminalWorkspaceInclusion (fun (a : BellRecord v) =>
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2)
  | .controlled _ => terminalWorkspaceInclusion (fun (a : (Sites s t → Report v) × (Fin 4 → Report v)) =>
      controlledResourceCipher s t (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c a.1 a.2)
  | .direct d => (1 : Matrix (RegisterBasis v (nativeDirectCount d+1) × Ref)
      (RegisterBasis v (nativeDirectCount d+1) × Ref) ℂ)

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v s t Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v Ref) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

/-- Initializing one selected resource after its control is fixed is an
isometry on arbitrary incoming physical data and retained reference. -/
theorem nativeUseFreshSupply_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (c : Bool) (g : NativeUseGroup) :
    let I := nativeUseFreshSupply (Ref := Ref) v s t c g
    Iᴴ * I = 1 := by
  cases g with
  | hadamard h =>
    exact terminalWorkspaceInclusion_isometry _ (unit_star_sum _ (clearHadamardResource_weight v))
  | controlled d =>
    exact terminalWorkspaceInclusion_isometry _ (unit_star_sum _ (controlledResourceCipher_weight s t
      (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c))
  | direct d =>
    let D := RegisterBasis v (nativeDirectCount d+1) × Ref
    change (1 : Matrix D D ℂ)ᴴ * (1 : Matrix D D ℂ) = (1 : Matrix D D ℂ)
    simp

/-- The actual loaded H, controlled, or direct read, following on-demand
supply of its selected honest resource, preserves mass before its
computational word is selected. -/
theorem nativeUseFreshPrepare_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (c : Bool) (g : NativeUseGroup) :
    let a := loadedNativeUseRound (Ref := Ref) (Out := Unit) v s t (Equiv.refl _) g default default 0
    let P := a.prepare * nativeUseFreshSupply (Ref := Ref) v s t c g
    Pᴴ * P = 1 := by
  dsimp only
  let a := loadedNativeUseRound (Ref := Ref) (Out := Unit) v s t (Equiv.refl _) g default default 0
  let I := nativeUseFreshSupply (Ref := Ref) v s t c g
  change (a.prepare*I)ᴴ * (a.prepare*I) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Iᴴ a.prepareᴴ, ← Matrix.mul_assoc a.prepareᴴ a.prepare]
  have h := (nativeUseLoadedPrepare_unitary (Ref := Ref) (Out := Unit) v s t (Equiv.refl _) g default default 0).1
  change a.prepareᴴ * a.prepare = 1 at h
  rw [h, Matrix.one_mul]
  exact nativeUseFreshSupply_isometry v s t c g

end QSampVerif.CCZInjection
