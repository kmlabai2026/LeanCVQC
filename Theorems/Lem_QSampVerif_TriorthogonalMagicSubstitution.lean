import Theorems.Lem_QSampVerif_TriorthogonalHonestTree

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode

/-- Tensor an input resource in the actual native magic addresses 0, 1, 2.
The live data are moved to addresses 3, 4, 5. -/
noncomputable def insertMagicCipher {Ref : Type*} {v : ℕ} (magic : RegisterBasis v 3 → ℂ) :
    UseCipher v 3 Ref →ₗ[ℂ] UseCipher v 6 Ref where
  toFun data a r := magic (a ∘ Fin.castAdd 3) * data (a ∘ Fin.natAdd 3) r
  map_add' f g := by funext a r; exact mul_add _ _ _
  map_smul' c f := by funext a r; exact mul_left_comm _ _ _

/-- The accepted physical native branch accepts an arbitrary supplied
three-block ciphertext. Its classical branch decisions stay fixed. -/
noncomputable def physicalNativeCCZWithMagic {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (resource : NativeUseKeys v)
    (key : RegisterKeys v 3) (raw : InstructionReport v (.ccz (0 : Fin 3) 1 2))
    (magic : RegisterBasis v 3 → ℂ) : UseCipher v 3 Ref →ₗ[ℂ] UseCipher v 3 Ref :=
  let k := loadNativeUseKeys resource key
  match decodeNativeUse split tr π aux k raw.1 with
  | none => 0
  | some lab =>
    ((nativeHonestUseProgram split tr π aux lab.2.2).physical k (nativeUseBranchEquiv v raw)).comp
      (insertMagicCipher magic)

/-- The existing concrete honest instrument is the actual native branch
with its ideal encrypted resource supplied at these input addresses. -/
theorem physicalNativeCCZWithMagic_ideal {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (resource : NativeUseKeys v)
    (key : RegisterKeys v 3) (raw : InstructionReport v (.ccz (0 : Fin 3) 1 2)) :
    physicalNativeCCZWithMagic (Ref := Ref) split tr π aux resource key raw
      (TriorthogonalCCZ.authenticatedMagicColumn π
        (activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource key) ∘ Fin.castAdd 3)) =
      (honestNativeCCZStep split tr π aux resource).physical key raw := rfl

/-- Fix the live data and view the original accepted physical CCZ
operation as a linear map of the supplied three-block ciphertext. -/
noncomputable def physicalNativeCCZ_fromMagic {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (resource : NativeUseKeys v)
    (key : RegisterKeys v 3) (raw : InstructionReport v (.ccz (0 : Fin 3) 1 2))
    (data : UseCipher v 3 Ref) : (RegisterBasis v 3 → ℂ) →ₗ[ℂ] UseCipher v 3 Ref where
  toFun magic := physicalNativeCCZWithMagic split tr π aux resource key raw magic data
  map_add' f g := by
    unfold physicalNativeCCZWithMagic
    dsimp only
    split
    · simp
    · simp only [LinearMap.comp_apply, ← map_add]
      congr 1
      funext a r
      exact add_mul _ _ _
  map_smul' c f := by
    unfold physicalNativeCCZWithMagic
    dsimp only
    split
    · simp
    · simp only [LinearMap.comp_apply, ← map_smul]
      congr 1
      funext a r
      change c * f (a ∘ Fin.castAdd 3) * data (a ∘ Fin.natAdd 3) r =
        f (a ∘ Fin.castAdd 3) * (c * data (a ∘ Fin.natAdd 3) r)
      ring

end QSampVerif.CCZInjection

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode

open CCZInjection

/-- The magic input slice of a parent local branch carries exactly its
selected child's verifier keys. -/
theorem childMagicKeys_loaded {v : ℕ} (S : HonestNodeResources v)
    (children : Fin 14 → RegisterKeys v 3) (i : Fin 14) (live : RegisterKeys v 3) :
    activeUseKeys (by decide : 6 ≤ 6)
      (loadNativeUseKeys ((useChildMagicKeys S children).transversal.pads i) live) ∘
      Fin.castAdd 3 = children i := by
  funext j
  fin_cases j <;> rfl

section Dyads

variable {A B : Type*}

/-- The ket-bra matrix of a possibly subnormalized column. -/
def columnDyad (x : A → ℂ) (a b : A) : ℂ := x a * star (x b)

/-- Original physical branch on density matrices, in the same finite basis
as its amplitude map. -/
noncomputable def applyDyadLinear [Fintype A] (M : (A → ℂ) →ₗ[ℂ] (B → ℂ))
    (ρ : A → A → ℂ) (a b : B) : ℂ := by
  classical
  exact ∑ i, ∑ j, M (Pi.single i 1) a * ρ i j * star (M (Pi.single j 1) b)

private theorem apply_basis_sum [Fintype A] (M : (A → ℂ) →ₗ[ℂ] (B → ℂ))
    (x : A → ℂ) (b : B) : by
    classical
    exact M x b = ∑ i, x i * M (Pi.single i 1) b := by
  classical
  have hx : x = ∑ i : A, x i • Pi.single i (1 : ℂ) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  calc
    M x b = M (∑ i : A, x i • Pi.single i (1 : ℂ)) b := congrArg (fun x => M x b) hx
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Correct rank-one action for a general density input on this finite basis. -/
theorem applyDyadLinear_smul_column [Fintype A] (M : (A → ℂ) →ₗ[ℂ] (B → ℂ))
    (p : ℂ) (x : A → ℂ) (a b : B) :
    applyDyadLinear M (fun i j => p * columnDyad x i j) a b = p * columnDyad (M x) a b := by
  classical
  unfold applyDyadLinear columnDyad
  rw [apply_basis_sum M x a, apply_basis_sum M x b, star_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul]
  ring

end Dyads

private noncomputable def uncurriedOutputLinear {A B R : Type*} (M : (A → ℂ) →ₗ[ℂ] (B → R → ℂ)) :
    (A → ℂ) →ₗ[ℂ] (B × R → ℂ) where
  toFun x ar := M x ar.1 ar.2
  map_add' x y := by funext ar; rw [map_add]; rfl
  map_smul' c x := by funext ar; rw [map_smul]; rfl

/-- At any accepted raw parent injection branch, a supplied physical
resource dyad of weight `p` produces weight `p` times the actual honest
physical output. This applies to both mixed input density matrices and
rank-one input only through the explicit equality of their entries. -/
theorem consumeChildMagicDensity {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (children : Fin 14 → RegisterKeys v 3) (i : Fin 14)
    (key : RegisterKeys v 3) (raw : InstructionReport v (.ccz (0 : Fin 3) 1 2))
    (data : UseCipher v 3 Ref) (ρ : RegisterBasis v 3 → RegisterBasis v 3 → ℂ) (p : ℂ)
    (h : ∀ a b, ρ a b = p * columnDyad (authenticatedMagicColumn π (children i)) a b)
    (x y : RegisterBasis v 3 × Ref) :
    let R := (useChildMagicKeys S children).transversal
    let M := physicalNativeCCZ_fromMagic (R.split i) (R.tracks i) π (R.aux i) (R.pads i) key raw data
    let N := honestNativeCCZStep (Ref := Ref) (R.split i) (R.tracks i) π (R.aux i) (R.pads i)
    applyDyadLinear (uncurriedOutputLinear M) ρ x y = p *
      columnDyad (fun a : RegisterBasis v 3 × Ref => N.physical key raw data a.1 a.2) x y := by
  dsimp only
  let R := (useChildMagicKeys S children).transversal
  let M := physicalNativeCCZ_fromMagic (R.split i) (R.tracks i) π (R.aux i) (R.pads i) key raw data
  let N := honestNativeCCZStep (Ref := Ref) (R.split i) (R.tracks i) π (R.aux i) (R.pads i)
  have hρ : ρ = fun a b => p * columnDyad (authenticatedMagicColumn π (children i)) a b :=
    funext fun a => funext fun b => h a b
  change applyDyadLinear (uncurriedOutputLinear M) ρ x y =
    p * columnDyad (fun a : RegisterBasis v 3 × Ref => N.physical key raw data a.1 a.2) x y
  rw [hρ, applyDyadLinear_smul_column]
  have hM := physicalNativeCCZWithMagic_ideal (Ref := Ref)
    (R.split i) (R.tracks i) π (R.aux i) (R.pads i) key raw
  change physicalNativeCCZWithMagic (R.split i) (R.tracks i) π (R.aux i) (R.pads i) key raw
      (authenticatedMagicColumn π (activeUseKeys (by decide : 6 ≤ 6)
        (loadNativeUseKeys ((useChildMagicKeys S children).transversal.pads i) key) ∘
        Fin.castAdd 3)) = N.physical key raw at hM
  rw [childMagicKeys_loaded] at hM
  exact congrArg (fun L : UseCipher v 3 Ref →ₗ[ℂ] UseCipher v 3 Ref =>
    p * columnDyad (fun a : RegisterBasis v 3 × Ref => L data a.1 a.2) x y) hM

end QSampVerif.TriorthogonalCCZ
