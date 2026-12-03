import Theorems.Lem_QSampVerif_CCZNativeFreshResourceMass
import Theorems.Lem_QSampVerif_CCZNativeAdaptiveReadController
import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical Kronecker

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- Live local ciphertext after the unopened resources have been left in
their separate tensor factor. The working and retired rows remain. -/
abbrev NativeUseBareRegister (v : ℕ) (s : Fin 11) (Ref : Type*) :=
  RegisterBasis v (nativeUseWorkingCount s) × (RegisterBasis v (nativeUseLowerCount s) × Ref)

private def finTenCases {P : Fin 10 → Sort*}
    (a₀ : P 0) (a₁ : P 1) (a₂ : P 2) (a₃ : P 3) (a₄ : P 4)
    (a₅ : P 5) (a₆ : P 6) (a₇ : P 7) (a₈ : P 8) (a₉ : P 9) (s : Fin 10) : P s := by
  refine Fin.cases a₀ (fun j => ?_) s
  refine Fin.cases a₁ (fun j => ?_) j
  refine Fin.cases a₂ (fun j => ?_) j
  refine Fin.cases a₃ (fun j => ?_) j
  refine Fin.cases a₄ (fun j => ?_) j
  refine Fin.cases a₅ (fun j => ?_) j
  refine Fin.cases a₆ (fun j => ?_) j
  refine Fin.cases a₇ (fun j => ?_) j
  refine Fin.cases a₈ (fun j => ?_) j
  exact Fin.cases a₉ (fun j => j.elim0) j

/-- The actual three transversal CNOTs before the indicated native reads
act only on the working rows. The other cuts have empty preludes. -/
def nativeUseBarePrelude (v : ℕ) (s : Fin 10) :
    Equiv.Perm (RegisterBasis v (nativeUseWorkingCount s.castSucc)) :=
  finTenCases (P := fun s => Equiv.Perm (RegisterBasis v (nativeUseWorkingCount s.castSucc)))
    ((nativeCNOTAtEquiv (useAddressPair (n := 6) 1 4 (by decide))).trans (nativeCNOTAtEquiv (useAddressPair (n := 6) 0 3 (by decide))))
    (nativeCNOTAtEquiv (useAddressPair (n := 6) 5 2 (by decide)))
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) s

theorem nativeUseCutPrelude_bare (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :
    nativeUseCutPrelude v split tr s Ref = (nativeUseBarePrelude v s).prodCongr (Equiv.refl _) := by
  apply Equiv.ext
  intro x
  fin_cases s <;> rfl

private theorem loadedWidth (s : Fin 10) : nativeUseWorkingCount s.castSucc =
    nativeUseLoadedWorkingCount (nativeUseLayerGroup s) := by fin_cases s <;> rfl

/-- Present the working rows and old retired rows in their loaded-input
prefix basis after the physical prelude. -/
def nativeUseBareInputEquiv (v : ℕ) (s : Fin 10) (Ref : Type*) :
    NativeUseBareRegister v s.castSucc Ref ≃
      RegisterBasis v (nativeUseLoadedWorkingCount (nativeUseLayerGroup s)) ×
        (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref) :=
  (Equiv.cast (congrArg (RegisterBasis v) (loadedWidth s))).prodCongr (Equiv.refl _)

private noncomputable def retireBare {A R : Type*} (v n : ℕ) :
    (RegisterBasis v 2 × (A × (RegisterBasis v n × R))) ≃ A × (RegisterBasis v (n+2) × R) where
  toFun x := (x.2.1,splitRetiredPackets v n (x.2.2.1,x.1),x.2.2.2)
  invFun x := ((splitRetiredPackets v n).symm x.2.1 |>.2,x.1,(splitRetiredPackets v n).symm x.2.1 |>.1,x.2.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Restore the working addresses and append the just-retired lower pair
in exactly its native location. -/
noncomputable def nativeUseBareOutputEquiv (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :
    (nativeUseLayerGroup s).survivingBasis v (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref) ≃
      NativeUseBareRegister v s.succ Ref :=
  finTenCases (P := fun s => (nativeUseLayerGroup s).survivingBasis v
      (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref) ≃ NativeUseBareRegister v s.succ Ref)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    ((loadedControlledOutputEquiv v _ tr _).trans (retireBare v 0))
    (Equiv.refl _) (Equiv.refl _)
    ((loadedControlledOutputEquiv v _ tr _).trans (retireBare v 2))
    (Equiv.refl _) ((loadedControlledOutputEquiv v _ tr _).trans (retireBare v 4)) (Equiv.refl _) s

/-- The control known when the resource is supplied. No resource choice
depends on the current Bell outcome. -/
def nativeUseBareControl (b : UseDecodedRecord) : NativeUseGroup → Bool
  | .controlled j => useDecodedBit b.2.2 j
  | _ => false

private noncomputable instance {R : Type*} [Fintype R] (v : ℕ)
    (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v s t R) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private noncomputable instance {R : Type*} [Fintype R] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v R) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

/-- The actual addressed native read with the selected honest resource
supplied at this cut. Its input and output omit unopened resource packets. -/
noncomputable def nativeUseBarePrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10) :
    Matrix (W v s × NativeUseBareRegister v s.succ Ref) (NativeUseBareRegister v s.castSucc Ref) ℂ :=
  let g := nativeUseLayerGroup s
  let R := RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref
  let P := (loadedNativeUseRound (Ref := R) (Out := Unit) v split tr (Equiv.refl _) g default default 0).prepare
  let J := nativeUseFreshSupply (Ref := R) v split tr (nativeUseBareControl b g) g
  let input := (((nativeUseBarePrelude v s).prodCongr (Equiv.refl R)).symm.trans
    (nativeUseBareInputEquiv v s Ref))
  let output := (nativeUseGroupClearWordEquiv v π g).prodCongr (nativeUseBareOutputEquiv v tr s Ref).symm
  (P * J).submatrix output input

/-- The addressed physical read is isometric before the raw word is
observed, even though the fresh resource raises the state dimension. -/
theorem nativeUseBarePrepare_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10) :
    let P := nativeUseBarePrepare (Ref := Ref) v split tr π b s
    Pᴴ * P = 1 := by
  dsimp only [nativeUseBarePrepare]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    nativeUseFreshPrepare_isometry, Matrix.submatrix_one_equiv]

private def bareFramePad {v : ℕ} (f : Bool × Bool) : Pad (Positions v) :=
  ⟨dataMask f.1,dataMask f.2⟩

/-- The literal work and lower-track under-pad frames, with the unopened
tensor factor kept outside the matrix. -/
noncomputable def nativeUseBareFrame {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    Matrix (NativeUseBareRegister v s.succ Ref) (NativeUseBareRegister v s.succ Ref) ℂ :=
  packetBankPadMatrix (Equiv.refl _) (bareFramePad ∘ nativeUseWorkingFrame split tr b s) ⊗ₖ
    (packetBankPadMatrix (Equiv.refl _) (bareFramePad ∘ nativeUseLowerFrame split tr b s) ⊗ₖ
      (1 : Matrix Ref Ref ℂ))

theorem nativeUseBareFrame_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    let F := nativeUseBareFrame (Ref := Ref) v split tr b s
    F * Fᴴ = 1 := by
  dsimp only [nativeUseBareFrame]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, packetBankPadMatrix_mul_conjTranspose, Matrix.one_kronecker_one]

end QSampVerif.CCZInjection
