import Theorems.Lem_QSampVerif_CCZNativeBareCut
import Theorems.Lem_QSampVerif_CCZNativeControllerTape

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2800
set_option maxHeartbeats 900000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev Word (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The native reduced register at a natural chronological index. The
suffix definitions use stages at most ten. -/
def nativeUseBareStage (k : ℕ) : Fin 11 := ⟨min k 10, Nat.lt_succ_of_le (min_le_right _ _)⟩

abbrev NativeUseBareTime (v k : ℕ) (Ref : Type*) := NativeUseBareRegister v (nativeUseBareStage k) Ref

private theorem stage_before (k : Fin 10) : nativeUseBareStage k = k.castSucc := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt k.isLt)

private theorem stage_after (k : Fin 10) : nativeUseBareStage (k.val+1) = k.succ := by
  apply Fin.ext
  exact min_eq_left k.isLt

private def beforeAddress (v : ℕ) (s : Fin 10) (Ref : Type*) :
    NativeUseBareTime v s Ref ≃ NativeUseBareRegister v s.castSucc Ref :=
  Equiv.cast (congrArg (fun j => NativeUseBareRegister v j Ref) (stage_before s))

private def afterAddress (v : ℕ) (s : Fin 10) (Ref : Type*) :
    NativeUseBareTime v (s.val+1) Ref ≃ NativeUseBareRegister v s.succ Ref :=
  Equiv.cast (congrArg (fun j => NativeUseBareRegister v j Ref) (stage_after s))

/-- The actual next preparation on naturally indexed working/retired rows. -/
noncomputable def nativeUseBarePrepareAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (prior : UseDecodedRecord) (s : Fin 10) :
    Matrix (Word v s × NativeUseBareTime v (s.val+1) Ref) (NativeUseBareTime v s Ref) ℂ :=
  (nativeUseBarePrepare (Ref := Ref) v split tr π prior s).submatrix
    ((Equiv.refl (Word v s)).prodCongr (afterAddress v s Ref)) (beforeAddress v s Ref)

/-- The actual correction uses the decoded word and the existing record. -/
noncomputable def nativeUseBareCorrectionAt {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    Matrix (NativeUseBareTime v (s.val+1) Ref) (NativeUseBareTime v (s.val+1) Ref) ℂ :=
  ((nativeUseBareFrame (Ref := Ref) v split tr b s)ᴴ).submatrix (afterAddress v s Ref) (afterAddress v s Ref)

private theorem barePrepareAt_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (prior : UseDecodedRecord) (s : Fin 10) :
    let P := nativeUseBarePrepareAt (Ref := Ref) v split tr π prior s
    Pᴴ * P = 1 := by
  dsimp only [nativeUseBarePrepareAt]
  rw [Matrix.conjTranspose_submatrix]
  let P := nativeUseBarePrepare (Ref := Ref) v split tr π prior s
  let B := beforeAddress v s Ref
  let A := (Equiv.refl (Word v s)).prodCongr (afterAddress v s Ref)
  have h := Matrix.submatrix_mul_equiv Pᴴ P B A B
  have hP : Pᴴ * P = 1 := nativeUseBarePrepare_isometry v split tr π prior s
  rw [hP, Matrix.submatrix_one_equiv] at h
  exact h

private theorem bareCorrectionAt_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    let F := nativeUseBareCorrectionAt (Ref := Ref) v split tr b s
    Fᴴ * F = 1 := by
  dsimp only [nativeUseBareCorrectionAt]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_conjTranspose,
    nativeUseBareFrame_unitary, Matrix.submatrix_one_equiv]

/-- The native chronological controller loads the next selected normalized
resource using the previous strict decoded outcomes, observes the shifted
physical row, and updates its state using the unshifted saved word. -/
noncomputable def nativeUseBarePlan {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) :
    (k h : ℕ) → k+h ≤ 10 → UseDecodedRecord →
      NativePlainPlan (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref) k h
  | _, 0, _, _ => PUnit.unit
  | k, h+1, hK, prior =>
    let s : Fin 10 := ⟨k,by omega⟩
    (nativeUseBarePrepareAt v split tr π prior s,fun w =>
      (nativeUseDecodeWord v π (nativeUseLayerGroup s) w).map fun label =>
        let new := nativeUseRecordUpdate prior s label
        (nativeUseBareCorrectionAt v split tr new s,nativeUseBarePlan v split tr π (k+1) h (by omega) new))

theorem nativeUseBarePlan_bounded {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k h : ℕ) (hK : k+h ≤ 10) (prior : UseDecodedRecord) :
    nativePlainPlanBounded (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref) k h
      (nativeUseBarePlan v split tr π k h hK prior) := by
  induction h generalizing k prior with
  | zero => trivial
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    rw [nativeUseBarePlan, nativePlainPlanBounded]
    refine ⟨le_of_eq (barePrepareAt_isometry v split tr π prior s), fun w => ?_⟩
    dsimp only
    cases nativeUseDecodeWord v π (nativeUseLayerGroup k) w with
    | none => trivial
    | some label =>
      simp only [Option.map_some]
      let new := nativeUseRecordUpdate prior s label
      exact ⟨le_of_eq (bareCorrectionAt_isometry v split tr new s), ih (k+1) (by omega) new⟩

/-- The complete on-demand adaptive native use is subnormalized for any
shifted physical word history. All decoded records occur in this one
instrument, and the suffix can use an arbitrary bounded terminal effect. -/
theorem nativeUseBarePlan_mass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k h : ℕ) (hK : k+h ≤ 10) (prior : UseDecodedRecord)
    (mask : ∀ j, Word v j) (effect : ∀ j, (NativeUseBareTime v j Ref → ℂ) → ℝ)
    (hEffect : ∀ j ψ, effect j ψ ≤ nativePlainMass ψ) (ψ : NativeUseBareTime v k Ref → ℂ) :
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref)
      effect mask k h (nativeUseBarePlan v split tr π k h hK prior) ψ ≤ nativePlainMass ψ :=
  nativePlainPlanMass_le _ _ effect mask hEffect k h _ (nativeUseBarePlan_bounded v split tr π k h hK prior) ψ

end QSampVerif.CCZInjection
