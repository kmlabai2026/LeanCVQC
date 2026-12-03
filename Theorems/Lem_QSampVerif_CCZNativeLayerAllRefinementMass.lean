import Theorems.Lem_QSampVerif_CCZNativeLayerBareCausality

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev Word (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The mass of a fixed decoded refinement, in the resource-on-demand
basis. The underlying raw rows are counted once and only when their
strict unshifted decode gives exactly this refinement. -/
noncomputable def nativeUseLayerBareFixedMass {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, Word v j) (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ) :
    (k h : ℕ) → k+h ≤ 14*10 → (NativeUseLayerBareRegister v k Ref → ℂ) → ℝ
  | k, 0, _, ψ => effect k ψ
  | k, h+1, hK, ψ =>
    let s : Fin (14*10) := ⟨k,by omega⟩
    let P := nativeUseLayerBarePrepare v split tr π b s
    let F := nativeUseLayerBareCorrection v split tr b s
    ∑ w : Word v k, if nativeUseLayerBareDecode v π s w = some (nativeUseLayerLabel b s)
      then nativeUseLayerBareFixedMass v split tr π b mask effect (k+1) h (by omega)
        (F *ᵥ (measuredWordSlice (w+mask k) *ᵥ (P *ᵥ ψ)))
      else 0

private theorem planMass_succ {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (prior : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, Word v j) (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+(h+1) ≤ 14*10) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    let s : Fin (14*10) := ⟨k,by omega⟩
    let P := nativeUseLayerBarePrepare v split tr π prior s
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) effect mask k (h+1)
      (nativeUseLayerBarePlan v split tr π k (h+1) hK prior) ψ =
    ∑ w : Word v k,
      match nativeUseLayerBareDecode v π s w with
      | none => 0
      | some label =>
        let updated := nativeUseLayerRecordUpdate prior s label
        let F := nativeUseLayerBareCorrection v split tr updated s
        nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) effect mask (k+1) h
          (nativeUseLayerBarePlan v split tr π (k+1) h (by omega) updated)
          (F *ᵥ (measuredWordSlice (w+mask k) *ᵥ (P *ᵥ ψ))) := by
  dsimp only
  rw [nativeUseLayerBarePlan,nativePlainPlanMass]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  let s : Fin (14*10) := ⟨k,by omega⟩
  cases nativeUseLayerBareDecode v π s w <;> rfl

/-- Summing distinct decoded refinements and their compatible raw words
is exactly the one deterministic native controller. Future decoder labels
are never used to select the current resource or frame. -/
theorem nativeUseLayerBarePlan_mass_eq_refinements {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ j, Word v j)
    (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+h = 14*10) (prior : Fin 14 → UseDecodedRecord) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) effect mask k h
      (nativeUseLayerBarePlan v split tr π k h (le_of_eq hK) prior) ψ =
      ∑ b : Fin 14 → UseDecodedRecord, if nativeUseLayerPrefixAgreement k prior b then
        nativeUseLayerBareFixedMass v split tr π b mask effect k h (le_of_eq hK) ψ else 0 := by
  induction h generalizing k prior with
  | zero =>
    have hk : k = 14*10 := by omega
    subst k
    change effect (14*10) ψ = ∑ b, if nativeUseLayerPrefixAgreement (14*10) prior b then effect (14*10) ψ else 0
    have hPrefix (b : Fin 14 → UseDecodedRecord) : nativeUseLayerPrefixAgreement (14*10) prior b ↔ b = prior :=
      ⟨fun q => (nativeUseLayerPrefixAgreement_terminal q).symm, fun q => by subst b; exact fun _ _ => rfl⟩
    simp only [hPrefix, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | succ h ih =>
    let s : Fin (14*10) := ⟨k,by omega⟩
    let decode (w : Word v k) := nativeUseLayerBareDecode v π s w
    let label (b : Fin 14 → UseDecodedRecord) := nativeUseLayerLabel b s
    let child (b : Fin 14 → UseDecodedRecord) (w : Word v k) :=
      nativeUseLayerBareCorrection v split tr b s *ᵥ
        (measuredWordSlice (w+mask k) *ᵥ (nativeUseLayerBarePrepare v split tr π b s *ᵥ ψ))
    let term (b : Fin 14 → UseDecodedRecord) (w : Word v k) :=
      nativeUseLayerBareFixedMass v split tr π b mask effect (k+1) h (by omega) (child b w)
    have hDist (b : Fin 14 → UseDecodedRecord) :
        (if nativeUseLayerPrefixAgreement k prior b then
          nativeUseLayerBareFixedMass v split tr π b mask effect k (h+1) (le_of_eq hK) ψ else 0) =
          ∑ w : Word v k, if nativeUseLayerPrefixAgreement k prior b ∧ decode w = some (label b)
            then term b w else 0 := by
      rw [nativeUseLayerBareFixedMass]
      change (if nativeUseLayerPrefixAgreement k prior b then
          ∑ w : Word v k, if decode w = some (label b) then term b w else 0 else 0) = _
      by_cases hb : nativeUseLayerPrefixAgreement k prior b <;> simp [hb]
    simp only [hDist]
    rw [Finset.sum_comm, planMass_succ]
    apply Finset.sum_congr rfl
    intro w _
    change (match decode w with
      | none => _
      | some a => _) = ∑ b : Fin 14 → UseDecodedRecord,
        if nativeUseLayerPrefixAgreement k prior b ∧ decode w = some (label b) then term b w else 0
    cases hd : decode w with
    | none => simp
    | some a =>
      let updated := nativeUseLayerRecordUpdate prior s a
      let ψ' := nativeUseLayerBareCorrection v split tr updated s *ᵥ
        (measuredWordSlice (w+mask k) *ᵥ (nativeUseLayerBarePrepare v split tr π prior s *ᵥ ψ))
      change nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) effect mask
        (k+1) h (nativeUseLayerBarePlan v split tr π (k+1) h (by omega) updated) ψ' =
          ∑ b : Fin 14 → UseDecodedRecord,
            if nativeUseLayerPrefixAgreement k prior b ∧ some a = some (label b) then term b w else 0
      rw [ih (k+1) (by omega) updated ψ']
      apply Finset.sum_congr rfl
      intro b _
      have hPrefix : nativeUseLayerPrefixAgreement (k+1) updated b ↔
          nativeUseLayerPrefixAgreement k prior b ∧ some a = some (label b) := by
        exact (nativeUseLayerPrefixAgreement_update_iff prior b s a).trans
          (and_congr Iff.rfl Option.some_inj.symm)
      by_cases hb : nativeUseLayerPrefixAgreement (k+1) updated b
      · rw [if_pos hb, if_pos (hPrefix.mp hb)]
        have hP : nativeUseLayerBarePrepare (Ref := Ref) v split tr π prior s =
            nativeUseLayerBarePrepare v split tr π b s := by
          rw [nativeUseLayerBarePrepare_usesPrefix (Ref := Ref) v split tr π prior b s (hPrefix.mp hb).1]
        have hF : nativeUseLayerBareCorrection (Ref := Ref) v split tr updated s =
            nativeUseLayerBareCorrection v split tr b s := by
          rw [nativeUseLayerBareCorrection_usesPrefix (Ref := Ref) v split tr updated b s hb]
        have hψ : ψ' = child b w := by
          unfold ψ' child
          rw [hF,hP]
        exact congrArg _ hψ
      · rw [if_neg hb, if_neg (mt hPrefix.mpr hb)]

/-- The sum over every complete refinement of the entire fourteen-invocation native
layer is subnormalized for arbitrary physical masks and entangled input. -/
theorem nativeUseLayerBareFixedMass_total_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ j, Word v j)
    (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ) (hEffect : ∀ j ψ, effect j ψ ≤ nativePlainMass ψ)
    (ψ : NativeUseLayerBareRegister v 0 Ref → ℂ) :
    (∑ b : Fin 14 → UseDecodedRecord, nativeUseLayerBareFixedMass v split tr π b mask effect 0 (14*10) (by decide) ψ) ≤
      nativePlainMass ψ := by
  let prior : Fin 14 → UseDecodedRecord := default
  have h := nativeUseLayerBarePlan_mass_eq_refinements v split tr π mask effect 0 (14*10) (by decide) prior ψ
  have hTrivial (b : Fin 14 → UseDecodedRecord) : nativeUseLayerPrefixAgreement 0 prior b :=
    fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  simp only [hTrivial, if_true] at h
  rw [← h]
  exact nativeUseLayerBarePlan_mass_le v split tr π 0 (14*10) (by decide) prior mask effect hEffect ψ

end QSampVerif.CCZInjection
