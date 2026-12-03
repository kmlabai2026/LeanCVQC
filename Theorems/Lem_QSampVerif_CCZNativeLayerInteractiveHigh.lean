import Theorems.Lem_QSampVerif_CCZNativeLayerOuterBudget
import Theorems.Lem_QSampVerif_CCZNativeRawTable

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- An entire physical history retains the original raw word and separate
Fourier index at all 140 chronological cuts. -/
abbrev NativeUseLayerCompleteOuter (v : ℕ) := ∀ i : Fin N, NativeUseLayerOuterCut v i

private def extendOuter (v : ℕ) (h : NativeUseLayerCompleteOuter v) (k : ℕ) : NativeUseLayerOuterCut v k :=
  if hk : k < N then h ⟨k,hk⟩ else ((0,0),0)

private theorem extendOuter_active (v : ℕ) (h : NativeUseLayerCompleteOuter v) (i : Fin N) :
    extendOuter v h i = h i := dif_pos i.isLt

/-- Interpret the public reports of the complete chronological outer tape
in the original Hadamard, controlled-CNOT and direct raw record types. -/
noncomputable def nativeUseLayerCompleteOuterRaw (v : ℕ) (h : NativeUseLayerCompleteOuter v) :
    Fin 14 → UseRawRecord v :=
  (nativeUseLayerRawTableEquiv v).symm (fun i => (h i).2)

/-- The original hidden Pauli indices of an outer history, in the exact
chronological replay type used by the physical pad average. -/
noncomputable def nativeUseLayerCompleteOuterMasks (v : ℕ) (h : NativeUseLayerCompleteOuter v) :
    FutureUseMasks (nativeUseLayerGroupWidth v) 0 N :=
  physicalRawOuterMaskTail (nativeUseLayerGroupWidth v) (extendOuter v h) 0 N

private theorem completeOuter_raw_eq (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (h : NativeUseLayerCompleteOuter v) :
    (fun k => (extendOuter v h k).2) =
      nativeUseLayerOriginalRawAt v split tr π (nativeUseLayerCompleteOuterRaw v h) b := by
  funext k
  by_cases hk : k < N
  · let i : Fin N := ⟨k,hk⟩
    have hE := (nativeUseLayerRawTableEquiv v).apply_symm_apply (fun j => (h j).2)
    exact (congrArg Prod.snd (extendOuter_active v h i)).trans
      ((congrFun hE i).symm.trans
        (nativeUseLayerRawTableEquiv_original v split tr π _ b i))
  · unfold extendOuter nativeUseLayerOriginalRawAt
    rw [dif_neg hk,dif_neg hk]

/-- The raw-dependent reference operator used by the collective budget is
the exact forward execution of the native pad-twirled outer suffix. The
private trap permutation and strict decoded labels only interpret the
already fixed public transcript. -/
theorem nativeUseLayerCompleteOuter_eq_suffix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (h : NativeUseLayerCompleteOuter v) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let R := nativeUseLayerOriginalRawAt v split tr π (nativeUseLayerCompleteOuterRaw v h) b
    loadedSuffixOuter m V P (fun k => M k (fun i => R i)) R 0 N (nativeUseLayerCompleteOuterMasks v h) initial =
      physicalRawOuterOperator m V P M initial N h := by
  dsimp only
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let R := nativeUseLayerOriginalRawAt v split tr π (nativeUseLayerCompleteOuterRaw v h) b
  let t := extendOuter v h
  have hr : (fun k => (t k).2) = R := completeOuter_raw_eq v split tr π b h
  have hh := physicalRawOuterOperator_eq_suffix m V P M initial t 0 N
  dsimp only at hh
  have ha : (fun k => M k (fun (i : Fin k) => (t i).2)) = fun k => M k (fun (i : Fin k) => R i) := by
    funext k
    exact congrArg (M k) (funext fun i => congrFun hr i)
  change loadedSuffixOuter m V P (fun k => M k (fun i => (t i).2)) (fun k => (t k).2) 0 N
      (nativeUseLayerCompleteOuterMasks v h) initial =
      physicalRawOuterOperator m V P M initial N (fun i : Fin N => t i) at hh
  rw [ha,hr] at hh
  exact hh.trans (congrArg (physicalRawOuterOperator m V P M initial N)
    (funext (extendOuter_active v h)))

/-- The complete actual interactive fourteen-use CCZ layer has at most the
original first-high-packet trap error times its incoming reference mass.
The malicious action can depend on every earlier physical raw word. -/
theorem nativeUseLayerInteractive_firstHigh_le {J : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (η : NativeUseLayerData → ℂ) (hη : ∑ a, ‖η a‖ ^ 2 ≤ 1) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (hM : ∀ k, k < N → ∀ r, IsKrausContraction (M k r))
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (prep : NativeUseLayerCompleteOuter v → Option (Fin J)) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let G h := physicalRawOuterOperator m V P M initial N h
    let q := nativeUseLayerCompleteOuterMasks v
    let raw := nativeUseLayerCompleteOuterRaw v
    let bucket h := nativeUseContinuationBucket v split (nativeUseLayerTapeTable v (q h)) (prep h)
    (∑ j : Fin (14*59), ∑ h : NativeUseLayerCompleteOuter v,
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
        if bucket h = some (.inr j) then nativeUseLayerAcceptedTrace v split tr π (raw h) (q h) η aux (G h) else 0) ≤
    (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * refMass (nativeUseLayerLiveReference v split tr 0 aux) initial := by
  dsimp only
  exact nativeUseLayerAcceptedTrace_firstHigh_le v split tr
    (nativeUseLayerCompleteOuterRaw v) (nativeUseLayerCompleteOuterMasks v) prep (fun _ => η) (fun _ => aux)
    (physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerPrepareAt v split tr) M initial N)
    (fun _ => hη) _ (nativeUseLayerOuter_collectiveReferenceBudget v split tr aux M hM initial)

end QSampVerif.CCZInjection
