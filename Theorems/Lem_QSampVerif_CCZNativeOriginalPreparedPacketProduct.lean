import Theorems.Lem_QSampVerif_CCZNativePreparedAuxChart
import Theorems.Lem_QSampVerif_CCZNativeClearFrames
import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

/-- Every original auxiliary packet belongs to exactly one of the 271
original preparation roots with its literal within-resource index. -/
def originalCCZPreparedAuxPacketEquiv : (Σ j : CCZPreparedAuxJob, Fin j.kind.logicalWires) ≃ CCZNodeAuxPacket :=
  let E : (Σ j : CCZPreparedAuxJob, Fin j.kind.logicalWires) ≃ CCZPreparedAuxPacket :=
    ⟨fun a => a.1.packet a.2,
      (fun
        | .inl j => ⟨.inl j,(0 : Fin 1)⟩
        | .inr (.inl j) => ⟨.inr (.inl j),(0 : Fin 1)⟩
        | .inr (.inr (.inl (j,r))) => ⟨.inr (.inr (.inl j)),r⟩
        | .inr (.inr (.inr (j,r))) => ⟨.inr (.inr (.inr j)),PreparationTreeKind.cnotGadgetEndpoints r⟩),
      (by
        rintro ⟨j,r⟩
        rcases j with j | (j | (j | j))
        · change Fin 1 at r
          have h := Subsingleton.elim r (0 : Fin 1)
          cases h
          rfl
        · change Fin 1 at r
          have h := Subsingleton.elim r (0 : Fin 1)
          cases h
          rfl
        · rfl
        · change Fin (16*2) at r
          change (⟨.inr (.inr (.inr j)),PreparationTreeKind.cnotGadgetEndpoints
            (PreparationTreeKind.cnotGadgetEndpoints.symm r)⟩ : Σ j : CCZPreparedAuxJob, Fin j.kind.logicalWires) = _
          rw [Equiv.apply_symm_apply]),
      (by
        rintro (a | (a | (⟨a,r⟩ | ⟨a,r⟩)))
        · rfl
        · rfl
        · rfl
        · change Sum.inr (Sum.inr (Sum.inr (a,PreparationTreeKind.cnotGadgetEndpoints.symm
            (PreparationTreeKind.cnotGadgetEndpoints r)))) = _
          rw [Equiv.symm_apply_apply])⟩
  E.trans cczPreparedAuxPacketEquiv.symm

theorem originalCCZPreparedAuxPacketEquiv_at (j : CCZPreparedAuxJob) (r : Fin j.kind.logicalWires) :
    originalCCZPreparedAuxPacketEquiv ⟨j,r⟩ = j.nodePacket r := rfl

/-- The norm of a product of independent prepared groups is precisely
the product of the group norms, including the original auxiliary
jobs whose word widths vary with their resource kind. -/
theorem originalCCZPacketProduct_weight {v : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (ψ : ∀ i, (J i → Report v) → ℂ) :
    nativePlainMass (fun x : (Σ i, J i) → Report v => ∏ i, ψ i (fun r => x ⟨i,r⟩)) =
      ∏ i, nativePlainMass (ψ i) := by
  let E := Equiv.piCurry (fun (i : I) (_ : J i) => Report v)
  let w (i : I) (x : J i → Report v) := ‖ψ i x‖ ^ 2
  unfold nativePlainMass
  simp only [norm_prod,← Finset.prod_pow]
  have he : (∑ x : (Σ i, J i) → Report v, ∏ i, w i (fun r => x ⟨i,r⟩)) =
      ∑ x : ∀ i, J i → Report v, ∏ i, w i (x i) :=
    E.symm.sum_comp (fun x => ∏ i, w i (fun r => x ⟨i,r⟩)) |>.symm
  exact he.trans (Fintype.prod_sum w).symm

/-- Relabeling all original packet coordinates preserves their joint
pad action, including rows that are entangled across the chart. -/
theorem packetBankPadMatrix_at_equiv {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {v : ℕ} (E : A ≃ B) (π : Equiv.Perm (Positions v)) (k : B → Pad (Positions v))
    (ψ : (B → Report v) → ℂ) (x : B → Report v) :
    (packetBankPadMatrix π k *ᵥ ψ) x =
      (packetBankPadMatrix π (k ∘ E) *ᵥ fun a => ψ (a ∘ E.symm)) (x ∘ E) := by
  simp only [packetBankPadMatrix_mulVec,applyPacketPads,Function.comp_apply]
  change (∏ j : B, sign ((k j).z ⬝ᵥ (x j + (k j).x))) * _ =
    (∏ j : A, sign ((k (E j)).z ⬝ᵥ (x (E j) + (k (E j)).x))) * _
  rw [E.prod_comp (fun j => sign ((k j).z ⬝ᵥ (x j + (k j).x)))]
  apply congrArg (_ * ·)
  apply congrArg ψ
  funext j
  simp only [Function.comp_apply,E.apply_symm_apply]

/-- Independent original packet pads applied to the entire prepared
frontier act on every original variable-width group at its own
physical packet coordinates. -/
theorem originalCCZPacketProduct_pad {v : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (π : Equiv.Perm (Positions v)) (k : (Σ i, J i) → Pad (Positions v))
    (ψ : ∀ i, (J i → Report v) → ℂ) (x : (Σ i, J i) → Report v) :
    (packetBankPadMatrix π k *ᵥ (fun z => ∏ i, ψ i (fun r => z ⟨i,r⟩))) x =
      ∏ i, (packetBankPadMatrix π (fun r => k ⟨i,r⟩) *ᵥ ψ i) (fun r => x ⟨i,r⟩) := by
  simp only [packetBankPadMatrix_mulVec,applyPacketPads,Fintype.prod_sigma,Finset.prod_mul_distrib]

end QSampVerif.TriorthogonalCCZ
