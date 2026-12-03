import Theorems.Lem_QSampVerif_CCZOneBadDecoderPhysicalBell
import Theorems.Lem_QSampVerif_CCZOneBadDecoderReference
import Theorems.Lem_QSampVerif_CCZPhysicalBellMatrices

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary Distillation CCZInjection
open scoped Matrix Classical

private abbrev Tape (v : ℕ) :=
  ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

private theorem sign_norm (x : ZMod 2) : ‖sign x‖ = 1 := by
  have h : x = 0 ∨ x = 1 := by decide +revert
  rcases h with rfl | rfl <;> simp

/-- The Bell measurement instrument with the incoming reconstructed
Pauli has total weight equal to its incoming physical packet weight. -/
theorem reconstructedDecoderBell_totalWeight {Ref : Type*} [Fintype Ref] (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ) :
    let f := encodeBellPairs v 11 π p r ψ
    (∑ raw : Fin 11 → BellRecord v, nativePlainMass (readAttackedBellPairBank v 11
      (fun j => (decoder j).1) (fun j => (decoder j).2)
      (bellPairBankDataFault v 11 (decoderMeasuredControlPads i syn) f) raw)) =
      ∑ a : Fin 11 → BellRecord v, nativePlainMass (f a) := by
  dsimp only
  let f := encodeBellPairs v 11 π p r ψ
  let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
  let g j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
  let S := bellReadMatrix v 11 e g
  have hnorm (raw : Fin 11 → BellRecord v) (x : Ref) :
      ‖readAttackedBellPairBank v 11 (fun j => (decoder j).1) (fun j => (decoder j).2)
        (bellPairBankDataFault v 11 (decoderMeasuredControlPads i syn) f) raw x‖^2 =
        ‖(S *ᵥ (f · x)) raw‖^2 := by
    rw [reconstructedDecoderBell_eq_effective,norm_mul,norm_prod]
    simp only [sign_norm,Finset.prod_const_one,one_mul]
    have h := bellReadMatrix_mul_bellPacketMatrix v 11 π p r e g ψ raw x
    rw [← Matrix.mulVec_mulVec] at h
    exact congrArg (fun z : ℂ => ‖z‖^2) h.symm
  calc
    _ = ∑ raw : Fin 11 → BellRecord v, ∑ x : Ref, ‖(S *ᵥ (f · x)) raw‖^2 := by
      unfold nativePlainMass
      apply Finset.sum_congr rfl
      intro raw _
      exact Finset.sum_congr rfl (fun x _ => hnorm raw x)
    _ = ∑ x : Ref, ∑ raw : Fin 11 → BellRecord v, ‖(S *ᵥ (f · x)) raw‖^2 := Finset.sum_comm
    _ = ∑ x : Ref, ∑ a : Fin 11 → BellRecord v, ‖f a x‖^2 := by
      apply Finset.sum_congr rfl
      intro x _
      exact nativePlainMass_isometry S (bellReadMatrix_isometry v 11 e g) (f · x)
    _ = _ := Finset.sum_comm

/-- Physical mass of one actual accepted original decoder report after
the reconstructed input fault. Invalid verifier records contribute zero. -/
noncomputable def reconstructedDecoderBellWeight {Ref : Type*} [Fintype Ref] (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel) : ℝ :=
  if decodeBellPairs v 11 π p r raw = some b then
    nativePlainMass (readAttackedBellPairBank v 11 (fun j => (decoder j).1) (fun j => (decoder j).2)
      (bellPairBankDataFault v 11 (decoderMeasuredControlPads i syn) (encodeBellPairs v 11 π p r ψ)) raw)
  else 0

theorem reconstructedDecoderBellWeight_le_one {Ref : Type*} [Fintype Ref] (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel)
    (h : (∑ a : Fin 11 → BellRecord v, nativePlainMass (encodeBellPairs v 11 π p r ψ a)) ≤ 1) :
    reconstructedDecoderBellWeight v i π syn decoder p r ψ raw b ≤ 1 := by
  unfold reconstructedDecoderBellWeight
  split
  · let F (a : Fin 11 → BellRecord v) := nativePlainMass (readAttackedBellPairBank v 11
      (fun j => (decoder j).1) (fun j => (decoder j).2)
      (bellPairBankDataFault v 11 (decoderMeasuredControlPads i syn) (encodeBellPairs v 11 π p r ψ)) a)
    change F raw ≤ 1
    have hNonneg (a : Fin 11 → BellRecord v) : 0 ≤ F a := Finset.sum_nonneg (fun x _ => sq_nonneg _)
    have hRow : F raw ≤ ∑ a, F a :=
      Finset.single_le_sum (fun a _ => hNonneg a) (Finset.mem_univ raw)
    exact hRow.trans ((reconstructedDecoderBell_totalWeight v i π syn decoder p r ψ).le.trans h)
  · norm_num

theorem reconstructedDecoderBellWeight_trap_zero {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (useTape : Tape v) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel) (j : Fin 11 × Fin 2)
    (hTrap : ¬ (oneBadReadSupport v split i useTape syn decoder (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := i) (.inr j)).unchecked) :
    reconstructedDecoderBellWeight v i π syn decoder p r ψ raw b = 0 := by
  unfold reconstructedDecoderBellWeight
  split
  next ha =>
    rw [reconstructedDecoderBell_checkedTrap_zero v split i π useTape syn decoder p r ψ raw b j ha hTrap]
    simp [nativePlainMass]
  next => rfl

end QSampVerif.TriorthogonalCCZ
