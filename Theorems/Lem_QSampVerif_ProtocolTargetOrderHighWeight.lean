import Theorems.Lem_QSampVerif_ProtocolTargetOrderTape
import Theorems.Lem_QSampVerif_ProtocolTargetFirstHighPacket

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8900
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript RealCompilerLayout
open scoped Classical

private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The first high target packet is charged once after summing the
original private target gadget orders. Strict trajectories can affect the
physical selectors, and their weights may depend on every private order. -/
theorem targetCCZOrderSelectors_firstHigh_le_mean {n v : ℕ} {D : Type*} [Fintype D]
    (lam : ℕ) (C : TargetCircuit) (step : ℕ → RoundStep n)
    (decoded : D → Fin (compiledTargetWord lam C).length → UseDecodedRecord)
    (mass : Orders lam C → NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → ℝ)
    (weight : Orders lam C → Equiv.Perm (Positions v) →
      NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → D → ℝ)
    (hMass : ∀ s q, 0 ≤ mass s q)
    (hPlain : ∀ s π q, (∑ d, weight ((targetCCZOrderSelectorsEquiv lam C (decoded d)).symm s) π q d) ≤ 1)
    (hTrap : ∀ o π q d r, targetNativeHistoryFirstHigh v lam C step q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → weight o π q d = 0)
    (B : ℝ) (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ * (∑ s, ∑ q, mass s q) ≤ B) :
    let firstHigh := targetNativeHistoryFirstHigh v lam C step
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ q : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
          if (firstHigh q).isSome then ∑ d, mass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) q * weight o π q d
          else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * B := by
  intro firstHigh
  let Hist := NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length
  let check (q : Hist) (π : Equiv.Perm (Positions v)) : Prop :=
    ∃ r, firstHigh q = some r ∧ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked
  let checkedMass (s : Orders lam C) (π : Equiv.Perm (Positions v)) (q : Hist) :=
    if check q π then mass s q else 0
  have hPoint (o : Orders lam C) (π : Equiv.Perm (Positions v)) (q : Hist) :
      (if (firstHigh q).isSome then ∑ d, mass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) q * weight o π q d
          else 0) = ∑ d, checkedMass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) π q * weight o π q d := by
    cases hr : firstHigh q with
    | none =>
      have hNo : ¬ check q π := by simp [check,hr]
      simp [checkedMass,hNo]
    | some r =>
      by_cases hPass : r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked
      · have hp : check q π := ⟨r,hr,hPass⟩
        simp [checkedMass,hp]
      · have hp : ¬ check q π := by simp [check,hr,hPass]
        have hz : ∀ d, weight o π q d = 0 := fun d => hTrap o π q d r hr hPass
        simp [hz]
  simp only [hPoint]
  let P := Equiv.Perm (Positions v)
  let S := Orders lam C
  let δ := (2 / 3 : ℝ) ^ (3^v)
  let c := (Fintype.card P : ℝ)
  let checkSum (s : S) (h : P × Hist) := checkedMass s h.1 h.2
  let W (o : S) (h : P × Hist) (d : D) := weight o h.1 h.2 d
  have hCheckedNonneg (s : S) (π : P) (q : Hist) : 0 ≤ checkedMass s π q :=
    by unfold checkedMass; split <;> first | exact hMass s q | exact le_rfl
  have hc : 0 < c := by
    change 0 < (Fintype.card P : ℝ)
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty P from ⟨Equiv.refl _⟩))
  have hOne (s : S) : c⁻¹ * (∑ π : P,
      ∑ q : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
        checkedMass s π q) ≤ δ * ∑ q, mass s q := by
    have hLocal := nativePacketFirstHigh_mass_le firstHigh (fun q π => checkedMass s π q) (mass s)
      (hMass s) (fun q π => by unfold checkedMass; split <;> first | exact le_rfl | exact hMass s q)
      (fun q π r hr hHit => by
        unfold checkedMass
        have hNo : ¬ check q π := by simp [check,hr,hHit]
        rw [if_neg hNo])
    have hRemove (π : P) (q : Hist) : (if (firstHigh q).isSome then checkedMass s π q else 0) = checkedMass s π q := by
      cases hr : firstHigh q with
      | none => simp [hr,checkedMass,check]
      | some _ => rfl
    simp only [hRemove] at hLocal
    exact hLocal
  have hBound (s : S) : (∑ h : P × NativePacketPauliHistory (targetReadPadWidth v lam C) step
      (targetReadRounds lam C).length, checkSum s h) ≤ c * (δ * ∑ q, mass s q) := by
    rw [Fintype.sum_prod_type]
    exact (inv_mul_le_iff₀ hc).mp (hOne s)
  have hMean : (Fintype.card S : ℝ)⁻¹ * (∑ s : S, ∑ h : P × NativePacketPauliHistory
      (targetReadPadWidth v lam C) step (targetReadRounds lam C).length, checkSum s h) ≤ c * (δ * B) := by
    calc
      _ ≤ (Fintype.card S : ℝ)⁻¹ * (∑ s : S, c * (δ * ∑ q, mass s q)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hBound s) (by positivity)
      _ = c * (δ * ((Fintype.card S : ℝ)⁻¹ * (∑ s : S, ∑ q, mass s q))) := by
        simp only [← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget (by positivity)) hc.le
  have hTotal := targetCCZOrderSelectors_reference_le_mean (H := P × NativePacketPauliHistory
    (targetReadPadWidth v lam C) step (targetReadRounds lam C).length) lam C decoded checkSum W
    (fun s h => hCheckedNonneg s h.1 h.2) (fun s h => hPlain s h.1 h.2) (c * (δ * B)) hMean
  change c⁻¹ * ((Fintype.card S : ℝ)⁻¹ * ∑ o : S, ∑ π : P,
    ∑ q : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length, ∑ d,
    checkedMass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) π q * weight o π q d) ≤ δ * B
  simp only [W,checkSum,Fintype.sum_prod_type] at hTotal
  exact (inv_mul_le_iff₀ hc).mpr hTotal

theorem targetCCZOrderSelectors_firstHigh_le {n v : ℕ} {D : Type*} [Fintype D]
    (lam : ℕ) (C : TargetCircuit) (step : ℕ → RoundStep n)
    (decoded : D → Fin (compiledTargetWord lam C).length → UseDecodedRecord)
    (mass : Orders lam C → NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → ℝ)
    (weight : Orders lam C → Equiv.Perm (Positions v) →
      NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → D → ℝ)
    (hMass : ∀ s q, 0 ≤ mass s q)
    (hPlain : ∀ s π q, (∑ d, weight ((targetCCZOrderSelectorsEquiv lam C (decoded d)).symm s) π q d) ≤ 1)
    (hTrap : ∀ o π q d r, targetNativeHistoryFirstHigh v lam C step q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → weight o π q d = 0)
    (B : ℝ) (hBudget : ∀ s, ∑ q, mass s q ≤ B) :
    let firstHigh := targetNativeHistoryFirstHigh v lam C step
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ q : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
          if (firstHigh q).isSome then ∑ d, mass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) q * weight o π q d
          else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * B :=
  targetCCZOrderSelectors_firstHigh_le_mean lam C step decoded mass weight hMass hPlain hTrap B
    (targetCCZPhysicalSelectorMean_le _ B hBudget)

end QSampVerif
