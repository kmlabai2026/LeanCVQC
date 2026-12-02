import Theorems.Lem_QSampVerif_TrapCodeLowWeightParallelBell

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- Independent physical Pauli mask coordinates for all packets consumed by a Bell layer. -/
abbrev BellPads (v n : ℕ) := Fin n → (Report v × Report v) × (Report v × Report v)

def bellPads (v n : ℕ) : BellPads v n ≃ (Fin n → Pad (Positions v) × Pad (Positions v)) :=
  Equiv.piCongrRight fun _ => (padComponents (Positions v)).prodCongr (padComponents (Positions v))

private def rawRekey {v : ℕ} (a b : BellRecord v) :
    Equiv.Perm (Pad (Positions v) × Pad (Positions v)) :=
  bellRekeyEquiv ⟨0, a.1 + b.1⟩ ⟨a.2 + b.2, 0⟩

private theorem rawRekey_update {v : ℕ} (a b : BellRecord v) (p q : Pad (Positions v)) :
    let k := rawRekey a b (p,q)
    cnotPadUpdate k.1 k.2 =
      (⟨(cnotPadUpdate p q).1.x, (cnotPadUpdate p q).1.z + (a.1 + b.1)⟩,
       ⟨(cnotPadUpdate p q).2.x + (a.2 + b.2), (cnotPadUpdate p q).2.z⟩) := by
  change (cnotPadEquiv _) ((cnotPadEquiv _).symm _) = _
  exact Equiv.apply_symm_apply _ _

private theorem raw_swap_add {ι : Type*} (a b k : BinaryWord ι) : a + (k + (a + b)) = b + k := by
  have ha : a + a = 0 := funext fun i => (show ∀ x : ZMod 2, x + x = 0 by decide) (a i)
  calc
    _ = (a + a) + (b + k) := by abel
    _ = _ := by rw [ha, zero_add]

private theorem rawRekey_decode {v : ℕ} (π : Equiv.Perm (Positions v))
    (a b : BellRecord v) (p q : Pad (Positions v)) :
    let k := rawRekey a b (p,q)
    decodeBell v π k.1 k.2 a = decodeBell v π p q b := by
  dsimp only
  unfold decodeBell decodeRawX decodeRawZ rawXIndex rawZIndex
  rw [rawRekey_update]
  simp only [raw_swap_add]
  have h (x : Report v) :
      Fintype.decidablePiFintype (plusPart x) 0 =
        Classical.propDecidable (plusPart x = 0) := Subsingleton.elim _ _
  rw [h]

private theorem sign_norm' (x : ZMod 2) : ‖sign x‖ = 1 := by
  unfold sign
  split <;> simp

private theorem bellScale_norm_independent (v : ℕ) (p q p' q' : Pad (Positions v))
    (a b : BellRecord v) : ‖bellScale v p q a‖ = ‖bellScale v p' q' b‖ := by
  simp only [bellScale, xBranchScale, zBranchScale, norm_mul, sign_norm', one_mul]

/-- Coordinate of the raw/decoded accepted outcome before a residual can read the raw
record. This finite average leaves every surviving key and reference register fixed. -/
noncomputable def honestRawBellDensity {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) (r s : Ref) : ℂ :=
  (Fintype.card (BellPads v n) : ℂ)⁻¹ * ∑ C : BellPads v n,
    let K := bellPads v n C
    let p i := (K i).1
    let q i := (K i).2
    let H := measureRawPairs v n (encodeBellPairs v n π p q ψ) raw
    if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0

private theorem rawBellDensity_branch {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v)
    (b : Fin n → BellLabel) (r s : Ref) :
    (let H := measureRawPairs v n (encodeBellPairs v n π p q ψ) raw
     if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0) =
    if decodeBellPairs v n π p q raw = some b then
      (↑(∏ i, ‖bellScale v (p i) (q i) (raw i)‖ ^ 2) : ℂ) *
        (logicalBellPairs n ψ b r * star (logicalBellPairs n ψ b s)) else 0 := by
  dsimp only
  split
  · rename_i h
    rw [parallelEncryptedBell_branch v n π p q ψ raw b h r,
      parallelEncryptedBell_branch v n π p q ψ raw b h s, star_mul]
    rw [show ∀ (a b c : ℂ), a * b * (star c * star a) = (a * star a) * (b * star c) by
      intros; ring]
    have hS := Complex.mul_conj (∏ i, bellScale v (p i) (q i) (raw i))
    rw [← Complex.star_def] at hS
    rw [hS, Complex.normSq_eq_norm_sq, norm_prod, Finset.prod_pow]
  · rfl

private theorem honestRawBellDensity_constant {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (a d : Fin n → BellRecord v) (b : Fin n → BellLabel) (r s : Ref) :
    honestRawBellDensity v n π ψ a b r s = honestRawBellDensity v n π ψ d b r s := by
  let K := bellPads v n
  let R : Equiv.Perm (Fin n → Pad (Positions v) × Pad (Positions v)) :=
    Equiv.piCongrRight (fun i => rawRekey (a i) (d i))
  let E := K.trans (R.trans K.symm)
  have hk (C : BellPads v n) (i : Fin n) :
      K (E C) i = rawRekey (a i) (d i) (K C i) := by
    simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  let F (raw : Fin n → BellRecord v) (C : BellPads v n) :=
    let p i := (K C i).1
    let q i := (K C i).2
    let H := measureRawPairs v n (encodeBellPairs v n π p q ψ) raw
    if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0
  change _ * (∑ C, F a C) = _ * (∑ C, F d C)
  rw [← Equiv.sum_comp E (F a)]
  apply congrArg ((Fintype.card (BellPads v n) : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro C _
  simp only [F, rawBellDensity_branch]
  have he :
      decodeBellPairs v n π (fun i => (K (E C) i).1) (fun i => (K (E C) i).2) a = some b ↔
      decodeBellPairs v n π (fun i => (K C i).1) (fun i => (K C i).2) d = some b := by
    simp only [decodeBellPairs_eq_some, hk]
    refine forall_congr' fun i => ?_
    rcases h : K C i with ⟨p,q⟩
    rw [rawRekey_decode]
  refine if_congr he ?_ rfl
  apply congrArg (fun z : ℝ => (z : ℂ) * (logicalBellPairs n ψ b r * star (logicalBellPairs n ψ b s)))
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (· ^ 2)
    (bellScale_norm_independent v _ _ ((K C i).1) ((K C i).2) (a i) (d i))

private theorem sum_honestRawBellDensity {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (b : Fin n → BellLabel) (r s : Ref) :
    (∑ raw : Fin n → BellRecord v, honestRawBellDensity v n π ψ raw b r s) =
      logicalBellPairs n ψ b r * star (logicalBellPairs n ψ b s) := by
  unfold honestRawBellDensity
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h (C : BellPads v n) :
      (let K := bellPads v n C
       let p i := (K i).1
       let q i := (K i).2
       ∑ raw : Fin n → BellRecord v, let H := measureRawPairs v n (encodeBellPairs v n π p q ψ) raw
         if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0) =
      logicalBellPairs n ψ b r * star (logicalBellPairs n ψ b s) := by
    dsimp only
    let p i := (bellPads v n C i).1
    let q i := (bellPads v n C i).2
    let D := decodeBellPairs v n π p q
    let A := measureRawPairs v n (encodeBellPairs v n π p q ψ)
    have hc := reportDensity_parallelEncryptedBell v n π p q ψ b r s
    unfold reportDensity at hc
    rw [Finset.sum_filter] at hc
    refine Eq.trans ?_ hc
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : decodeBellPairs v n π p q a = some b
    · rw [if_pos ha, if_pos ha]
    · rw [if_neg ha, if_neg ha]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (BellPads v n) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- A constant raw-record marginal divides its total density equally among the records. -/
theorem uniformRawDensity {Raw : Type*} [Fintype Raw] (F : Raw → ℂ) (a : Raw)
    (h : ∀ b, F b = F a) : F a = (Fintype.card Raw : ℂ)⁻¹ * ∑ b, F b := by
  rw [Finset.sum_congr rfl (fun b _ => h b), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCard : 0 < Fintype.card Raw := Fintype.card_pos_iff.mpr ⟨a⟩
  have hc : (Fintype.card Raw : ℂ) ≠ 0 := by
    exact_mod_cast hCard.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- After averaging the consumed one-time pads, the original public raw records are
uniform jointly and independent of the decoded record, endpoint keys and reference.
The decoded outcome still has its exact ideal quantum density. -/
theorem honestRawBellDensity_uniform {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) (r s : Ref) :
    honestRawBellDensity v n π ψ raw b r s =
      (Fintype.card (Fin n → BellRecord v) : ℂ)⁻¹ *
        (logicalBellPairs n ψ b r * star (logicalBellPairs n ψ b s)) := by
  rw [← sum_honestRawBellDensity v n π ψ b r s]
  exact uniformRawDensity _ raw (fun a => honestRawBellDensity_constant v n π ψ a raw b r s)

end QSampVerif.TrapCode
