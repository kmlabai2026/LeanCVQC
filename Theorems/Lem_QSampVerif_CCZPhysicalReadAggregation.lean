import Theorems.Lem_QSampVerif_CCZPhysicalBellReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Classical

private abbrev ReadWord (m : ℕ) := Fin m → ZMod 2
private abbrev ReadMasks (m : ℕ) := ReadWord m × ReadWord m

private theorem sum_guardedShiftPads {m : ℕ} {T : Type*} [AddCommMonoid T]
    (raw : Fin m → ZMod 2) (S : Finset (Fin m → ZMod 2)) (F : (Fin m → ZMod 2) → T) :
    (∑ k : (Fin m → ZMod 2) × (Fin m → ZMod 2),
      if raw + k.1 ∈ S then F (raw + k.1) else 0) =
      Fintype.card (Fin m → ZMod 2) • ∑ y ∈ S, F y := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum]
  apply congrArg (Fintype.card (Fin m → ZMod 2) • ·)
  let E := Equiv.addLeft raw
  change (∑ k : Fin m → ZMod 2, (fun y => if y ∈ S then F y else 0) (E k)) = _
  rw [Equiv.sum_comp E (fun y => if y ∈ S then F y else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext y
  simp

private theorem retainedReadBranch_conjugate {m : ℕ} {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (pre : Matrix ((Fin m → ZMod 2) × A) C ℂ) (R : Matrix B A ℂ)
    (y : Fin m → ZMod 2) (q : (Fin m → ZMod 2) × (Fin m → ZMod 2)) (ρ : Matrix C C ℂ) :
    let K := retainedDecodedPauliBranch (fun _ => R) y q * pre
    let J := measuredWordSlice (A := A) (y + q.1) * pre
    K * ρ * Kᴴ = R * (J * ρ * Jᴴ) * Rᴴ := by
  dsimp only
  let z := y + q.1
  let s := PauliBinary.sign (q.2 ⬝ᵥ z)
  have h : retainedDecodedPauliBranch (fun _ => R) y q = s • (R * measuredWordSlice z) := by
    ext b x
    change (if x.1 = z then PauliBinary.sign (q.2 ⬝ᵥ x.1) * R b x.2 else 0) =
      s * ∑ a : A, R b a * (if x.1 = z ∧ x.2 = a then 1 else 0)
    by_cases hx : x.1 = z
    · simp only [hx, s, if_true, true_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · simp only [hx, if_false, false_and, mul_zero, Finset.sum_const_zero]
  let J := measuredWordSlice (A := A) z * pre
  have hK : retainedDecodedPauliBranch (fun _ => R) y q * pre = s • (R * J) := by
    rw [h, Matrix.smul_mul]
    exact congrArg (s • ·) (Matrix.mul_assoc R (measuredWordSlice z) pre)
  change (retainedDecodedPauliBranch (fun _ => R) y q * pre) * ρ *
    (retainedDecodedPauliBranch (fun _ => R) y q * pre)ᴴ = R * (J * ρ * Jᴴ) * Rᴴ
  rw [hK]
  simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [mul_comm (star s), (show s * star s = 1 from bellPhase_unit _), one_smul]

/-- Collect an exact physical model of each retained Pauli history into the
whole measured twirl. The original keys and the fault labels may use any finite
coordinates bijective with the masks of the computational read word. -/
theorem acceptingTwirlRound_replayOriginalFaults {m : ℕ} {P Q A B C R : Type*}
    [Fintype P] [Fintype Q] [Fintype A] [DecidableEq A] [Fintype C]
    (E : P ≃ ReadMasks m) (H : Q ≃ ReadMasks m)
    (a : UseFreshRound C A B R m) (rawWord : ReadWord m) (Accept : P → Prop) [DecidablePred Accept]
    (ρ : Matrix C C ℂ) (G : P → Q → Matrix B B ℂ)
    (hGuard : ∀ p, Accept p ↔ rawWord + (E p).1 ∈ a.accept a.raw)
    (hG : ∀ p q,
      let K := retainedDecodedPauliBranch (fun _ => retainedPauliResidual a.attack (H q) a.raw)
        (rawWord + (E p).1) (H q) * a.prepare
      G p q = K * ρ * Kᴴ) :
    (∑ p, if Accept p then ∑ q, G p q else 0) =
      (Fintype.card (ReadWord m) : ℂ) • acceptingTwirlRound a.prepare a.attack a.accept a.raw ρ := by
  let S := a.accept a.raw
  let R₀ (q : ReadMasks m) := retainedPauliResidual a.attack q a.raw
  let F (q : ReadMasks m) (y : ReadWord m) :=
    let K := retainedDecodedPauliBranch (fun _ => R₀ q) y q * a.prepare
    K * ρ * Kᴴ
  have hEach (p : P) :
      (if Accept p then ∑ q, G p q else 0) =
      if rawWord + (E p).1 ∈ S then ∑ q, F q (rawWord + (E p).1) else 0 := by
    by_cases h : Accept p
    · rw [if_pos h, if_pos ((hGuard p).1 h)]
      have hSum : (∑ q, G p q) = ∑ q, F (H q) (rawWord + (E p).1) :=
        Finset.sum_congr rfl (fun q _ => hG p q)
      rw [hSum]
      exact Equiv.sum_comp H (fun q => F q (rawWord + (E p).1))
    · rw [if_neg h, if_neg (fun hs => h ((hGuard p).2 hs))]
  simp only [hEach]
  rw [Equiv.sum_comp E (fun p => if rawWord + p.1 ∈ S then ∑ q, F q (rawWord + p.1) else 0)]
  rw [sum_guardedShiftPads rawWord S (fun y => ∑ q, F q y), ← Nat.cast_smul_eq_nsmul ℂ]
  apply congrArg ((Fintype.card (ReadWord m) : ℂ) • ·)
  change (∑ y ∈ S, ∑ q, F q y) = acceptingTwirlRound a.prepare a.attack a.accept a.raw ρ
  rw [Finset.sum_comm, acceptingTwirlRound_sharedResidual]
  apply Finset.sum_congr rfl
  intro q _
  change (∑ y ∈ S, F q y) = R₀ q * (∑ y ∈ S,
    let J := measuredWordSlice (A := A) (y + q.1) * a.prepare
    J * ρ * Jᴴ) * (R₀ q)ᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  exact retainedReadBranch_conjugate a.prepare (R₀ q) y q ρ

end QSampVerif.CCZInjection
