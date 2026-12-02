import Theorems.Lem_QSampVerif_HonestAuthenticatedSchedule

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

/-- Remove the retained pads and perform every original strict Z trap/code
check, keeping the logical output string only when they all pass. -/
noncomputable def decodeRegisterZ (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (raw : RegisterBasis v n) : Option (Qubits n) :=
  open Classical in
  let d i := decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i)
  if ∀ i, (d i).isSome then some (fun i => (d i).getD false) else none

theorem decodeRegisterZ_eq_some (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (raw : RegisterBasis v n) (b : Qubits n) :
    decodeRegisterZ v n π k raw = some b ↔
      ∀ i, decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i) = some (b i) := by
  classical
  let d i := decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i)
  unfold decodeRegisterZ
  change (if ∀ i, (d i).isSome then some (fun i => (d i).getD false) else none) = some b ↔ _
  by_cases h : ∀ i, (d i).isSome
  · rw [if_pos h]
    constructor
    · intro hb i
      have hi := congrFun (Option.some.inj hb) i
      have hh := h i
      change d i = some (b i)
      cases he : d i <;> simp [he] at hi hh ⊢
      assumption
    · intro hb
      congr 1
      funext i
      rw [show d i = some (b i) from hb i]
      rfl
  · rw [if_neg h]
    constructor
    · intro hn
      cases hn
    · intro hb
      exact (h (fun i => by rw [show d i = some (b i) from hb i]; rfl)).elim

private theorem cipherBasis_decodeZ (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (b : Bool) (raw : Report v) : cipherBasis v π k b raw =
      if decodeRawZ (strictDecZ (Steane.checks v)) π k raw = some b then zBranchScale v k raw else 0 := by
  unfold cipherBasis
  rw [decodeRawZ_branch]
  cases h : decodeRawZ (strictDecZ (Steane.checks v)) π k raw with
  | none => simp
  | some c => by_cases hc : c = b <;> simp [hc, zBranchScale, mul_assoc]

/-- Every rejected physical output has zero amplitude for an honest encoded
state. Every accepted physical output has its decoded logical amplitude with
the exact trap-code readout coefficient. -/
theorem encodeRegister_decodeZ_factor {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) (raw : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k ψ raw r =
      match decodeRegisterZ v n π k raw with
      | none => 0
      | some b => (∏ i, zBranchScale v (k i) (raw i)) * ψ b r := by
  classical
  let d i := decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i)
  have h (b : Qubits n) : (∏ i, cipherBasis v π (k i) (b i) (raw i)) =
      if decodeRegisterZ v n π k raw = some b then ∏ i, zBranchScale v (k i) (raw i) else 0 := by
    rw [if_congr (decodeRegisterZ_eq_some v n π k raw b) rfl rfl]
    by_cases hb : ∀ i, d i = some (b i)
    · rw [if_pos (show ∀ i, decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i) = some (b i) from hb)]
      simp only [cipherBasis_decodeZ, show ∀ i, decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i) =
        some (b i) from hb, if_true]
    · obtain ⟨j,hj⟩ := not_forall.mp hb
      rw [if_neg (show ¬∀ i, decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i) = some (b i) from hb)]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [cipherBasis_decodeZ, if_neg (show decodeRawZ (strictDecZ (Steane.checks v)) π (k j) (raw j) ≠ some (b j) from hj)]
  simp only [encodeRegister, h, ite_mul, zero_mul]
  cases hd : decodeRegisterZ v n π k raw <;> simp

/-- Sum over precisely the raw physical readouts yielding one logical string.
The result is its ideal Born mass for arbitrary authenticated and entangled input. -/
theorem encodeRegister_decodeZ_weight {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) (b : Qubits n) (r : Ref) :
    (∑ raw, if decodeRegisterZ v n π k raw = some b then ‖encodeRegister v n π k ψ raw r‖ ^ 2 else 0) =
      ‖ψ b r‖ ^ 2 := by
  classical
  let w i (x : Report v) := if decodeRawZ (strictDecZ (Steane.checks v)) π (k i) x = some (b i)
    then ‖zBranchScale v (k i) x‖ ^ 2 else 0
  have hOne (i : Fin n) : (∑ x, w i x) = 1 :=
    (reportWeight_eq_sum_ite _ _ _).symm.trans (zBranchScale_weight v π (k i) (b i))
  have h (raw : RegisterBasis v n) : (if decodeRegisterZ v n π k raw = some b then
      ‖encodeRegister v n π k ψ raw r‖ ^ 2 else 0) = (∏ i, w i (raw i)) * ‖ψ b r‖ ^ 2 := by
    by_cases hr : decodeRegisterZ v n π k raw = some b
    · have hi := (decodeRegisterZ_eq_some v n π k raw b).mp hr
      simp only [encodeRegister_decodeZ_factor, hr, norm_mul, mul_pow, norm_prod,
        ← Finset.prod_pow, w, hi, if_true]
    · obtain ⟨j,hj⟩ := not_forall.mp (mt (decodeRegisterZ_eq_some v n π k raw b).mpr hr)
      have hz : w j (raw j) = 0 := if_neg hj
      rw [if_neg hr, Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_mul]
  simp only [h, ← Finset.sum_mul]
  rw [← Fintype.prod_sum w]
  simp only [hOne, Finset.prod_const_one, one_mul]

/-- The physical schedule's decoded output mass after summing the selected
final readout branch and all original chronological reports. -/
noncomputable def HonestAuthenticatedSchedule.decodedMass {v n : ℕ} {Ref : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)}
    (P : HonestAuthenticatedSchedule v n Ref π gs) (k : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (b : Qubits n) (r : Ref) : ℝ :=
  open Classical in
  ∑ records, match P.runPhysical records k (encodeRegister v n π k ψ) with
    | none => 0
    | some out => ∑ raw, if decodeRegisterZ v n π out.1 raw = some b then ‖out.2 raw r‖ ^ 2 else 0

/-- A complete compiled logical schedule with the supplied literal gate
witnesses exactly reproduces logical output sampling. All checks are
accounted for by their original physical outcomes. -/
theorem HonestAuthenticatedSchedule.decodedMass_eq {v n : ℕ} {Ref : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)}
    (P : HonestAuthenticatedSchedule v n Ref π gs) (k : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (b : Qubits n) (r : Ref) :
    P.decodedMass k ψ b r = ‖(gs.foldl (fun φ g => logicalInstruction g φ) ψ) b r‖ ^ 2 := by
  classical
  unfold HonestAuthenticatedSchedule.decodedMass
  let target := gs.foldl (fun φ g => logicalInstruction g φ) ψ
  have h (record : InstructionRecords v gs) :
      (match P.runPhysical record k (encodeRegister v n π k ψ) with
      | none => 0
      | some out => ∑ raw, if decodeRegisterZ v n π out.1 raw = some b then ‖out.2 raw r‖ ^ 2 else 0) =
        acceptedTraceWeight (P.frameTrace record k) * ‖target b r‖ ^ 2 := by
    have he := P.runPhysical_factor record k ψ 1
    simp only [one_smul, one_mul] at he
    rw [he]
    cases hTrace : P.frameTrace record k with
    | none => simp [acceptedTraceWeight]
    | some out =>
      change (∑ raw, if decodeRegisterZ v n π out.1 raw = some b then
        ‖(out.2 • encodeRegister v n π out.1 target) raw r‖ ^ 2 else 0) = _
      have hScalar (raw : RegisterBasis v n) : (if decodeRegisterZ v n π out.1 raw = some b then
          ‖(out.2 • encodeRegister v n π out.1 target) raw r‖ ^ 2 else 0) =
          ‖out.2‖ ^ 2 * (if decodeRegisterZ v n π out.1 raw = some b then
            ‖encodeRegister v n π out.1 target raw r‖ ^ 2 else 0) := by
        split <;> simp [*, mul_pow]
      simp only [hScalar, ← Finset.mul_sum, encodeRegister_decodeZ_weight, acceptedTraceWeight]
  simp only [h, ← Finset.sum_mul, P.traceWeight_sum, one_mul]
  rfl

end QSampVerif.TrapCode
