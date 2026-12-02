import Theorems.Lem_QSampVerif_EncryptedBellComposition

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

abbrev BellRecord (v : ℕ) := Report v × Report v
abbrev BellLabel := Bool × Bool

/-- Independent encoding of all input pairs, retaining arbitrary entanglement across them. -/
noncomputable def encodeBellPairs {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (words : Fin n → BellRecord v) (r : Ref) : ℂ :=
  ∑ labels : Fin n → BellLabel,
    (∏ i, encodedPairKernel v π (p i) (q i) (words i).1 (words i).2 (labels i)) * ψ labels r

private noncomputable def xCoefficient {v : ℕ} (a b : Report v) : ℂ :=
  plusTrapScale (Positions v) * sign (a ⬝ᵥ b)

/-- Multiple parallel transversal CNOTs followed by separate physical X/Z measurements. -/
noncomputable def measureRawPairs {Ref : Type*} (v n : ℕ)
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) : ℂ :=
  ∑ a : Fin n → Report v,
    (∏ i, xCoefficient (raw i).1 (a i)) *
      ψ (fun i => (a i, (raw i).2 + a i)) r

private noncomputable def rawBellKernel (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : BellRecord v) (label : BellLabel) : ℂ :=
  ∑ a : Report v, xCoefficient raw.1 a *
    encodedPairKernel v π p q a (raw.2 + a) label

private theorem measureRawPairs_encodeBellPairs {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    measureRawPairs v n (encodeBellPairs v n π p q ψ) raw r =
      ∑ labels : Fin n → BellLabel,
        (∏ i, rawBellKernel v π (p i) (q i) (raw i) (labels i)) * ψ labels r := by
  unfold measureRawPairs encodeBellPairs rawBellKernel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, mul_assoc]

private noncomputable def bellBasis (l k : BellLabel) (_ : Unit) : ℂ :=
  if k = l then 1 else 0

/-- The logical kernel for CNOT followed by X/Z measurement. -/
noncomputable def logicalBellKernel (report label : BellLabel) : ℂ :=
  if label.2 = xor label.1 report.2 then hadamard report.1 label.1 else 0

private theorem logicalBell_basis (report label : BellLabel) :
    logicalBell (bellBasis label) report () = logicalBellKernel report label := by
  rcases report with ⟨x, z⟩
  rcases label with ⟨a, b⟩
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [logicalBell, bellBasis, logicalBellKernel]

private theorem rawBellKernel_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : BellRecord v) (label : BellLabel) :
    rawBellKernel v π p q raw label =
      match decodeBell v π p q raw with
      | none => 0
      | some b => bellScale v p q raw * logicalBellKernel b label := by
  have h := encryptedBell_branch v π p q (bellBasis label) raw ()
  have hEnc (a b : Report v) :
      encodedPair v π p q (bellBasis label) a b () =
        encodedPairKernel v π p q a b label := by
    rw [encodedPair_as_kernel]
    simp only [bellBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hRaw : encryptedBell v π p q (bellBasis label) raw () =
      rawBellKernel v π p q raw label := by
    change measureRawPair (encodedPair v π p q (bellBasis label)) raw () = _
    unfold measureRawPair rawBellKernel
    simp only [fourier, hEnc, xCoefficient, Finset.mul_sum, mul_assoc]
  rw [hRaw] at h
  cases hd : decodeBell v π p q raw <;> simpa [hd, logicalBell_basis, bellScale] using h

/-- Store all logical measurement outcomes only if every physical Bell report is accepted. -/
noncomputable def decodeBellPairs (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) :
    Option (Fin n → BellLabel) :=
  if h : ∀ i, (decodeBell v π (p i) (q i) (raw i)).isSome then
    some (fun i => (decodeBell v π (p i) (q i) (raw i)).get (h i)) else none

theorem decodeBellPairs_eq_some (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) :
    decodeBellPairs v n π p q raw = some b ↔
      ∀ i, decodeBell v π (p i) (q i) (raw i) = some (b i) := by
  unfold decodeBellPairs
  by_cases h : ∀ i, (decodeBell v π (p i) (q i) (raw i)).isSome
  · rw [dif_pos h, Option.some.injEq, funext_iff]
    apply forall_congr'
    intro i
    exact ⟨fun hi => (Option.some_get (h i)).symm.trans (congrArg some hi),
      fun hi => Option.some.inj ((Option.some_get (h i)).trans hi)⟩
  · rw [dif_neg h]
    simp only [reduceCtorEq, false_iff]
    intro hb
    apply h
    intro i
    simp [hb i]

/-- Any malformed physical Bell report removes the entire branch for honest ciphertexts. -/
theorem measureRawPairs_reject_zero {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref)
    (h : decodeBellPairs v n π p q raw = none) :
    measureRawPairs v n (encodeBellPairs v n π p q ψ) raw r = 0 := by
  have hbad : ∃ i, decodeBell v π (p i) (q i) (raw i) = none := by
    by_contra! hv
    have hs (i : Fin n) : (decodeBell v π (p i) (q i) (raw i)).isSome := by
      cases hd : decodeBell v π (p i) (q i) (raw i) with
      | none => exact (hv i hd).elim
      | some bi => rfl
    unfold decodeBellPairs at h
    rw [dif_pos hs] at h
    cases h
  obtain ⟨i, hi⟩ := hbad
  rw [measureRawPairs_encodeBellPairs]
  apply Finset.sum_eq_zero
  intro b _
  have hz : rawBellKernel v π (p i) (q i) (raw i) (b i) = 0 := by
    rw [rawBellKernel_eq, hi]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]

/-- Ideal decoded multi-pair Bell branch, retaining every reference coordinate. -/
noncomputable def logicalBellPairs {Ref : Type*} (n : ℕ)
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (reports : Fin n → BellLabel) (r : Ref) : ℂ :=
  ∑ labels : Fin n → BellLabel,
    (∏ i, logicalBellKernel (reports i) (labels i)) * ψ labels r

/-- The exact amplitude on a retained raw and decoded table of Bell outcomes. -/
theorem parallelEncryptedBell_branch {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v)
    (b : Fin n → BellLabel) (h : decodeBellPairs v n π p q raw = some b) (r : Ref) :
    measureRawPairs v n (encodeBellPairs v n π p q ψ) raw r =
      (∏ i, bellScale v (p i) (q i) (raw i)) * logicalBellPairs n ψ b r := by
  have hi := (decodeBellPairs_eq_some v n π p q raw b).1 h
  simp only [measureRawPairs_encodeBellPairs, rawBellKernel_eq, hi, logicalBellPairs,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

/-- Accepted physical reports for a fixed logical Bell label have total
squared scalar weight one, with every original pad held fixed. -/
theorem reportWeight_parallelBellScale (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (b : Fin n → BellLabel) :
    reportWeight (decodeBellPairs v n π p q)
        (fun raw : Fin n → BellRecord v => ∏ i, bellScale v (p i) (q i) (raw i)) b = 1 := by
  let D := decodeBellPairs v n π p q
  let S (raw : Fin n → BellRecord v) := ∏ i, bellScale v (p i) (q i) (raw i)
  change reportWeight D S b = 1
  rw [reportWeight_eq_sum_ite]
  have hi (raw : Fin n → BellRecord v) :
      (if D raw = some b then ‖S raw‖ ^ 2 else 0) =
        ∏ i, if decodeBell v π (p i) (q i) (raw i) = some (b i) then
          ‖bellScale v (p i) (q i) (raw i)‖ ^ 2 else 0 := by
    by_cases h : D raw = some b
    · have hb := (decodeBellPairs_eq_some v n π p q raw b).1 h
      simp only [h, hb, if_true, S, norm_prod, Finset.prod_pow]
    · have hn : ∃ i, decodeBell v π (p i) (q i) (raw i) ≠ some (b i) := by
        simpa only [D, decodeBellPairs_eq_some, not_forall] using h
      obtain ⟨i, hi⟩ := hn
      rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
  simp only [hi]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : BellRecord v) =>
    if decodeBell v π (p i) (q i) a = some (b i) then
      ‖bellScale v (p i) (q i) a‖ ^ 2 else 0)]
  have hOne (i : Fin n) :
      (∑ a : BellRecord v, if decodeBell v π (p i) (q i) a = some (b i) then
        ‖bellScale v (p i) (q i) a‖ ^ 2 else 0) = 1 := by
    rw [← reportWeight_eq_sum_ite (decodeBell v π (p i) (q i)) (bellScale v (p i) (q i)) (b i)]
    exact reportWeight_bellScale v π (p i) (q i) (b i)
  simp only [hOne, Finset.prod_const_one]

/-- Exact retained density for parallel physical consumption of arbitrarily many entangled
encrypted pairs, including each upper and lower track of a garden-hose layer. -/
theorem reportDensity_parallelEncryptedBell {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (b : Fin n → BellLabel) (r s : Ref) :
    reportDensity (decodeBellPairs v n π p q)
      (measureRawPairs v n (encodeBellPairs v n π p q ψ)) b r s =
      logicalBellPairs n ψ b r * star (logicalBellPairs n ψ b s) := by
  let D := decodeBellPairs v n π p q
  let A := measureRawPairs v n (encodeBellPairs v n π p q ψ)
  let S (raw : Fin n → BellRecord v) := ∏ i, bellScale v (p i) (q i) (raw i)
  have hw : reportWeight D S b = 1 := reportWeight_parallelBellScale v n π p q b
  exact reportDensity_of_scalars D A S (logicalBellPairs n ψ) b
    (fun raw h t => parallelEncryptedBell_branch v n π p q ψ raw b h t) hw r s

end QSampVerif.TrapCode
