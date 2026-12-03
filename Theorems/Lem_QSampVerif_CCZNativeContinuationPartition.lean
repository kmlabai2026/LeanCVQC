import Theorems.Lem_QSampVerif_CCZNativeFaultHistory
import Theorems.Lem_QSampVerif_NativeFactorizableAcceptance

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev Tape (v : ℕ) :=
  ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The original packet order of the fourteen uses, with each controlled
invocation's first Bell layer preceding its second layer. -/
noncomputable def nativeUsePacketOrder (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    Fin (14 * 59) ≃ Fin 14 × UseReadSlot :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (cczUseReadEquiv split))

/-- Select the Pauli flip support of the original chronological read. This
depends only on the outer native Fourier history and the public layout. -/
noncomputable def nativeUsePacketSupport (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : Tape v) (j : Fin (14 * 59)) : Finset (Positions v) :=
  let (i,s) := nativeUsePacketOrder split j
  s.basis.flipSupport (nativeUseLayerFaultAt v q i s)

/-- The earliest original high-weight packet, independent of the secret
permutation, original pad values, and inner compatible report. -/
noncomputable def nativeUseFirstHighPacket (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : Tape v) : Option (Fin (14 * 59)) :=
  let S := Finset.univ.filter fun j => 3 ^ v ≤ (nativeUsePacketSupport v split q j).card
  if h : S.Nonempty then some (S.min' h) else none

theorem nativeUseFirstHighPacket_some (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : Tape v) (j : Fin (14*59))
    (h : nativeUseFirstHighPacket v split q = some j) :
    3 ^ v ≤ (nativeUsePacketSupport v split q j).card ∧
      ∀ k < j, (nativeUsePacketSupport v split q k).card < 3 ^ v := by
  let S := Finset.univ.filter fun k => 3 ^ v ≤ (nativeUsePacketSupport v split q k).card
  change (if h : S.Nonempty then some (S.min' h) else none) = some j at h
  split at h
  next hS =>
    obtain rfl := Option.some.inj h
    constructor
    · exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    · intro k hk
      apply Nat.lt_of_not_ge
      intro high
      have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, high⟩
      exact (not_le_of_gt hk) (Finset.min'_le S k hmem)
  next => cases h

/-- The clean history class agrees with the existing packetwise low-weight
predicate on every native Fourier group. -/
theorem nativeUseFirstHighPacket_none (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (q : Tape v) :
    nativeUseFirstHighPacket v split q = none ↔
      ∀ k : Fin (14*10), nativeUseGroupLowWeight v (nativeUseLayerGroup k) (q k) := by
  rw [nativeUseLayerLowWeight_iff_original]
  have hOrder :
      (∀ j, (nativeUsePacketSupport v split q j).card < 3 ^ v) ↔
        ∀ (i : Fin 14) (s : UseReadSlot),
          (s.basis.flipSupport (nativeUseLayerFaultAt v q i s)).card < 3 ^ v := by
    constructor
    · intro h i s
      obtain ⟨j,hj⟩ := (nativeUsePacketOrder split).surjective (i,s)
      simpa only [nativeUsePacketSupport,hj] using h j
    · intro h j
      exact h _ _
  rw [← hOrder]
  let S := Finset.univ.filter fun j => 3 ^ v ≤ (nativeUsePacketSupport v split q j).card
  change (if h : S.Nonempty then some (S.min' h) else none) = none ↔ _
  split
  next h =>
    constructor
    · intro hEq
      cases hEq
    · intro all
      obtain ⟨j,hj⟩ := h
      exact False.elim ((not_le_of_gt (all j)) (Finset.mem_filter.mp hj).2)
  next h =>
    constructor
    · intro _ j
      apply Nat.lt_of_not_ge
      intro high
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, high⟩⟩
    · intro _
      rfl

/-- Preparation failures have priority. On a sound preparation, the native
continuation is charged to its earliest high-weight physical read, if any. -/
noncomputable def nativeUseContinuationBucket {J : ℕ} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : Tape v) (prep : Option (Fin J)) : Option (Fin J ⊕ Fin (14 * 59)) :=
  match prep with
  | some j => some (.inl j)
  | none => (nativeUseFirstHighPacket v split q).map Sum.inr

theorem nativeUseContinuationBucket_none {J : ℕ} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : Tape v) (prep : Option (Fin J)) :
    nativeUseContinuationBucket v split q prep = none ↔
      prep = none ∧ ∀ k : Fin (14*10), nativeUseGroupLowWeight v (nativeUseLayerGroup k) (q k) := by
  cases prep with
  | some _ => simp [nativeUseContinuationBucket]
  | none =>
    simp only [nativeUseContinuationBucket, Option.map_eq_none_iff, true_and]
    exact nativeUseFirstHighPacket_none v split q

private theorem mass_split_by_bucket {J : ℕ} (tag : Option (Fin J ⊕ Fin (14*59))) (mass : ℝ) :
    mass = (if tag = none then mass else 0) +
      (∑ j : Fin J, if tag = some (.inl j) then mass else 0) +
      (∑ j : Fin (14*59), if tag = some (.inr j) then mass else 0) := by
  rcases tag with _ | (j | j) <;> simp

/-- The native complete-history sum splits into exactly the three terms
consumed by the centered acceptance bound, with no multiplicity. -/
theorem nativeUseContinuation_sum_partition {J : ℕ} {R O : Type*} [Fintype R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (q : R → Tape v) (prep : R → Option (Fin J))
    (mass : R → O → ℝ) (o : O) :
    let bucket r := nativeUseContinuationBucket v split (q r) (prep r)
    (∑ r, mass r o) =
      (∑ r, if bucket r = none then mass r o else 0) +
      (∑ j : Fin J, ∑ r, if bucket r = some (.inl j) then mass r o else 0) +
      (∑ j : Fin (14*59), ∑ r, if bucket r = some (.inr j) then mass r o else 0) := by
  dsimp only
  rw [Finset.sum_comm (f := fun j r =>
    if nativeUseContinuationBucket v split (q r) (prep r) = some (.inl j) then mass r o else 0)]
  rw [Finset.sum_comm (f := fun (j : Fin (14*59)) r =>
    if nativeUseContinuationBucket v split (q r) (prep r) = some (.inr j) then mass r o else 0)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact mass_split_by_bucket _ _

/-- The set of unchecked coordinates of this literal original packet. -/
noncomputable def nativeUsePacketUnchecked (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (j : Fin (14*59)) : Finset (Positions v) :=
  (nativeUsePacketOrder split j).2.basis.unchecked

private theorem nativeUsePacketUnchecked_card (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (j : Fin (14*59)) : (nativeUsePacketUnchecked v split j).card = 2 * 7 ^ v := by
  let basis := (nativeUsePacketOrder split j).2.basis
  change (basis.unchecked : Finset (Positions v)).card = _
  simp [MeasurementBasis.unchecked, Finset.card_erase_of_mem (Finset.mem_univ basis.trapSlot)]

/-- A prefix budget uniformly controlled before the secret permutation
charges the entire physical continuation to the first high packet. The
reference and remaining accepted effects can depend on the previous raw
transcript, and they are carried in `weight` and its pointwise bound. -/
theorem nativeUseContinuation_firstHigh_mass_le {J : ℕ} {R O : Type*} [Fintype R] [Fintype O]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (q : R → Tape v) (prep : R → Option (Fin J))
    (μ : ℝ) (prefixMass : Fin (14*59) → R → ℝ) (hNonneg : ∀ j r, 0 ≤ prefixMass j r)
    (hPrefix : ∀ j, ∑ r, prefixMass j r ≤ μ)
    (weight : R → Equiv.Perm (Positions v) → O → ℝ)
    (hCut : ∀ j r π, nativeUseContinuationBucket v split (q r) (prep r) = some (.inr j) →
      (∑ o, weight r π o) ≤
        if (nativeUsePacketSupport v split (q r) j).map π.symm.toEmbedding ⊆
          nativeUsePacketUnchecked v split j then prefixMass j r else 0) :
    let bucket r := nativeUseContinuationBucket v split (q r) (prep r)
    (∑ j : Fin (14*59), ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some (.inr j) then weight r π o else 0) ≤
        (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  dsimp only
  let ε := (2 / 3 : ℝ) ^ (3 ^ v)
  have hε : 0 ≤ ε := by unfold ε; positivity
  let bucket r := nativeUseContinuationBucket v split (q r) (prep r)
  have one (j : Fin (14*59)) (r : R) :
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        (∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some (.inr j) then weight r π o else 0) ≤
          prefixMass j r * ε := by
    by_cases hb : bucket r = some (.inr j)
    · simp only [hb, if_true]
      have hHigh : nativeUseFirstHighPacket v split (q r) = some j := by
        cases hp : prep r with
        | some p => simp [bucket, nativeUseContinuationBucket, hp] at hb
        | none =>
          change nativeUseContinuationBucket v split (q r) (prep r) = some (.inr j) at hb
          rw [hp] at hb
          simpa [nativeUseContinuationBucket] using hb
      have hw := (nativeUseFirstHighPacket_some v split (q r) j hHigh).1
      rw [← Equiv.sum_comp (Equiv.symmEquiv (Positions v) (Positions v))]
      apply highWeightMeasurement_mass_le (7 ^ v) (3 ^ v) (by simp)
        (nativeUsePacketSupport v split (q r) j) (nativeUsePacketUnchecked v split j)
        hw (nativeUsePacketUnchecked_card v split j) (prefixMass j r) (hNonneg j r)
      intro π
      simpa only [Equiv.symmEquiv, Equiv.coe_fn_mk, Equiv.symm_symm] using hCut j r π.symm hb
    · simp only [hb, if_false, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (hNonneg _ _) hε
  calc
    _ ≤ ∑ _ : Fin (14*59), μ * ε := Finset.sum_le_sum fun j _ => by
      refine (Finset.sum_le_sum fun r _ => one j r).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hPrefix j) hε
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end QSampVerif.CCZInjection
