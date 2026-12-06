import Theorems.Lem_QSampVerif_CCZNativeContinuationPartition
import Theorems.Lem_QSampVerif_CCZDecoderReduction

set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Tape (v : ℕ) :=
  ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The first-relevant-high classifier omits every packet of the designated
faulty invocation, then includes both endpoints of the eleven actual
decoder Hadamards. -/
abbrev OneBadRelevantRead (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

private noncomputable def regularReadEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ≃ {i : Fin 14 // i ≠ bad} × UseReadSlot :=
  ((nativeUsePacketOrder split).subtypeEquiv
    (q := fun p : Fin 14 × UseReadSlot => p.1 ≠ bad) (fun _ => Iff.rfl)).trans
    { toFun := fun p => (⟨p.1.1,p.2⟩,p.1.2)
      invFun := fun p => (⟨(p.1.1,p.2),p.1.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- There are 767 relevant injection packets and 22 effective decoder
packets in the one-flagged-bad branch. -/
theorem card_oneBadRelevantRead (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    Fintype.card (OneBadRelevantRead split bad) = 789 := by
  have hI : Fintype.card {i : Fin 14 // i = bad} = 1 := Fintype.card_unique
  have hRest : Fintype.card {i : Fin 14 // i ≠ bad} = 13 := by
    rw [Fintype.card_subtype_compl (fun i : Fin 14 => i = bad), hI,Fintype.card_fin]
  have hSlot : Fintype.card UseReadSlot = 59 :=
    (Fintype.card_congr (cczUseReadEquiv split)).symm.trans (Fintype.card_fin 59)
  rw [Fintype.card_sum,Fintype.card_congr (regularReadEquiv split bad)]
  simp only [Fintype.card_prod,hRest,hSlot,Fintype.card_fin]

private def rankedRead (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    OneBadRelevantRead split bad ↪ Fin (14*59+22) where
  toFun j := finSumFinEquiv (match j with
    | .inl k => .inl k.1
    | .inr t => .inr (finProdFinEquiv t))
  inj' := by
    intro a b h
    have hh := finSumFinEquiv.injective h
    cases a <;> cases b
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hh))
    · cases hh
    · cases hh
    · exact congrArg Sum.inr (finProdFinEquiv.injective (Sum.inr.inj hh))

private abbrev readOrder (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    LinearOrder (OneBadRelevantRead split bad) :=
  LinearOrder.lift' (rankedRead split bad) (rankedRead split bad).injective

/-- Each relevant read is tested in the actual physical X or Z basis. -/
noncomputable def oneBadReadBasis {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {bad : Fin 14} (j : OneBadRelevantRead split bad) :
    MeasurementBasis :=
  match j with
  | .inl k => (nativeUsePacketOrder split k.1).2.basis
  | .inr t => if t.2 = 0 then .x else .z

/-- The support driving the decoder trap check includes the reconstructed
Pauli propagated from the exceptional coordinate by the actual decoder.
The input syndrome is fixed in original ciphertext coordinates. -/
noncomputable def oneBadReadSupport (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) (j : OneBadRelevantRead split bad) :
    Finset (Positions v) :=
  match j with
  | .inl k => nativeUsePacketSupport v split q k.1
  | .inr t =>
    let e := decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder t.1
    if t.2 = 0 then MeasurementBasis.x.flipSupport e.1 else MeasurementBasis.z.flipSupport e.2

/-- The first relevant high-weight history entry, in the source's physical
order, ignoring only the declared one bad invocation. -/
noncomputable def firstOneBadHighRead (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) : Option (OneBadRelevantRead split bad) :=
  letI := readOrder split bad
  let S := Finset.univ.filter fun j => 3 ^ v ≤ (oneBadReadSupport v split bad q syndrome decoder j).card
  if h : S.Nonempty then some (S.min' h) else none

theorem firstOneBadHighRead_some (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) (j : OneBadRelevantRead split bad)
    (h : firstOneBadHighRead v split bad q syndrome decoder = some j) :
    3 ^ v ≤ (oneBadReadSupport v split bad q syndrome decoder j).card ∧
      ∀ k, rankedRead split bad k < rankedRead split bad j →
        (oneBadReadSupport v split bad q syndrome decoder k).card < 3 ^ v := by
  let _ := readOrder split bad
  let S := Finset.univ.filter fun k => 3 ^ v ≤ (oneBadReadSupport v split bad q syndrome decoder k).card
  change (if h : S.Nonempty then some (S.min' h) else none) = some j at h
  split at h
  next hS =>
    obtain rfl := Option.some.inj h
    constructor
    · exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    · intro k hk
      apply Nat.lt_of_not_ge
      intro hHigh
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hHigh⟩
      have hLe : rankedRead split bad (S.min' hS) ≤ rankedRead split bad k := Finset.min'_le S k hkS
      exact (not_le_of_gt hk) hLe
  next => cases h

/-- A later good invocation has a clean local prefix up to the
first relevant high packet even when the excluded invocation was arbitrary. -/
theorem firstOneBadHighRead_injection_earlier (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (h : firstOneBadHighRead v split bad q syndrome decoder = some (.inl j))
    (t : Fin (14*59)) (ht : t < j.1)
    (hInvocation : (nativeUsePacketOrder split t).1 = (nativeUsePacketOrder split j.1).1) :
    (nativeUsePacketSupport v split q t).card < 3 ^ v := by
  let t' : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} := ⟨t,hInvocation.symm ▸ j.2⟩
  have hRank : rankedRead split bad (.inl t') < rankedRead split bad (.inl j) := ht
  exact (firstOneBadHighRead_some v split bad q syndrome decoder (.inl j) h).2 (.inl t') hRank

/-- If the earliest relevant high cut belongs to the decoder, all
checked injection packets of every good invocation are low weight. -/
theorem firstOneBadHighRead_decoder_priorInjections (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) (j : Fin 11 × Fin 2)
    (h : firstOneBadHighRead v split bad q syndrome decoder = some (.inr j))
    (t : Fin (14*59)) (ht : (nativeUsePacketOrder split t).1 ≠ bad) :
    (nativeUsePacketSupport v split q t).card < 3 ^ v := by
  let t' : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} := ⟨t,ht⟩
  have hRank : rankedRead split bad (.inl t') < rankedRead split bad (.inr j) := by
    change t.val < (14*59) + (finProdFinEquiv j).val
    exact t.isLt.trans_le (Nat.le_add_right _ _)
  exact (firstOneBadHighRead_some v split bad q syndrome decoder (.inr j) h).2 (.inl t') hRank

/-- A first relevant high injection packet is fixed by the completed
injection tape. Every later syndrome and decoder tape gives that same
first cut. -/
theorem firstOneBadHighRead_injection_changeTail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : Tape v) (s t : SyndromeRegisters (Pad (Positions v)))
    (d e : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (h : firstOneBadHighRead v split bad q s d = some (.inl j)) :
    firstOneBadHighRead v split bad q t e = some (.inl j) := by
  let _ := readOrder split bad
  let S := Finset.univ.filter fun k => 3 ^ v ≤ (oneBadReadSupport v split bad q t e k).card
  have hOld := firstOneBadHighRead_some v split bad q s d (.inl j) h
  have hMem : Sum.inl j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOld.1⟩
  have hS : S.Nonempty := ⟨_,hMem⟩
  let k := S.min' hS
  have hLe : rankedRead split bad k ≤ rankedRead split bad (.inl j) := Finset.min'_le S _ hMem
  have hGe : rankedRead split bad (.inl j) ≤ rankedRead split bad k := by
    apply le_of_not_gt
    intro hk
    have hHigh : 3^v ≤ (oneBadReadSupport v split bad q t e k).card :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    cases hK : k with
    | inl a =>
      have hz := hOld.2 k hk
      rw [hK] at hz hHigh
      exact (not_lt_of_ge hHigh) hz
    | inr a =>
      rw [hK] at hLe
      have hRank : (rankedRead split bad (.inl j)).val < (rankedRead split bad (.inr a)).val := by
        change j.val.val < (14*59) + (finProdFinEquiv a).val
        exact j.val.isLt.trans_le (Nat.le_add_right _ _)
      exact (not_le_of_gt hRank) hLe
  have hEq : k = Sum.inl j := (rankedRead split bad).injective (le_antisymm hLe hGe)
  change (if h : S.Nonempty then some (S.min' h) else none) = _
  rw [dif_pos hS]
  exact congrArg some hEq

/-- Charge a designated collection of first-high physical cut locations
to their common per-cut reference budget. -/
theorem oneBad_firstHigh_reference_mass_le_reindex {J H O : Type*} [Fintype J] [Fintype H] [Fintype O]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : H → Tape v) (syndrome : H → SyndromeRegisters (Pad (Positions v)))
    (decoder : H → Fin 11 → Pad (Positions v) × Pad (Positions v))
    (loc : J → OneBadRelevantRead split bad) (μ : ℝ) (budget : J → H → ℝ)
    (hNonneg : ∀ j r, 0 ≤ budget j r) (hBudget : ∀ j, ∑ r, budget j r ≤ μ)
    (mass : H → Equiv.Perm (Positions v) → O → ℝ)
    (hCut : ∀ j r π, firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r) = some (loc j) →
      (∑ o, mass r π o) ≤
        if (oneBadReadSupport v split bad (q r) (syndrome r) (decoder r) (loc j)).map π.symm.toEmbedding ⊆
          (oneBadReadBasis (loc j)).unchecked then budget j r else 0) :
    let bucket r := firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r)
    (∑ j : J, ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some (loc j) then mass r π o else 0) ≤
        (Fintype.card J : ℝ) * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  dsimp only
  let ε := (2 / 3 : ℝ) ^ (3 ^ v)
  have hε : 0 ≤ ε := by unfold ε; positivity
  let bucket r := firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r)
  have one (j : J) (r : H) :
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        (∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some (loc j) then mass r π o else 0) ≤ budget j r * ε := by
    by_cases hb : bucket r = some (loc j)
    · simp only [hb,if_true]
      have hHigh := (firstOneBadHighRead_some v split bad (q r) (syndrome r) (decoder r) (loc j) hb).1
      have hUnchecked : ((oneBadReadBasis (loc j)).unchecked (ι := Fin (7 ^ v))).card = 2 * 7 ^ v := by
        simp [MeasurementBasis.unchecked,Finset.card_erase_of_mem (Finset.mem_univ ((oneBadReadBasis (loc j)).trapSlot))]
      rw [← Equiv.sum_comp (Equiv.symmEquiv (Positions v) (Positions v))]
      apply highWeightMeasurement_mass_le (7 ^ v) (3 ^ v) (by simp)
        (oneBadReadSupport v split bad (q r) (syndrome r) (decoder r) (loc j)) (oneBadReadBasis (loc j)).unchecked
        hHigh hUnchecked (budget j r) (hNonneg j r)
      intro π
      simpa only [Equiv.symmEquiv,Equiv.coe_fn_mk,Equiv.symm_symm] using hCut j r π.symm hb
    · simp only [hb,if_false,Finset.sum_const_zero,mul_zero]
      exact mul_nonneg (hNonneg _ _) hε
  calc
    _ ≤ ∑ _ : J, μ * ε := Finset.sum_le_sum fun j _ => by
      refine (Finset.sum_le_sum fun r _ => one j r).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hBudget j) hε
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- With a joint reference budget at each actual relevant cut, summing
their first-high accepted histories costs the 789-location factor. -/
theorem oneBad_firstHigh_reference_mass_le {H O : Type*} [Fintype H] [Fintype O]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : H → Tape v) (syndrome : H → SyndromeRegisters (Pad (Positions v)))
    (decoder : H → Fin 11 → Pad (Positions v) × Pad (Positions v))
    (μ : ℝ) (budget : OneBadRelevantRead split bad → H → ℝ)
    (hNonneg : ∀ j r, 0 ≤ budget j r) (hBudget : ∀ j, ∑ r, budget j r ≤ μ)
    (mass : H → Equiv.Perm (Positions v) → O → ℝ)
    (hCut : ∀ j r π, firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r) = some j →
      (∑ o, mass r π o) ≤
        if (oneBadReadSupport v split bad (q r) (syndrome r) (decoder r) j).map π.symm.toEmbedding ⊆
          (oneBadReadBasis j).unchecked then budget j r else 0) :
    let bucket r := firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r)
    (∑ j : OneBadRelevantRead split bad, ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some j then mass r π o else 0) ≤
        789 * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  simpa only [card_oneBadRelevantRead,Nat.cast_ofNat,id_eq] using
    oneBad_firstHigh_reference_mass_le_reindex v split bad q syndrome decoder id μ budget hNonneg hBudget mass hCut

end QSampVerif.CCZInjection
