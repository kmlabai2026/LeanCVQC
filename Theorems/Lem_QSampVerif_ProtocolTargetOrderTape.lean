import Theorems.Lem_QSampVerif_ProtocolTargetRosterIntervals
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPrepareRequest
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledPadTape

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- The target CCZ control bit is read from a job inside its original compiled instruction interval. -/
theorem targetCCZOrder_inInterval {lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (g : Fin 3) :
    targetCCZRosterInterval i (targetInstructionRosterBase lam C i.val.val+(5+g.val)) := by
  let j := i.val
  have hNext := targetInstructionRosterBase_succ lam C j
  have hTag : PhysicalEmitter.gateTag (compiledTargetWord lam C)[j] = true := Bool.eq_true_of_not_eq_false i.property
  dsimp only at hNext
  rw [hTag,gatePreparationJobs,List.length_append] at hNext
  have hEval : cczEvaluationJobs.length = 14 := rfl
  unfold targetCCZRosterInterval
  change targetInstructionRosterBase lam C j.val ≤ targetInstructionRosterBase lam C j.val+(5+g.val) ∧
    targetInstructionRosterBase lam C j.val+(5+g.val) < targetInstructionRosterBase lam C (j.val+1)
  rw [hNext,hEval]
  have hg := g.isLt
  omega

/-- Different target CCZ gadgets use different original preparation jobs. -/
def targetCCZOrderJob (lam : ℕ) (C : TargetCircuit) :
    (TargetCCZIndex lam C × Fin 3) ↪ Fin (protocolPreparationJobs lam C).length where
  toFun p := ⟨targetInstructionRosterBase lam C p.1.val.val+(5+p.2.val),
    (targetCCZOrder_inInterval p.1 p.2).2.trans_le (by
      rw [← targetInstructionRosterBase_end]
      exact targetInstructionRosterBase_mono lam C p.1.val.isLt)⟩
  inj' a b h := by
    have hIndex := congrArg Fin.val h
    have hOne := targetCCZOrder_inInterval a.1 a.2
    have hTwo := targetCCZOrder_inInterval b.1 b.2
    have he : targetInstructionRosterBase lam C a.1.val.val+(5+a.2.val) =
        targetInstructionRosterBase lam C b.1.val.val+(5+b.2.val) := hIndex
    have hi := targetCCZRosterInterval_unique a.1 b.1 _ hOne (he.symm ▸ hTwo)
    refine Prod.ext hi (Fin.ext ?_)
    rw [hi] at he
    omega

private theorem listTakeSum_strict {widths : List ℕ} (hPos : ∀ w ∈ widths, 0 < w)
    {i j : ℕ} (h : i < j) (hj : j ≤ widths.length) :
    (widths.take i).sum < (widths.take j).sum := by
  induction widths generalizing i j with
  | nil => simp at hj; omega
  | cons n ns ih =>
    have hn : 0 < n := hPos n (List.mem_cons_self)
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => simp only [List.take_zero,List.sum_nil,List.take_succ_cons,List.sum_cons]; omega
      | succ i =>
        have h' := ih (fun w hw => hPos w (List.mem_cons_of_mem _ hw))
          (Nat.lt_of_succ_lt_succ h) (Nat.le_of_succ_le_succ hj)
        simp only [List.take_succ_cons,List.sum_cons]
        exact Nat.add_lt_add_left h' n

private theorem protocolPreparationCoinWidths_positive (lam : ℕ) (C : TargetCircuit) :
    ∀ n ∈ protocolPreparationCoinWidths lam C, 0 < n := by
  intro n hn
  unfold protocolPreparationCoinWidths at hn
  simp only [List.mem_cons,List.mem_map] at hn
  rcases hn with he | ⟨k,_,he⟩
  · rw [he]
    positivity
  · rw [← he]
    dsimp only [preparationRunCoinWidth]
    omega

private theorem protocolPreparationCoinWidths_length (lam : ℕ) (C : TargetCircuit) :
    (protocolPreparationCoinWidths lam C).length = (protocolPreparationJobs lam C).length+1 := by
  simp only [protocolPreparationCoinWidths,List.length_cons,List.length_map]

/-- The first bit of every original preparation job word, embedded
in the literal contiguous verifier tape after its shared permutation. -/
def protocolPreparationOrderAddress (lam : ℕ) (C : TargetCircuit) :
    Fin (protocolPreparationJobs lam C).length ↪ Fin (protocolPreparationCoinWidths lam C).sum where
  toFun j := ⟨((protocolPreparationCoinWidths lam C).take (j.val+1)).sum,by
    have h := listTakeSum_strict (protocolPreparationCoinWidths_positive lam C)
      (j := (protocolPreparationCoinWidths lam C).length) (i := j.val+1) (by
        rw [protocolPreparationCoinWidths_length]
        exact Nat.succ_lt_succ j.isLt) le_rfl
    rwa [List.take_length] at h⟩
  inj' a b h := by
    apply Fin.ext
    have he := congrArg Fin.val h
    change ((protocolPreparationCoinWidths lam C).take (a.val+1)).sum =
      ((protocolPreparationCoinWidths lam C).take (b.val+1)).sum at he
    rcases lt_trichotomy a.val b.val with ha | ha | ha
    · have h' := listTakeSum_strict (protocolPreparationCoinWidths_positive lam C)
        (Nat.succ_lt_succ ha) (by rw [protocolPreparationCoinWidths_length]; exact Nat.succ_le_succ b.isLt.le)
      exact (h'.ne he).elim
    · exact ha
    · have h' := listTakeSum_strict (protocolPreparationCoinWidths_positive lam C)
        (Nat.succ_lt_succ ha) (by rw [protocolPreparationCoinWidths_length]; exact Nat.succ_le_succ a.isLt.le)
      exact (h'.ne he.symm).elim

/-- The literal order table reads the job's original absolute bit. -/
theorem protocolDistillationOrderTable_atAddress (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str)
    (j : Fin (protocolPreparationJobs lam C).length) :
    (protocolDistillationOrderTable lam C first raw).getD j.val false =
      raw.getD (first + protocolPreparationOrderAddress lam C j) false := by
  let widths := protocolPreparationCoinWidths lam C
  let k : Fin widths.length := ⟨j.val+1,by rw [protocolPreparationCoinWidths_length]; exact Nat.succ_lt_succ j.isLt⟩
  let sz := widths[k]
  have hs : 0 < sz := protocolPreparationCoinWidths_positive lam C _ (List.getElem_mem k.isLt)
  let words := indexedTapeSegments first widths raw
  have hWord : words.tail[j.val]? = some (List.ofFn (fun i : Fin sz =>
      raw.getD (first+(widths.take k.val).sum+i.val) false)) := by
    have hk : j.val+1 < widths.length := k.isLt
    simp only [words,indexedTapeSegments,List.getElem?_tail,List.getElem?_ofFn,dif_pos hk]
    rfl
  unfold protocolDistillationOrderTable protocolPreparationRunTapes
  change (words.tail.map (fun w => w.getD 0 false)).getD j.val false = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,hWord,Option.map_some,Option.getD_some]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hs),List.getElem_ofFn]
  rfl

/-- Exactly the active target gadget order coordinates in the private
preparation interval, without any of the earlier distillation orders. -/
def targetCCZOrderAddress (lam : ℕ) (C : TargetCircuit) :
    (TargetCCZIndex lam C × Fin 3) ↪ Fin (protocolPreparationCoinWidths lam C).sum :=
  (targetCCZOrderJob lam C).trans (protocolPreparationOrderAddress lam C)

theorem targetCCZSecretOrder_atAddress (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str)
    (i : TargetCCZIndex lam C) (g : Fin 3) :
    targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
      (protocolDistillationOrderTable lam C first raw) g =
        raw.getD (first + targetCCZOrderAddress lam C (i,g)) false :=
  protocolDistillationOrderTable_atAddress lam C first raw (targetCCZOrderJob lam C (i,g))

private abbrev TargetOrderOther (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (protocolPreparationCoinWidths lam C).sum // j ∉ Set.range (targetCCZOrderAddress lam C)}

/-- Reindex the actual target order coordinates and their untouched
complement in the original contiguous uniform preparation word. -/
noncomputable def targetCCZOrderTapeEquiv (lam : ℕ) (C : TargetCircuit) :
    Qubits (protocolPreparationCoinWidths lam C).sum ≃
      (((TargetCCZIndex lam C × Fin 3) → Bool) × (TargetOrderOther lam C → Bool)) :=
  let e := targetCCZOrderAddress lam C
  let p := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range e)
  (Equiv.arrowCongr p.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem targetCCZOrderTapeEquiv_read (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (seed : Qubits (protocolPreparationCoinWidths lam C).sum) (i : TargetCCZIndex lam C) (g : Fin 3) :
    targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
      (protocolDistillationOrderTable lam C earlier.length (earlier++List.ofFn seed)) g =
      (targetCCZOrderTapeEquiv lam C seed).1 (i,g) := by
  rw [targetCCZSecretOrder_atAddress,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (targetCCZOrderAddress lam C (i,g)).isLt),
    List.getElem_ofFn]
  rfl

/-- At fixed strict logical refinements, the original private CCZ
order bits are bijective to the physical selectors at those cuts. -/
def targetCCZOrderSelectorsEquiv (lam : ℕ) (C : TargetCircuit)
    (b : Fin (compiledTargetWord lam C).length → UseDecodedRecord) :
    ((TargetCCZIndex lam C × Fin 3) → Bool) ≃ ((TargetCCZIndex lam C × Fin 3) → Bool) where
  toFun order p := xor (useDecodedBit (b p.1.val).2.2 p.2) (order p)
  invFun sel p := xor (useDecodedBit (b p.1.val).2.2 p.2) (sel p)
  left_inv order := by
    funext p
    dsimp only
    exact (by decide : ∀ a u : Bool, xor a (xor a u) = u) _ _
  right_inv sel := by
    funext p
    dsimp only
    exact (by decide : ∀ a u : Bool, xor a (xor a u) = u) _ _

/-- At each original target gadget, the selector coordinate is exactly
its scheduled decoded control masked by the recorded secret order. -/
theorem targetCCZOrderSelectorsEquiv_read (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (seed : Qubits (protocolPreparationCoinWidths lam C).sum)
    (b : Fin (compiledTargetWord lam C).length → UseDecodedRecord) (i : TargetCCZIndex lam C) (g : Fin 3) :
    orderedNativeUseMembers (useDecodedBit (b i.val).2.2)
      (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C earlier.length (earlier++List.ofFn seed))) g =
      targetCCZOrderSelectorsEquiv lam C b (targetCCZOrderTapeEquiv lam C seed).1 (i,g) := by
  change xor (useDecodedBit (b i.val).2.2 g) (targetCCZSecretOrder _ _ g) =
    xor (useDecodedBit (b i.val).2.2 g) ((targetCCZOrderTapeEquiv lam C seed).1 (i,g))
  rw [targetCCZOrderTapeEquiv_read]

/-- A pointwise budget bounds the average over the physical selectors
of the original target. -/
theorem targetCCZPhysicalSelectorMean_le {lam : ℕ} {C : TargetCircuit}
    (mass : ((TargetCCZIndex lam C × Fin 3) → Bool) → ℝ) (budget : ℝ)
    (hMass : ∀ s, mass s ≤ budget) :
    (Fintype.card ((TargetCCZIndex lam C × Fin 3) → Bool) : ℝ)⁻¹ * (∑ s, mass s) ≤ budget := by
  let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
  have hCard : (Fintype.card Orders : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩))
  calc
    _ ≤ (Fintype.card Orders : ℝ)⁻¹ * (∑ _ : Orders, budget) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hMass s) (by positivity)
    _ = budget := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hCard,one_mul]

/-- Reindex the original uniform target orders separately inside each
strict trajectory. In fixed physical selector coordinates the outer
operator has one weight per raw Pauli history, and all strict rows share
its one normalized plaintext budget. -/
theorem targetCCZOrderSelectors_reference_le_mean {H D : Type*} [Fintype H] [Fintype D]
    (lam : ℕ) (C : TargetCircuit)
    (decoded : D → Fin (compiledTargetWord lam C).length → UseDecodedRecord)
    (mass : ((TargetCCZIndex lam C × Fin 3) → Bool) → H → ℝ)
    (weight : ((TargetCCZIndex lam C × Fin 3) → Bool) → H → D → ℝ)
    (hMass : ∀ s h, 0 ≤ mass s h)
    (hPlain : ∀ s h, (∑ d, weight ((targetCCZOrderSelectorsEquiv lam C (decoded d)).symm s) h d) ≤ 1)
    (B : ℝ) (hBudget : (Fintype.card ((TargetCCZIndex lam C × Fin 3) → Bool) : ℝ)⁻¹ *
      (∑ s, ∑ h, mass s h) ≤ B) :
    let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
    (Fintype.card Orders : ℝ)⁻¹ * (∑ o : Orders, ∑ h, ∑ d,
      mass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) h * weight o h d) ≤ B := by
  intro Orders
  let e (d : D) := targetCCZOrderSelectorsEquiv lam C (decoded d)
  let a (s : Orders) (h : H) (d : D) := mass s h * weight ((e d).symm s) h d
  have hAt (o : Orders) (h : H) (d : D) :
      mass (e d o) h * weight o h d = a (e d o) h d := by simp [a]
  change (Fintype.card Orders : ℝ)⁻¹ * (∑ o : Orders, ∑ h, ∑ d,
    mass (e d o) h * weight o h d) ≤ B
  simp only [hAt]
  have hOrder (h : H) (d : D) : (∑ o : Orders, a (e d o) h d) = ∑ s : Orders, a s h d :=
    Equiv.sum_comp (e d) (fun s => a s h d)
  have hSum : (∑ o : Orders, ∑ h, ∑ d, a (e d o) h d) = ∑ s : Orders, ∑ h, ∑ d, a s h d := by
    calc
      _ = ∑ h, ∑ o : Orders, ∑ d, a (e d o) h d := Finset.sum_comm
      _ = ∑ h, ∑ d, ∑ o : Orders, a (e d o) h d := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h, ∑ d, ∑ s : Orders, a s h d := by simp only [hOrder]
      _ = ∑ h, ∑ s : Orders, ∑ d, a s h d := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hSum]
  calc
    _ ≤ (Fintype.card Orders : ℝ)⁻¹ * ∑ s : Orders, ∑ h, mass s h := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      refine Finset.sum_le_sum fun h _ => ?_
      change (∑ d, mass s h * weight ((e d).symm s) h d) ≤ mass s h
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (hMass s h) (hPlain s h)
    _ ≤ B := hBudget

theorem targetCCZOrderSelectors_reference_le {H D : Type*} [Fintype H] [Fintype D]
    (lam : ℕ) (C : TargetCircuit)
    (decoded : D → Fin (compiledTargetWord lam C).length → UseDecodedRecord)
    (mass : ((TargetCCZIndex lam C × Fin 3) → Bool) → H → ℝ)
    (weight : ((TargetCCZIndex lam C × Fin 3) → Bool) → H → D → ℝ)
    (hMass : ∀ s h, 0 ≤ mass s h)
    (hPlain : ∀ s h, (∑ d, weight ((targetCCZOrderSelectorsEquiv lam C (decoded d)).symm s) h d) ≤ 1)
    (B : ℝ) (hBudget : ∀ s, (∑ h, mass s h) ≤ B) :
    let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
    (Fintype.card Orders : ℝ)⁻¹ * (∑ o : Orders, ∑ h, ∑ d,
      mass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) h * weight o h d) ≤ B :=
  targetCCZOrderSelectors_reference_le_mean lam C decoded mass weight hMass hPlain B
    (targetCCZPhysicalSelectorMean_le _ B hBudget)

end QSampVerif
