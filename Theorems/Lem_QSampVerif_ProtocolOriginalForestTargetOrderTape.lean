import Theorems.Lem_QSampVerif_ProtocolTargetOrderTape
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZForestIndexMass
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalInternalCCZGeometry
import Theorems.Lem_QSampVerif_ProtocolCCZForestInputPads
import Theorems.Lem_QSampVerif_ProtocolNativeDecodedOrderFields

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 11900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev N (lam : ℕ) (C : TargetCircuit) := (protocolPreparationCoinWidths lam C).sum
private abbrev TargetControl (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3

/-- The original ordered gadget positions inside all nodes of all compiled CCZ instructions. -/
abbrev OriginalForestOrderControl (lam : ℕ) (C : TargetCircuit) :=
  TargetCCZIndex lam C × (CCZTreeNode (D lam C) × Fin 14 × Fin 3)

private def originalForestControlJob (lam : ℕ) (C : TargetCircuit) (a : OriginalForestOrderControl lam C) : ℕ :=
  cczUseControlJob (cczNodeRosterBase (targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length)
    (cczTreeNodeOrdinal a.2.1).val) a.2.2.1 a.2.2.2

private theorem originalForestControlJob_interval {lam : ℕ} {C : TargetCircuit} (a : OriginalForestOrderControl lam C) :
    targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length ≤ originalForestControlJob lam C a ∧
    targetCCZRosterInterval a.1 (originalForestControlJob lam C a) := by
  let n := cczDistillationNodes (D lam C)
  let r : Fin 42 := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (a.2.2.1,a.2.2.2)
  have hNode : (cczTreeNodeOrdinal a.2.1).val < n := (cczTreeNodeOrdinal a.2.1).isLt
  have hRow : r.val < 42 := r.isLt
  have hEnd : targetInstructionRosterBase lam C (a.1.val.val+1) =
      targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+271*n := targetOriginalInternalCCZInterval_end a.1
  unfold targetCCZRosterInterval originalForestControlJob cczUseControlJob cczNodeRosterBase
  rw [hEnd,CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
  change _ ≤ targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal a.2.1).val+229+r.val ∧
    targetInstructionRosterBase lam C a.1.val.val ≤ targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+
      271*(cczTreeNodeOrdinal a.2.1).val+229+r.val ∧
    targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal a.2.1).val+229+r.val <
      targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+271*n
  omega

/-- The earlier Section 10 private control bits are precisely the original internal gadget job order cells. -/
def originalForestCCZOrderJob (lam : ℕ) (C : TargetCircuit) : OriginalForestOrderControl lam C ↪ Fin (Jobs lam C).length where
  toFun a := ⟨originalForestControlJob lam C a,(originalForestControlJob_interval a).2.2.trans_le (by
    rw [← targetInstructionRosterBase_end]
    exact targetInstructionRosterBase_mono lam C a.1.val.isLt)⟩
  inj' := by
    rintro ⟨i,n,k,g⟩ ⟨j,m,l,h⟩ he
    have hPos := congrArg Fin.val he
    change originalForestControlJob lam C (i,n,k,g) = originalForestControlJob lam C (j,m,l,h) at hPos
    have hI : i = j := targetCCZRosterInterval_unique i j _ (originalForestControlJob_interval (i,n,k,g)).2
      (hPos.symm ▸ (originalForestControlJob_interval (j,m,l,h)).2)
    subst j
    let e : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
    have hL := (e (k,g)).isLt
    have hR := (e (l,h)).isLt
    unfold originalForestControlJob cczUseControlJob cczNodeRosterBase at hPos
    rw [CCZPreparedAuxPacket.cczDistillationNodeJobs_length] at hPos
    change targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal n).val+229+(e (k,g)).val =
      targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal m).val+229+(e (l,h)).val at hPos
    have hn : (cczTreeNodeOrdinal n).val = (cczTreeNodeOrdinal m).val := by omega
    have hSlot : (e (k,g)).val = (e (l,h)).val := by omega
    exact Prod.ext rfl (Prod.ext (cczTreeNodeOrdinal_injective (D lam C) (Fin.ext hn)) (e.injective (Fin.ext hSlot)))

theorem originalForestCCZOrderJob_ne_target (lam : ℕ) (C : TargetCircuit) (a : OriginalForestOrderControl lam C)
    (p : TargetControl lam C) : originalForestCCZOrderJob lam C a ≠ targetCCZOrderJob lam C p := by
  intro h
  have he : originalForestControlJob lam C a = targetInstructionRosterBase lam C p.1.val.val+(5+p.2.val) := congrArg Fin.val h
  obtain ⟨hEarly,hA⟩ := originalForestControlJob_interval a
  have hI := targetCCZRosterInterval_unique a.1 p.1 _ hA (he.symm ▸ targetCCZOrder_inInterval p.1 p.2)
  have hLen : cczEvaluationJobs.length = 14 := rfl
  have hg := p.2.isLt
  rw [hI,hLen,he] at hEarly
  omega

private def originalForestTargetOrderJobs (lam : ℕ) (C : TargetCircuit) :
    (OriginalForestOrderControl lam C ⊕ TargetControl lam C) ↪ Fin (Jobs lam C).length where
  toFun := Sum.elim (originalForestCCZOrderJob lam C) (targetCCZOrderJob lam C)
  inj' := by
    rintro (a | p) (c | q) h
    · exact congrArg Sum.inl ((originalForestCCZOrderJob lam C).injective h)
    · exact (originalForestCCZOrderJob_ne_target lam C a q h).elim
    · exact (originalForestCCZOrderJob_ne_target lam C c p h.symm).elim
    · exact congrArg Sum.inr ((targetCCZOrderJob lam C).injective h)

private def originalForestTargetOrderAddresses (lam : ℕ) (C : TargetCircuit) :
    (OriginalForestOrderControl lam C ⊕ TargetControl lam C) ↪ Fin (N lam C) :=
  (originalForestTargetOrderJobs lam C).trans (protocolPreparationOrderAddress lam C)

private def separateOrderFields {A B J : Type*} (e : A ⊕ B ↪ J) :
    (J → Bool) ≃ (A → Bool) × (B → Bool) × ({j : J // j ∉ Set.range e} → Bool) :=
  let p := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range e)
  ((Equiv.arrowCongr p.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (((Equiv.sumArrowEquivProdArrow _ _ Bool).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

abbrev OriginalForestTargetOrderRest (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (N lam C) // j ∉ Set.range (originalForestTargetOrderAddresses lam C)}

/-- Independently release the original Section 10 and target gadget orders, carrying all other private preparation bits. -/
def originalForestTargetOrderTapeEquiv (lam : ℕ) (C : TargetCircuit) : Qubits (N lam C) ≃
    (OriginalForestOrderControl lam C → Bool) × (TargetControl lam C → Bool) × (OriginalForestTargetOrderRest lam C → Bool) :=
  separateOrderFields (originalForestTargetOrderAddresses lam C)

abbrev OriginalForestTargetOrderOtherJobs (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (Jobs lam C).length // j ∉ Set.range (originalForestTargetOrderJobs lam C)}

/-- The same disjoint order words in the decoded exact preparation experiment. -/
def originalForestTargetDecodedOrderFields (lam : ℕ) (C : TargetCircuit) : (Fin (Jobs lam C).length → Bool) ≃
    (OriginalForestOrderControl lam C → Bool) × (TargetControl lam C → Bool) × (OriginalForestTargetOrderOtherJobs lam C → Bool) :=
  separateOrderFields (originalForestTargetOrderJobs lam C)

theorem originalForestTargetDecodedOrderFields_reads (lam : ℕ) (C : TargetCircuit)
    (order : Fin (Jobs lam C).length → Bool) :
    (∀ a, (originalForestTargetDecodedOrderFields lam C order).1 a = order (originalForestCCZOrderJob lam C a)) ∧
    ∀ t, (originalForestTargetDecodedOrderFields lam C order).2.1 t = order (targetCCZOrderJob lam C t) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

/-- Both separated order words are read by the original verifier on the canonical exact-rank encoding. -/
theorem originalForestTargetDecodedOrderFields_encoded_read (lam : ℕ) (C : TargetCircuit) (pre : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length)
    ∀ (exactBits : PreparationExactCoins slots) (π : PreparationPermutations slots),
      let raw := pre++List.ofFn (encodePreparationCoins slots bits exactBits π)
      let orders := protocolDistillationOrderTable lam C pre.length raw
      let E := originalForestTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C exactBits).2.1
      (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = E.1 a) ∧
      ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = E.2.1 (i,g) := by
  intro slots bits exactBits π raw orders E
  let exactOrder := (protocolPreparationExactCoinFields lam C exactBits).2.1
  have hAt (j : Fin (Jobs lam C).length) : orders.getD j.val false = exactOrder j := by
    have he := protocolPreparationExactCoinFields_order lam C pre (encodePreparationCoins slots bits exactBits π) j
    rw [decodePreparationCoins_encode] at he
    exact he
  exact ⟨fun a => hAt (originalForestCCZOrderJob lam C a),fun i g => hAt (targetCCZOrderJob lam C (i,g))⟩

private theorem word_at {n : ℕ} (pre : Str) (seed : Qubits n) (i : Fin n) :
    (pre++List.ofFn seed).getD (pre.length+i.val) false = seed i := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]

/-- The first two projections use the literal original private order table, with the same job offsets. -/
theorem originalForestTargetOrderTapeEquiv_recorded (lam : ℕ) (C : TargetCircuit) (pre : Str) (seed : Qubits (N lam C)) :
    let E := originalForestTargetOrderTapeEquiv lam C seed
    let orders := protocolDistillationOrderTable lam C pre.length (pre++List.ofFn seed)
    (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = E.1 a) ∧
    ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = E.2.1 (i,g) := by
  intro E orders
  refine ⟨fun a => ?_,fun i g => ?_⟩
  · exact (protocolDistillationOrderTable_atAddress lam C pre.length (pre++List.ofFn seed) (originalForestCCZOrderJob lam C a)).trans
      (word_at pre seed (protocolPreparationOrderAddress lam C (originalForestCCZOrderJob lam C a)))
  · exact (targetCCZSecretOrder_atAddress lam C pre.length (pre++List.ofFn seed) i g).trans
      (word_at pre seed (targetCCZOrderAddress lam C (i,g)))

/-- The native ledger uses exactly the first component of the joint original order tape at each recorded node. -/
theorem originalForestCCZOrderJob_native {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (a : TargetCCZIndex lam C) (n : CCZTreeNode (D lam C)) (i : Fin 14) (g : Fin 3) :
    cczUseControlJob (firstNodeJob (R.rootAt (targetOriginalCCZRootEquiv R hJobs a)).before n) i g =
      (originalForestCCZOrderJob lam C (a,n,i,g)).val := by
  let e := targetOriginalCCZRootEquiv R hJobs
  have hBase : (R.rootAt (e a)).before.length = targetInstructionRosterBase lam C a.val.val := targetCCZRootIndex_base a R hJobs
  show cczUseControlJob (cczNodeRosterBase ((R.rootAt (e a)).before.length+cczEvaluationJobs.length) (cczTreeNodeOrdinal n).val) i g = _
  rw [hBase]
  rfl

theorem originalForestTargetOrderTapeEquiv_native {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (pre : Str) (seed : Qubits (N lam C))
    (hOrders : R.orders = protocolDistillationOrderTable lam C pre.length (pre++List.ofFn seed))
    (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode (D lam C)) (i : Fin 14) (g : Fin 3) :
    R.originalCCZForestOrder j n i g =
      (originalForestTargetOrderTapeEquiv lam C seed).1 ((targetOriginalCCZRootEquiv R hJobs).symm j,n,i,g) := by
  let e := targetOriginalCCZRootEquiv R hJobs
  obtain ⟨a,rfl⟩ := e.surjective j
  change R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt (e a)).before n) i g) false = _
  rw [hOrders,e.symm_apply_apply]
  rw [originalForestCCZOrderJob_native R hJobs a n i g]
  exact (originalForestTargetOrderTapeEquiv_recorded lam C pre seed).1 (a,n,i,g)

private theorem uniformOrderFields {T A B F Y : Type} [Fintype T] [Fintype A] [Fintype B] [Fintype F]
    [AddCommMonoid Y] [Module ℂ Y] (E : T ≃ A × B × F) (read : A → B → F → Y) :
    (Fintype.card T : ℂ)⁻¹ • (∑ p : T, read (E p).1 (E p).2.1 (E p).2.2) =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card B : ℂ)⁻¹ • ∑ b : B,
        (Fintype.card F : ℂ)⁻¹ • ∑ f : F, read a b f := by
  let outcome (p : A × B × F) := read p.1 p.2.1 p.2.2
  change (Fintype.card (T) : ℂ)⁻¹ • (∑ p : T, outcome (E p)) = _
  rw [E.sum_comp outcome,Fintype.card_congr E,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_prod]
  simp only [outcome,Nat.cast_mul,mul_inv_rev]
  rw [show (Fintype.card F : ℂ)⁻¹ * (Fintype.card B : ℂ)⁻¹ * (Fintype.card A : ℂ)⁻¹ =
      (Fintype.card A : ℂ)⁻¹ * ((Fintype.card B : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹) from by ac_rfl,
    ← smul_smul,Finset.smul_sum]
  refine congrArg ((_ : ℂ) • ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Fintype.sum_prod_type,← smul_smul,Finset.smul_sum]

/-- The contiguous uniform tape gives the independent original node orders and target orders under any finite linear readout. -/
theorem originalForestTargetOrderTapeEquiv_average {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    (lam : ℕ) (C : TargetCircuit) :
    let A := OriginalForestOrderControl lam C → Bool
    let B := TargetControl lam C → Bool
    let F := OriginalForestTargetOrderRest lam C → Bool
    let E := originalForestTargetOrderTapeEquiv lam C
    ∀ (read : A → B → F → Y),
      (Fintype.card (Qubits (N lam C)) : ℂ)⁻¹ • (∑ p : Qubits (N lam C), read (E p).1 (E p).2.1 (E p).2.2) =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card B : ℂ)⁻¹ • ∑ b : B,
        (Fintype.card F : ℂ)⁻¹ • ∑ f : F, read a b f := by
  intro A B F E read
  exact uniformOrderFields E read

/-- The same mean separates the actual original node orders and target orders in the exact decoded coin table. -/
theorem originalForestTargetDecodedOrderFields_average {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    (lam : ℕ) (C : TargetCircuit) :
    let T := Fin (Jobs lam C).length → Bool
    let A := OriginalForestOrderControl lam C → Bool
    let B := TargetControl lam C → Bool
    let F := OriginalForestTargetOrderOtherJobs lam C → Bool
    let E := originalForestTargetDecodedOrderFields lam C
    ∀ (read : A → B → F → Y),
      (Fintype.card T : ℂ)⁻¹ • (∑ p : T, read (E p).1 (E p).2.1 (E p).2.2) =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card B : ℂ)⁻¹ • ∑ b : B,
        (Fintype.card F : ℂ)⁻¹ • ∑ f : F, read a b f := by
  intro T A B F E read
  exact uniformOrderFields E read

end

end QSampVerif
