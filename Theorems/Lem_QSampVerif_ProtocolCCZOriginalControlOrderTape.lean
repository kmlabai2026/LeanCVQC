import Theorems.Lem_QSampVerif_ProtocolTargetOriginalInternalCCZGeometry
import Theorems.Lem_QSampVerif_ProtocolNativeDecodedOrderFields
import Theorems.Lem_QSampVerif_ProtocolCCZControlLookup

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9600
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation CCZGlobalPreparationLayout HNTest.NativeMeasurement
open scoped Classical

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
attribute [local irreducible] protocolScale protocolPreparationJobs

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)

/-- One original Section 10 private control bit for each actual use of
each original ledger node. -/
abbrev OriginalCCZControlOrderCell (lam : ℕ) (C : TargetCircuit) :=
  TargetCCZIndex lam C × CCZTreeNode (D lam C) × Fin 14 × Fin 3

private def controlGadget (i : Fin 14) (g : Fin 3) : CCZNodeAuxPacket :=
  .gadget i g ((false,0),0)

private theorem controlGadget_job (i : Fin 14) (g : Fin 3) :
    (cczPreparedAuxPacketEquiv (controlGadget i g)).job.val =
      229 + ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).val := rfl

/-- Each original internal control reads a distinct actual original
preparation job. The three target order jobs lie in its instruction's
evaluation prefix, outside these internal job addresses. -/
noncomputable def originalCCZControlOrderJob :
    OriginalCCZControlOrderCell lam C ↪ Fin (Jobs lam C).length where
  toFun p := targetOriginalInternalCCZJob R hJobs p.1 p.2.1 (controlGadget p.2.2.1 p.2.2.2)
  inj' p q h := by
    rcases p with ⟨i,n,a,g⟩
    rcases q with ⟨j,m,b,k⟩
    let x := controlGadget a g
    let y := controlGadget b k
    change targetOriginalInternalCCZJob R hJobs i n x = targetOriginalInternalCCZJob R hJobs j m y at h
    have H := (targetOriginalInternalCCZJob_interval R hJobs i n x).2
    have H' := (targetOriginalInternalCCZJob_interval R hJobs j m y).2
    have hGate : i = j := targetCCZRosterInterval_unique i j _ H ((congrArg Fin.val h).symm ▸ H')
    subst j
    let root := R.rootAt (targetOriginalCCZLedgerIndex R hJobs i)
    have he := congrArg Fin.val h
    change (cczGlobalAuxJob root.before root.after n (cczPreparedAuxPacketEquiv x)).val =
        (cczGlobalAuxJob root.before root.after m (cczPreparedAuxPacketEquiv y)).val at he
    obtain ⟨hn,hJob⟩ := cczGlobalAuxJob_same root.before root.after n m _ _ he
    have hVal : 229+((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (a,g)).val =
        229+((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (b,k)).val := by
      rw [← controlGadget_job,← controlGadget_job]
      exact hJob
    have hUse : (a,g) = (b,k) := finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel hVal))
    exact Prod.ext rfl (Prod.ext hn hUse)

theorem originalCCZControlOrderJob_val (p : OriginalCCZControlOrderCell lam C) :
    (R.originalCCZControlOrderJob hJobs p).val =
      cczUseControlJob (firstNodeJob (R.rootAt (targetOriginalCCZLedgerIndex R hJobs p.1)).before p.2.1)
        p.2.2.1 p.2.2.2 := by
  change (targetOriginalInternalCCZJob R hJobs p.1 p.2.1 (controlGadget p.2.2.1 p.2.2.2)).val = _
  have hBase : (R.rootAt (targetOriginalCCZLedgerIndex R hJobs p.1)).before.length =
      targetInstructionRosterBase lam C p.1.val.val := targetCCZRootIndex_base p.1 R hJobs
  rw [targetOriginalInternalCCZJob_val,controlGadget_job,cczUseControlJob,firstNodeJob,hBase]
  exact (Nat.add_assoc _ _ _).symm

theorem originalCCZControlOrderJob_off_target (p : OriginalCCZControlOrderCell lam C) :
    R.originalCCZControlOrderJob hJobs p ∉ Set.range (targetCCZOrderJob lam C) := by
  rintro ⟨⟨i,g⟩,hi⟩
  have hInternal := targetOriginalInternalCCZJob_interval R hJobs p.1 p.2.1 (controlGadget p.2.2.1 p.2.2.2)
  have hTarget := targetCCZOrder_inInterval i g
  have he : targetInstructionRosterBase lam C i.val.val+(5+g.val) =
      (targetOriginalInternalCCZJob R hJobs p.1 p.2.1 (controlGadget p.2.2.1 p.2.2.2)).val := congrArg Fin.val hi
  have hGate := targetCCZRosterInterval_unique i p.1 _ hTarget (he.symm ▸ hInternal.2)
  rw [← he, hGate] at hInternal
  have hg := g.isLt
  have hLength : cczEvaluationJobs.length = 14 := rfl
  omega

private abbrev Other (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (Jobs lam C).length // j ∉ Set.range (targetCCZOrderJob lam C)}

noncomputable def originalCCZControlOrderOther :
    OriginalCCZControlOrderCell lam C ↪ Other lam C where
  toFun p := ⟨R.originalCCZControlOrderJob hJobs p,R.originalCCZControlOrderJob_off_target hJobs p⟩
  inj' _ _ h := (R.originalCCZControlOrderJob hJobs).injective (congrArg Subtype.val h)

/-- Once the target order bits have been split off, all original
internal node order bits still form an independent finite tape. -/
noncomputable def originalCCZControlOrderFields :
    (Other lam C → Bool) ≃ ((OriginalCCZControlOrderCell lam C → Bool) ×
      ({p : Other lam C // p ∉ Set.range (R.originalCCZControlOrderOther hJobs)} → Bool)) :=
  let e := R.originalCCZControlOrderOther hJobs
  let p := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range e)
  (Equiv.arrowCongr p.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem originalCCZControlOrderFields_at (o : Other lam C → Bool) (p : OriginalCCZControlOrderCell lam C) :
    (R.originalCCZControlOrderFields hJobs o).1 p = o (R.originalCCZControlOrderOther hJobs p) := rfl

/-- The independently split node bit is exactly the bit read by the
original CCZ controller on the contiguous ranked preparation tape. -/
theorem originalCCZControlOrderFields_encoded (earlier : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    ∀ (exactBits : PreparationExactCoins slots) (π : PreparationPermutations slots)
      (p : OriginalCCZControlOrderCell lam C),
      let tape := earlier++List.ofFn (encodePreparationCoins slots bits exactBits π)
      (protocolDistillationOrderTable lam C earlier.length tape).getD
        (cczUseControlJob (firstNodeJob (R.rootAt (targetOriginalCCZLedgerIndex R hJobs p.1)).before p.2.1)
          p.2.2.1 p.2.2.2) false =
      (R.originalCCZControlOrderFields hJobs
        (protocolTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C exactBits).2.1).2).1 p := by
  intro slots bits exactBits π p tape
  rw [← R.originalCCZControlOrderJob_val hJobs p,R.originalCCZControlOrderFields_at]
  have h := protocolPreparationExactCoinFields_order lam C earlier (encodePreparationCoins slots bits exactBits π)
    (R.originalCCZControlOrderJob hJobs p)
  rw [decodePreparationCoins_encode] at h
  exact h

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
