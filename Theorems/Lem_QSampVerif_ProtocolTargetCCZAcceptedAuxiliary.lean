import Theorems.Lem_QSampVerif_ProtocolTargetCCZReadPackets
import Theorems.Lem_QSampVerif_ProtocolTargetLiveCapacity
import Theorems.Lem_QSampVerif_ProtocolTargetNativeCommands
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalPacketKeys

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity Distillation TriorthogonalCCZ TrapCode

/-- Recover the actual first selected leaf coordinates and masked root
key for each of a target CCZ's fresh jobs. The raw roster record is the
one emitted by preparation and carries the actual terminal key bytes. -/
theorem targetCCZAuxiliary_fromLeaves {v base ambient sourceRounds height jobBase : ℕ} {plans : List MBQCCopyPlan}
    (L : (p : TargetCCZAuxPacket) → PreparationLeafPlacement p.kind v base ambient sourceRounds plans)
    (keys roster : List Str) (hFit : ∀ p, 4^height ≤ (L p).selected.length)
    (hKeyRows : ∀ p (j : Fin (L p).selected.length), mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      ((L p).copyIndex j).val 0+p.kind.resourceRows v ≤ keys.length)
    (hDigits : ∀ w ∈ keys, w.length ≤ 2)
    (hJob : ∀ p, roster[jobBase+p.jobOffset]? = some (distillationKeyRecords ((L p).distillationBank keys))) :
    ∃ R : TargetCCZAuxiliaryBank v jobBase height roster,
      ∀ (p : TargetCCZAuxPacket) (hLeaf : 0 < (L p).selected.length),
        R.packet p = targetLivePacket (preparationLeafPacket (L p) ⟨0,hLeaf⟩ p.row)
          (nativePreparedPacketKeys p.kind v ((L p).distillationBank keys) 0 height p.row) := by
  let head (p : TargetCCZAuxPacket) : Fin (L p).selected.length := ⟨0,(by positivity : 0 < 4^height).trans_le (hFit p)⟩
  let wires (p : TargetCCZAuxPacket) := List.ofFn fun r : Fin (p.kind.resourceRows v) => unary ((L p).wire (head p) r).val
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let firstKey (p : TargetCCZAuxPacket) := mbqcTerminalKeyIndex copies ((L p).copyIndex (head p)).val 0
  let digits (p : TargetCCZAuxPacket) := (keys.drop (firstKey p)).take (p.kind.resourceRows v)
  let tail (p : TargetCCZAuxPacket) := ((L p).distillationBank keys).drop 1
  have hBank (p : TargetCCZAuxPacket) : (L p).distillationBank keys = (tup (wires p),digits p) :: tail p := by
    have hPos : 0 < ((L p).distillationBank keys).length := by
      rw [(L p).distillationBank_length]
      exact (head p).isLt
    have hCons := List.drop_eq_getElem_cons hPos
    rw [List.drop_zero] at hCons
    have hHead : ((L p).distillationBank keys)[0] = (tup (wires p),digits p) := by
      simp only [PreparationLeafPlacement.distillationBank,List.getElem_ofFn]
      change (wireList (List.ofFn fun r => (L p).placement (head p,r)),digits p) = (tup (wires p),digits p)
      simp only [wireList,List.map_ofFn,Function.comp_def]
      rfl
    exact hCons.trans (congrArg (fun h => h :: tail p) hHead)
  have hJobFit (p : TargetCCZAuxPacket) : jobBase+p.jobOffset < roster.length :=
    (List.getElem?_eq_some_iff.mp (hJob p)).choose
  have hWidth (p : TargetCCZAuxPacket) : p.row.val*(3*7^v)+(3*7^v) ≤ (wires p).length := by
    rw [List.length_ofFn,← Nat.succ_mul]
    exact Nat.mul_le_mul_right (3*7^v) p.row.isLt
  let R : TargetCCZAuxiliaryBank v jobBase height roster :=
    { wires := wires
      rootDigits := digits
      tail := tail
      jobFits := hJobFit
      original := fun p => (List.getElem?_eq_some_iff.mp (hJob p)).choose_spec.trans (congrArg distillationKeyRecords (hBank p))
      wireFits := hWidth
      bankFits := fun p => by
        rw [← hBank p,(L p).distillationBank_length]
        exact hFit p
      rowFits := fun p => by
        rw [← hBank p]
        exact (L p).distillationBank_enough keys (hKeyRows p)
      digitFits := fun p => by
        rw [← hBank p]
        exact (L p).distillationBank_digits keys hDigits }
  refine ⟨R,?_⟩
  intro p hLeaf
  change tup [tup (((wires p).drop (p.row.val*(3*7^v))).take (3*7^v)),
    nativePacketKey (nativePreparedPacketKeys p.kind v ((tup (wires p),digits p) :: tail p) 0 height p.row)] = _
  rw [← hBank p,show tup (((wires p).drop (p.row.val*(3*7^v))).take (3*7^v)) =
    wireList (List.ofFn (preparationLeafPacket (L p) ⟨0,hLeaf⟩ p.row)) from preparationLeafPacket_code (L p) (head p) p.row]
  rfl

private theorem targetCCZAuxJob_bound (p : TargetCCZAuxPacket) : p.jobOffset < cczEvaluationJobs.length :=
  (List.getElem?_eq_some_iff.mp p.rosterKind).choose

/-- Address the actual target use auxiliary in the accepted global roster,
before the CCZ tree's node-local auxiliary jobs. -/
def targetCCZGlobalUseAuxJob (depth : ℕ) (before after : List PreparationTreeKind) (p : TargetCCZAuxPacket) :
    Fin (cczGlobalJobs depth before after).length :=
  ⟨before.length+p.jobOffset,by
    simp only [cczGlobalJobs,gatePreparationJobs,List.length_append]
    have := targetCCZAuxJob_bound p
    omega⟩

theorem targetCCZGlobalUseAuxJob_kind (depth : ℕ) (before after : List PreparationTreeKind) (p : TargetCCZAuxPacket) :
    (cczGlobalJobs depth before after)[targetCCZGlobalUseAuxJob depth before after p] = p.kind := by
  have h : (cczGlobalJobs depth before after)[(targetCCZGlobalUseAuxJob depth before after p).val]? = some p.kind := by
    simp only [cczGlobalJobs,targetCCZGlobalUseAuxJob,gatePreparationJobs,List.append_assoc]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (targetCCZAuxJob_bound p)]
    exact p.rosterKind
  rw [List.getElem?_eq_getElem (targetCCZGlobalUseAuxJob depth before after p).isLt,Option.some.injEq] at h
  exact h

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem transportedLeaf_selected {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k')
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans) :
    (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans).selected = L.selected := by
  cases h
  rfl

private theorem transportedLeaf_bank {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k') (keys : List Str)
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans) :
    (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans).distillationBank keys =
      L.distillationBank keys := by
  cases h
  rfl

private theorem transportedLeaf_keyWidth {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k') (keys : List Str)
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (hWidth : ∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+k.resourceRows v ≤ keys.length) :
    let R : PreparationLeafPlacement k' v base ambient sourceRounds plans := h ▸ L
    ∀ j : Fin R.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (R.copyIndex j).val 0+k'.resourceRows v ≤ keys.length := by
  cases h
  exact hWidth

/-- The original selected preparation geometry of a target auxiliary. -/
noncomputable def targetUseLeaf (p : TargetCCZAuxPacket) :
    PreparationLeafPlacement p.kind v P.base ambient P.sourceRounds P.plans :=
  let job := targetCCZGlobalUseAuxJob depth before after p
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  targetCCZGlobalUseAuxJob_kind depth before after p ▸ L

theorem targetUseLeaf_nonempty (p : TargetCCZAuxPacket) : 0 < (P.targetUseLeaf p).selected.length := by
  let jobs := cczGlobalJobs depth before after
  let job := targetCCZGlobalUseAuxJob depth before after p
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hCount : L.selected.length = jobs[job].realCopies depth :=
    preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hK := targetCCZGlobalUseAuxJob_kind depth before after p
  have hTransport : (P.targetUseLeaf p).selected = L.selected := transportedLeaf_selected hK L
  rw [hTransport,hCount,show jobs[job] = p.kind from hK]
  cases p <;> simp only [TargetCCZAuxPacket.kind,PreparationTreeKind.realCopies,PreparationTreeKind.arity] <;> positivity

/-- The fourteen-job target region supplies the exact original auxiliary
records, before any target feedback modifies their physical pads. -/
theorem targetAuxiliaryBank_exists (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) :
    ∃ R : TargetCCZAuxiliaryBank v before.length depth P.roster,
      ∀ (p : TargetCCZAuxPacket) (hLeaf : 0 < (P.targetUseLeaf p).selected.length),
        R.packet p = targetLivePacket (preparationLeafPacket (P.targetUseLeaf p) ⟨0,hLeaf⟩ p.row)
          (nativePreparedPacketKeys p.kind v ((P.targetUseLeaf p).distillationBank P.keys) 0 depth p.row) := by
  let jobs := cczGlobalJobs depth before after
  let job := targetCCZGlobalUseAuxJob depth before after
  let L (p : TargetCCZAuxPacket) := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit (job p)
  have hFit (p : TargetCCZAuxPacket) : 4^depth ≤ (P.targetUseLeaf p).selected.length := by
    have hK := targetCCZGlobalUseAuxJob_kind depth before after p
    have hCount : (L p).selected.length = jobs[job p].realCopies depth :=
      preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
        P.tapes P.keys P.tapes_length P.dataFits P.keysFit (job p)
    have hNot : p.kind ≠ .ccz := by cases p <;> simp [TargetCCZAuxPacket.kind]
    have hC : (P.targetUseLeaf p).selected.length = (L p).selected.length := by
      exact congrArg List.length (transportedLeaf_selected hK (L p))
    rw [hC,hCount,show jobs[job p] = p.kind from hK,PreparationTreeKind.realCopies_of_four _ _ hNot]
  have hKeys (p : TargetCCZAuxPacket) (j : Fin (P.targetUseLeaf p).selected.length) :
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 P.sourceRounds P.plans) ((P.targetUseLeaf p).copyIndex j).val 0+
        p.kind.resourceRows v ≤ P.keys.length := by
    have hWidth := preparationRosterLeafPlacement_keyWidth v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit (job p)
    have hK := targetCCZGlobalUseAuxJob_kind depth before after p
    exact transportedLeaf_keyWidth hK P.keys (L p) hWidth j
  have hJob (p : TargetCCZAuxPacket) : P.roster[before.length+p.jobOffset]? =
      some (distillationKeyRecords ((P.targetUseLeaf p).distillationBank P.keys)) := by
    have hp := preparationRosterLeafPlacement_at v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit (job p)
    have hAt : P.roster[before.length+p.jobOffset]? = some (distillationKeyRecords ((L p).distillationBank P.keys)) := by
      exact hp.trans (congrArg some ((L p).distillationBank_encode P.keys).symm)
    rw [hAt]
    have hK := targetCCZGlobalUseAuxJob_kind depth before after p
    exact congrArg some (congrArg distillationKeyRecords (transportedLeaf_bank hK P.keys (L p)).symm)
  exact targetCCZAuxiliary_fromLeaves P.targetUseLeaf P.keys P.roster hFit hKeys hDigits hJob

end TriorthogonalCCZ.CCZGlobalPreparationLayout

end QSampVerif
