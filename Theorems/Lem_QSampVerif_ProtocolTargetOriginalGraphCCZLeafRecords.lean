import Theorems.Lem_QSampVerif_ProtocolGraphOriginalCCZLeafKeys
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadProjection
import Theorems.Lem_QSampVerif_ProtocolCCZForestInputPads
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourBank

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection MBQCPadWord
open HNTest.NativeMeasurement.FourRosterReplay CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolPreparationJobs

private abbrev Roots (jobs : List PreparationTreeKind) := Fin (cczRootJobIndices jobs).length
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : Rows v d jobs // ¬jobs[a.1.1] ≠ .ccz}
private abbrev Letter := ZMod 2 × ZMod 2

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = Jobs lam C)

def OriginalCCZForestLeafKeys : Type := Roots R.jobs → Fin (14^depth) → RegisterKeys v 3

noncomputable instance : Fintype R.OriginalCCZForestLeafKeys := by
  letI : Fintype (Pad (Positions v)) := Fintype.ofEquiv _ (padComponents (Positions v))
  letI : Fintype (RegisterKeys v 3) := Pi.instFintype
  letI : Fintype (Fin (14^depth) → RegisterKeys v 3) := Pi.instFintype
  exact Pi.instFintype

/-- Put the independent original selected graph-pad rows into the actual forest's initial live ledger. -/
def originalGraphCCZLeafKeyEquiv : (CCZRows v depth (Jobs lam C) → Letter) ≃ R.OriginalCCZForestLeafKeys :=
  (originalCCZRosterGraphLeafKeys v depth (Jobs lam C)).trans
    (Equiv.arrowCongr (finCongr (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)) (Equiv.refl _))

private theorem replayCCZLeafPad (k : PreparationTreeKind) (hk : k = .ccz)
    (v : ℕ) (bank : List (Str × List Str)) (first : ℕ) (r : Fin 3) :
    let row := Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r
    nativePreparedPacketKeys k v bank first 0 row = k.binaryResourcePads v (terminalDistillationLeaves bank first) row := by
  subst k
  change distillationReplayPacketKey (PreparationTreeKind.ccz.distillationOrientation v) bank first 0 _ = _
  rw [← PreparationTreeKind.binaryResourcePads_replayed,distillationReplayKey_leaf]

private theorem replayCCZLeafPad_kind (kind k : PreparationTreeKind) (hk : kind = .ccz) (h : k = .ccz)
    (v : ℕ) (bank : List (Str × List Str)) (first : ℕ) (r : Fin 3) :
    nativePreparedPacketKeys kind v bank first 0 (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) =
      nativePreparedPacketKeys k v bank first 0 (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r) := by
  subst kind k
  rfl

theorem originalCCZForestLeaf_atRoster (i : Roots (Jobs lam C)) (l : Fin (14^depth)) (r : Fin 3) :
    let e : Roots (Jobs lam C) ≃ Roots R.jobs := finCongr (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)
    let j := originalCCZRosterJobIndex (Jobs lam C) i
    let row := Fin.cast (congrArg PreparationTreeKind.logicalWires (originalCCZRosterJobIndex_kind i).symm) r
    R.originalCCZForestLeaf B hJobs (e i) l r =
      (Jobs lam C)[j].binaryResourcePads v (terminalDistillationLeaves (B.originalPreparationBank j) l.val) row := by
  intro e j row
  let u := R.rootAt (e i)
  let P := R.originalCCZReplayBlock B hJobs (e i)
  let a := cczGlobalLeafJob depth u.before u.after
  let o := P.originalPacketKey (.inl (l,r)) B.keyDigits
  have hIndex : a.val = j.val := by
    have hu : (cczRootJobIndices R.jobs)[(e i).val]? = some u.before.length :=
      (List.getElem?_eq_getElem (e i).isLt).trans (congrArg some u.prefixLength.symm)
    have hj : (cczRootJobIndices (Jobs lam C))[i.val]? = some j.val := List.getElem?_eq_getElem i.isLt
    change (cczRootJobIndices R.jobs)[i.val]? = some u.before.length at hu
    have hh := congrArg (fun jobs => (cczRootJobIndices jobs)[i.val]?) hJobs
    exact Option.some.inj (hu.symm.trans (hh.trans hj))
  have hRecord : P.roster[o.job.val]? = some (distillationKeyRecords o.bank) :=
    (List.getElem?_eq_getElem o.job.isLt).trans (congrArg some o.jobRecord)
  have hSame : P.roster = B.roster := B.originalCCZBlock_roster (hJobs.symm.trans u.jobsEq)
  have hRecord' : B.roster[j.val]? = some (distillationKeyRecords o.bank) := by
    change P.roster[a.val]? = some (distillationKeyRecords o.bank) at hRecord
    exact (congrArg₂ (fun (rs : List Str) (i : ℕ) => rs[i]?) hSame hIndex).symm.trans hRecord
  have hBank : o.bank = B.originalPreparationBank j :=
    distillationKeyRecords_injective (Option.some.inj (hRecord'.symm.trans (B.originalPreparationBank_at j)))
  have hLayoutKind : (cczGlobalJobs depth u.before u.after)[a] = .ccz := cczGlobalLeafJob_kind depth u.before u.after
  have hKind : (Jobs lam C)[j] = .ccz := originalCCZRosterJobIndex_kind i
  change nativePreparedPacketKeys _ v o.bank l.val 0 (Fin.cast (congrArg PreparationTreeKind.logicalWires hLayoutKind.symm) r) = _
  rw [hBank]
  exact (replayCCZLeafPad_kind _ _ hLayoutKind hKind v (B.originalPreparationBank j) l.val r).trans
    (replayCCZLeafPad _ hKind v (B.originalPreparationBank j) l.val r)

/-- The unopened CCZ part of the actual post-graph replay has the same packet keys at each original tree leaf. -/
theorem originalGraphCCZLeafKeyEquiv_recorded {gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) :
    let F := B.fourReplay gates reports hSlots
    R.originalGraphCCZLeafKeyEquiv hJobs
      (originalRosterSelectedGraphPadSplit v depth (Jobs lam C) F.originalRosterSelectedGraphPadTable).2 =
      R.originalCCZForestLeaf B hJobs := by
  intro F
  let e : Roots (Jobs lam C) ≃ Roots R.jobs := finCongr (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)
  funext u l r
  obtain ⟨i,rfl⟩ := e.surjective u
  let j := originalCCZRosterJobIndex (Jobs lam C) i
  let k := (Jobs lam C)[j]
  let row := Fin.cast (congrArg PreparationTreeKind.logicalWires (originalCCZRosterJobIndex_kind i).symm) r
  let q := (originalRosterSelectedGraphPadSplit v depth (Jobs lam C) F.originalRosterSelectedGraphPadTable).2
  have hData : F.originalLeafPads j l.val = terminalDistillationLeaves (B.originalPreparationBank j) l.val := rfl
  have hPad : (originalCCZRosterGraphLeafKeys v depth (Jobs lam C) q i l r) = k.binaryResourcePads v (F.originalLeafPads j l.val) row := by
    apply (padComponents (Positions v)).symm.injective
    apply Prod.ext <;> funext w
    · exact congrArg Prod.fst (originalCCZRosterGraphLeafKeys_apply q i l r w)
    · exact congrArg Prod.snd (originalCCZRosterGraphLeafKeys_apply q i l r w)
  have hLeft : R.originalGraphCCZLeafKeyEquiv hJobs q (e i) l r = originalCCZRosterGraphLeafKeys v depth (Jobs lam C) q i l r := by
    change originalCCZRosterGraphLeafKeys v depth (Jobs lam C) q (e.symm (e i)) l r = _
    rw [e.symm_apply_apply]
  exact (hLeft.trans (hPad.trans (congrArg (fun data => k.binaryResourcePads v data row) hData))).trans
    (R.originalCCZForestLeaf_atRoster B hJobs i l r).symm

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
