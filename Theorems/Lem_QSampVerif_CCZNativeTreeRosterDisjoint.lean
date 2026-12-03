import Theorems.Lem_QSampVerif_CCZNativeTreeTargetHandoff
import Theorems.Lem_QSampVerif_ProtocolTargetRosterWire

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after before' after' : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')

def globalRosterWires : PreparedRosterAddress v depth (cczGlobalJobs depth before after) ↪ Fin ambient :=
  preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit

private theorem rosterAddress_cast_val {jobs jobs' : List PreparationTreeKind} (h : jobs' = jobs)
    (a : PreparedRosterAddress v depth jobs') :
    let b := cast (congrArg (PreparedRosterAddress v depth) h) a
    b.1.val = a.1.val ∧ b.2.1.val = a.2.1.val ∧ b.2.2.val = a.2.2.val := by
  subst jobs'
  exact ⟨rfl,rfl,rfl⟩

/-- The decoded physical wire is insensitive to how the same original
roster is split into the prefix and suffix of a particular CCZ root. -/
theorem globalRosterWires_eq_of_roster
    (hJobs : cczGlobalJobs depth before' after' = cczGlobalJobs depth before after) (hRoster : Q.roster = P.roster)
    (a : PreparedRosterAddress v depth (cczGlobalJobs depth before' after')) :
    Q.globalRosterWires a = P.globalRosterWires
      (cast (congrArg (PreparedRosterAddress v depth) hJobs) a) := by
  let b := cast (congrArg (PreparedRosterAddress v depth) hJobs) a
  obtain ⟨hJob,hLeaf,hRow⟩ := rosterAddress_cast_val hJobs a
  obtain ⟨f,_,hf⟩ := preparationRosterWireFromRecord_polytime
  have ha := hf v depth Q.bits Q.base ambient Q.sourceRounds Q.π (cczGlobalJobs depth before' after')
    Q.tapes Q.keys Q.tapes_length Q.dataFits Q.keysFit a
  have hb := hf v depth P.bits P.base ambient P.sourceRounds P.π (cczGlobalJobs depth before after)
    P.tapes P.keys P.tapes_length P.dataFits P.keysFit b
  change f (tup [unary a.1.val,unary a.2.1.val,unary a.2.2.val,tup Q.roster]) = unary (Q.globalRosterWires a).val at ha
  change f (tup [unary b.1.val,unary b.2.1.val,unary b.2.2.val,tup P.roster]) = unary (P.globalRosterWires b).val at hb
  rw [hRoster,← hJob,← hLeaf,← hRow] at ha
  apply Fin.ext
  simpa only [unary,List.length_replicate] using congrArg List.length (ha.symm.trans hb)

private theorem range_place_job (w : Fin ambient) (hw : w ∈ Set.range P.place) :
    ∃ a : PreparedRosterAddress v depth (cczGlobalJobs depth before after),
      before.length ≤ a.1.val ∧ a.1.val < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length ∧
      P.globalRosterWires a = w := by
  obtain ⟨⟨p,q⟩,rfl⟩ := hw
  let a := cczTreePreparedAddress v depth before after (p,q)
  have h := treePreparedAddress_between (before := before) (after := after) (v := v) p q
  exact ⟨a,h.1,h.2,rfl⟩

/-- Disjoint original gate-roster intervals have disjoint actual
physical tree blocks, even under different private root selections. -/
theorem trees_disjoint_of_roster
    (hJobs : cczGlobalJobs depth before' after' = cczGlobalJobs depth before after) (hRoster : Q.roster = P.roster)
    (hSeparated : before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length ≤ before'.length ∨
      before'.length+(gatePreparationJobs (cczDistillationNodes depth) true).length ≤ before.length) :
    Disjoint (Set.range P.place) (Set.range Q.place) := by
  apply Set.disjoint_left.mpr
  intro w hp hq
  obtain ⟨a,hLow,hHigh,ha⟩ := P.range_place_job w hp
  obtain ⟨b,hLow',hHigh',hb⟩ := Q.range_place_job w hq
  have hAddress := P.globalRosterWires.injective (ha.trans (hb.symm.trans (P.globalRosterWires_eq_of_roster Q hJobs hRoster b)))
  have hIndex := (congrArg (fun c : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => c.1.val)
    hAddress).trans (rosterAddress_cast_val hJobs b).1
  rcases hSeparated with left | right <;> omega

/-- Each frozen Section 11 CCZ gate also stays in its original roster
interval, so it has no overlap with a different Section 10 tree bank. -/
theorem tree_disjoint_frozen_of_roster
    (hJobs : cczGlobalJobs depth before' after' = cczGlobalJobs depth before after) (hRoster : Q.roster = P.roster)
    (hSeparated : before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length ≤ before'.length ∨
      before'.length+(gatePreparationJobs (cczDistillationNodes depth) true).length ≤ before.length)
    (hDepth : 0 < depth) (first : ℕ) (s : NativeCCZKeyState v) :
    Disjoint (Set.range P.place) (targetFrozenCCZWires Q hDepth first s) := by
  apply Set.disjoint_left.mpr
  intro w hp hq
  obtain ⟨a,hLow,hHigh,ha⟩ := P.range_place_job w hp
  obtain ⟨b,hLow',hHigh',hb⟩ := targetFrozenCCZWires_between Q hDepth first s w hq
  change Q.globalRosterWires b = w at hb
  have hAddress := P.globalRosterWires.injective (ha.trans (hb.symm.trans (P.globalRosterWires_eq_of_roster Q hJobs hRoster b)))
  have hIndex := (congrArg (fun c : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => c.1.val)
    hAddress).trans (rosterAddress_cast_val hJobs b).1
  rcases hSeparated with left | right <;> omega

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
