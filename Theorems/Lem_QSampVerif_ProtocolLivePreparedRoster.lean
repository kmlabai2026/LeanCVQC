import Theorems.Lem_QSampVerif_ProtocolSelectedJobSeparation

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

/-- Live target wires retain their distinct original prepared addresses.
Every live packet after a gate prefix lies in an already used roster job. -/
structure LivePreparedRoster (v depth logical before : ℕ) (jobs : List PreparationTreeKind) where
  place : Fin logical × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs
  earlier (i : Fin logical) (j : Fin (3*7^v)) : (place (i,j)).1.val < before

namespace LivePreparedRoster

variable {v depth logical before after writes : ℕ} {jobs : List PreparationTreeKind}

private noncomputable def replacementAt
    (live : LivePreparedRoster v depth logical before jobs) (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs) (i : Fin logical) (j : Fin (3*7^v)) :
    PreparedRosterAddress v depth jobs := by
  classical
  exact if h : ∃ r, operands r = i then fresh (h.choose,j) else live.place (i,j)

/-- Replace only the actual operand slots by the fresh surviving packets.
The global address chart stays injective and advances to the next
chronological roster prefix. -/
noncomputable def replace (live : LivePreparedRoster v depth logical before jobs)
    (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hBefore : before ≤ after)
    (hNew : ∀ r : Fin writes × Fin (3*7^v), before ≤ (fresh r).1.val ∧ (fresh r).1.val < after) :
    LivePreparedRoster v depth logical after jobs := by
  classical
  refine ⟨⟨fun p => replacementAt live operands fresh p.1 p.2,?_⟩,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    change replacementAt live operands fresh i j = replacementAt live operands fresh i' j' at h
    unfold replacementAt at h
    by_cases hi : ∃ r, operands r = i
    · by_cases hi' : ∃ r, operands r = i'
      · rw [dif_pos hi,dif_pos hi'] at h
        have hp := fresh.injective h
        exact Prod.ext (hi.choose_spec.symm.trans ((congrArg (fun p => operands p.1) hp).trans hi'.choose_spec))
          (congrArg (fun p : Fin writes × Fin (3*7^v) => p.2) hp)
      · rw [dif_pos hi,dif_neg hi'] at h
        have hJob := congrArg (fun p : PreparedRosterAddress v depth jobs => p.1.val) h
        have hOld := live.earlier i' j'
        have hNew' := (hNew (hi.choose,j)).1
        omega
    · by_cases hi' : ∃ r, operands r = i'
      · rw [dif_neg hi,dif_pos hi'] at h
        have hJob := congrArg (fun p : PreparedRosterAddress v depth jobs => p.1.val) h
        have hOld := live.earlier i j
        have hNew' := (hNew (hi'.choose,j')).1
        omega
      · rw [dif_neg hi,dif_neg hi'] at h
        exact live.place.injective h
  · intro i j
    change (replacementAt live operands fresh i j).1.val < after
    unfold replacementAt
    split
    · rename_i hi
      exact (hNew (hi.choose,j)).2
    · exact (live.earlier i j).trans_le hBefore

/-- Each successful write lands back at its original logical operand
slot in exactly the new packet's coordinate order. -/
theorem replace_written (live : LivePreparedRoster v depth logical before jobs)
    (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hBefore : before ≤ after)
    (hNew : ∀ r : Fin writes × Fin (3*7^v), before ≤ (fresh r).1.val ∧ (fresh r).1.val < after)
    (r : Fin writes) (j : Fin (3*7^v)) :
    (live.replace operands fresh hBefore hNew).place (operands r,j) = fresh (r,j) := by
  classical
  have hr : ∃ t, operands t = operands r := ⟨r,rfl⟩
  change replacementAt live operands fresh (operands r) j = _
  unfold replacementAt
  rw [dif_pos hr,operands.injective hr.choose_spec]

/-- Logical slots outside this gate keep their exact physical records. -/
theorem replace_kept (live : LivePreparedRoster v depth logical before jobs)
    (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hBefore : before ≤ after)
    (hNew : ∀ r : Fin writes × Fin (3*7^v), before ≤ (fresh r).1.val ∧ (fresh r).1.val < after)
    (i : Fin logical) (j : Fin (3*7^v)) (hi : ∀ r, operands r ≠ i) :
    (live.replace operands fresh hBefore hNew).place (i,j) = live.place (i,j) := by
  classical
  change replacementAt live operands fresh i j = _
  unfold replacementAt
  exact dif_neg (fun ⟨r,hr⟩ => hi r hr)

end LivePreparedRoster

end QSampVerif
