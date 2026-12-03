import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory
import Theorems.Lem_QSampVerif_ProtocolTargetRosterWire

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode

/-- Relabel the same original addressed preparation jobs when exposing
one tree's block inside the whole chronological roster. -/
def transportPreparedRosterAddress {v depth : ℕ} {jobs actual : List PreparationTreeKind} (h : jobs = actual) :
    PreparedRosterAddress v depth jobs ≃ PreparedRosterAddress v depth actual :=
  Equiv.cast (congrArg (PreparedRosterAddress v depth) h)

@[simp] theorem transportPreparedRosterAddress_job {v depth : ℕ} {jobs actual : List PreparationTreeKind} (h : jobs = actual)
    (a : PreparedRosterAddress v depth jobs) :
    (transportPreparedRosterAddress h a).1.val = a.1.val := by
  cases h
  rfl

@[simp] theorem transportPreparedRosterAddress_coordinates {v depth : ℕ} {jobs actual : List PreparationTreeKind} (h : jobs = actual)
    (a : PreparedRosterAddress v depth jobs) :
    (transportPreparedRosterAddress h a).2.1.val = a.2.1.val ∧
      (transportPreparedRosterAddress h a).2.2.val = a.2.2.val := by
  cases h
  exact ⟨rfl,rfl⟩

namespace LivePreparedRoster

/-- The same live chart may use an equal spelling of the original
roster and the same chronological job boundary. -/
def transport {v depth logical before after : ℕ} {jobs actual : List PreparationTreeKind}
    (h : jobs = actual) (hCut : before = after) (live : LivePreparedRoster v depth logical before jobs) :
    LivePreparedRoster v depth logical after actual :=
  ⟨live.place.trans (transportPreparedRosterAddress h).toEmbedding,fun i j => by
    have hBefore := live.earlier i j
    simpa only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,transportPreparedRosterAddress_job,← hCut]⟩

theorem transport_rows {v depth logical before after ambient : ℕ} {jobs actual : List PreparationTreeKind}
    (h : jobs = actual) (hCut : before = after) (live : LivePreparedRoster v depth logical before jobs)
    (first : PreparedRosterAddress v depth jobs ↪ Fin ambient) (second : PreparedRosterAddress v depth actual ↪ Fin ambient)
    (hWire : ∀ a, first a = second (transportPreparedRosterAddress h a))
    (key : Fin logical → Pad (Positions v)) :
    (live.transport h hCut).rows second key = live.rows first key := by
  apply congrArg List.ofFn
  funext q
  apply congrArg (fun f => targetLivePacket f (key q))
  funext j
  exact (hWire (live.place (q,j))).symm

end LivePreparedRoster

/-- The physical coordinate is stable across equal accepted rosters even
when the root's layout indexes its own block explicitly. -/
theorem preparationRosterWire_transport (v depth ambient : ℕ) {jobs actual : List PreparationTreeKind}
    (hJobs : jobs = actual)
    (bits₁ base₁ rounds₁ bits₂ base₂ rounds₂ : ℕ) (π₁ π₂ : Equiv.Perm (Fin (3*7^v)))
    (tapes₁ keys₁ tapes₂ keys₂ : List Str)
    (hLen₁ : jobs.length = tapes₁.length) (hLen₂ : actual.length = tapes₂.length)
    (hData₁ : base₁+mbqcPlanVertices (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁) ≤ ambient)
    (hData₂ : base₂+mbqcPlanVertices (preparationRosterPlans v depth bits₂ π₂ actual tapes₂) ≤ ambient)
    (hKeys₁ : ((mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₁.length)
    (hKeys₂ : ((mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ actual tapes₂)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₂.length) :
    let roster₁ := preparationSelectedRosterBank v base₁ jobs (preparationRosterRevealRows v depth bits₁ π₁ jobs tapes₁)
      (mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)) keys₁
    let roster₂ := preparationSelectedRosterBank v base₂ actual (preparationRosterRevealRows v depth bits₂ π₂ actual tapes₂)
      (mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ actual tapes₂)) keys₂
    roster₁ = roster₂ →
    ∀ a, preparationRosterWirePlacement v depth bits₁ base₁ ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ a =
      preparationRosterWirePlacement v depth bits₂ base₂ ambient rounds₂ π₂ actual tapes₂ keys₂ hLen₂ hData₂ hKeys₂
        (transportPreparedRosterAddress hJobs a) := by
  subst actual
  intro roster₁ roster₂ hRoster a
  apply DFunLike.congr_fun (preparationRosterWirePlacement_eq_of_roster v depth ambient jobs
      bits₁ base₁ rounds₁ bits₂ base₂ rounds₂ π₁ π₂ tapes₁ keys₁ tapes₂ keys₂
      hLen₁ hLen₂ hData₁ hData₂ hKeys₁ hKeys₂ hRoster) a

end QSampVerif
