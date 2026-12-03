import Theorems.Lem_QSampVerif_RSPNativeMarkedFormatterComposition

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativeTapeTemplate NativePacket
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem scheduledSlot_off_formatterBase {rounds w : ℕ}
    (P : Prover) (base : ℕ) (i : Fin rounds) (b : Bool)
    (r : Fin (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat)) w)) :
    let reserved := (2*rounds)*(w+P.size+4)
    arenaTail P.n rounds (base+reserved) (scheduledProgramSlot P base w i b r) ∉
      Set.range (markedFormatterBaseWire P.n rounds base reserved) := by
  intro reserved
  rintro ⟨j,hj⟩
  have he := congrArg Fin.val ((arenaTail P.n rounds (base+reserved)).injective hj)
  change j.val = (scheduledProgramSlot P base w i b r).val at he
  have hSlot := scheduledProgramSlot_afterPrefix P base w i b r
  have hJ := j.isLt
  omega

/-- The current attempt leaves all other scheduled reply slots unchanged.
Its own second-response slot is preserved up through extraction. -/
theorem scheduledMarkedAttempt_beforeSecond_slotFiber {rounds cap time : ℕ} {f : Str → Str} {H : Type*} [DecidableEq H]
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (i j : Fin rounds) (b : Bool) (hOther : (j,b) ≠ (i,false)) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base + reserved
    let area := arenaWidth P.n rounds extra
    let before := markedFormatterBaseWire P.n rounds base reserved
    let wire := (scheduledProgramSlot P base W j b).trans (arenaTail P.n rounds extra)
    ∀ (format : PlacedMarkedFormat i before) (anchor : Fin 9)
      (read : (Fin (programSlotWidth (markedOriginalStep P (2*j.val+b.toNat)) W) → Bool) → H) (h : H)
      (ψ : QState area),
      let A := scheduledMarkedAttempt (time := time) P base M hWidth i format.circuit anchor
      markedHistoryFiber (fun x => read (x ∘ wire)) h (A.beforeSecond i ψ) =
        A.beforeSecond i (markedHistoryFiber (fun x => read (x ∘ wire)) h ψ) := by
  intro W reserved extra area before wire format anchor read h ψ A
  apply MarkedRuntimeAttempt.beforeSecond_historyFiber A i wire read h _ _ _ ψ
  · exact scheduledProgramSlot_off_placedReply (time := time) P base M hWidth j i b false hOther
  · intro k
    exact arenaTail_off_attempt P.n rounds extra i (scheduledProgramSlot P base W j b k)
  · intro l hl g hg u hu k he
    rcases format.localTarget l hl g hg u hu with hBase | hCurrent
    · exact scheduledSlot_off_formatterBase P base j b k (he.symm ▸ hBase)
    · exact arenaTail_off_attempt P.n rounds extra i (scheduledProgramSlot P base W j b k) (he.symm ▸ hCurrent)

/-- A complete different attempt preserves the full private prepass
word, including loader scratch and raw report banks, of the chosen reply. -/
theorem scheduledMarkedAttempt_slotFiber {rounds cap time : ℕ} {f : Str → Str} {H : Type*} [DecidableEq H]
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (i j : Fin rounds) (b : Bool) (hOther : j ≠ i) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base + reserved
    let area := arenaWidth P.n rounds extra
    let before := markedFormatterBaseWire P.n rounds base reserved
    let wire := (scheduledProgramSlot P base W j b).trans (arenaTail P.n rounds extra)
    ∀ (format : PlacedMarkedFormat i before) (anchor : Fin 9)
      (read : (Fin (programSlotWidth (markedOriginalStep P (2*j.val+b.toNat)) W) → Bool) → H) (h : H)
      (ψ : QState area),
      let A := scheduledMarkedAttempt (time := time) P base M hWidth i format.circuit anchor
      markedHistoryFiber (fun x => read (x ∘ wire)) h (runLayered (A.circuit i) ψ) =
        runLayered (A.circuit i) (markedHistoryFiber (fun x => read (x ∘ wire)) h ψ) := by
  intro W reserved extra area before wire format anchor read h ψ A
  apply MarkedRuntimeAttempt.circuit_historyFiber A i wire read h _ _ _ _ ψ
  · exact scheduledProgramSlot_off_placedReply (time := time) P base M hWidth j i b false (hOther ∘ congrArg Prod.fst)
  · exact scheduledProgramSlot_off_placedReply (time := time) P base M hWidth j i b true (hOther ∘ congrArg Prod.fst)
  · intro k
    exact arenaTail_off_attempt P.n rounds extra i (scheduledProgramSlot P base W j b k)
  · intro l hl g hg u hu k he
    rcases format.localTarget l hl g hg u hu with hBase | hCurrent
    · exact scheduledSlot_off_formatterBase P base j b k (he.symm ▸ hBase)
    · exact arenaTail_off_attempt P.n rounds extra i (scheduledProgramSlot P base W j b k) (he.symm ▸ hCurrent)

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
