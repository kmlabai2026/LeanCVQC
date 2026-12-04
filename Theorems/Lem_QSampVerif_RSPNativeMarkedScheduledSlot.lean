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

/-- The protected original seed and a future reply loader can be
conditioned on together across every earlier scheduled attempt. -/
theorem scheduledPrefix_slotBase_support {rounds cap time privateWidth : ℕ} {f : Str → Str}
    {U H J : Type*} [DecidableEq H] [DecidableEq J] (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (future : Fin rounds) (b : Bool)
    (work : Fin rounds → Fin privateWidth ↪ Fin base) (seed : U → Fin base)
    (hOff : ∀ i j, seed j ∉ Set.range (work i)) (readBase : (U → Bool) → H)
    (readSlot : (Fin (programSlotWidth (markedOriginalStep P (2*future.val+b.toNat))
      (Padded.width M.toTM2ComputableAux cap time)) → Bool) → J) (valid : H × J → Prop) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let slotWire := (scheduledProgramSlot P base W future b).trans (arenaTail P.n rounds extra)
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire))
      (anchors : Fin rounds → Fin 9) (prepass : Layered area),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchors i)
    let inspect (x : Qubits area) := (readBase (x ∘ baseWire ∘ seed),readSlot (x ∘ slotWire))
    (∀ x, runLayered prepass (zeroState area) x ≠ 0 → valid (inspect x)) →
    ∀ t ≤ future.val, ∀ x, MarkedRuntimeAttempt.prefixState A prepass t x ≠ 0 → valid (inspect x) := by
  intro W reserved extra area baseWire slotWire formats anchors prepass A inspect hValid t ht
  induction t with
  | zero => exact hValid
  | succ t ih =>
    have ht' : t < future.val := ht
    let i : Fin rounds := ⟨t,ht'.trans future.isLt⟩
    have hi : i ≠ future := fun h => ht'.ne (congrArg Fin.val h)
    let fmt := (formats i).inBank (show Set.range ((work i).trans baseWire) ⊆ Set.range baseWire from by
      rintro u ⟨k,rfl⟩
      exact ⟨work i k,rfl⟩)
    have hLeft (a : H) (ψ : QState area) :
        markedHistoryFiber (fun x => readBase (x ∘ baseWire ∘ seed)) a (runLayered ((A i).circuit i) ψ) =
        runLayered ((A i).circuit i) (markedHistoryFiber (fun x => readBase (x ∘ baseWire ∘ seed)) a ψ) :=
      scheduledMarkedAttempt_baseFiber (time := time) P base M hWidth i (work i) seed (hOff i) readBase a
        (formats i) (anchors i) ψ
    have hRight (a : J) (ψ : QState area) :
        markedHistoryFiber (fun x => readSlot (x ∘ slotWire)) a (runLayered ((A i).circuit i) ψ) =
        runLayered ((A i).circuit i) (markedHistoryFiber (fun x => readSlot (x ∘ slotWire)) a ψ) :=
      scheduledMarkedAttempt_slotFiber (time := time) P base M hWidth i future b hi.symm fmt (anchors i) readSlot a ψ
    have hTogether (v : H × J) :
        markedHistoryFiber inspect v (runLayered ((A i).circuit i) (MarkedRuntimeAttempt.prefixState A prepass t)) =
        runLayered ((A i).circuit i) (markedHistoryFiber inspect v (MarkedRuntimeAttempt.prefixState A prepass t)) := by
      obtain ⟨a,b⟩ := v
      exact runLayered_historyFiber_pair _ _ _ a b (hLeft a) (hRight b) _
    have hStep : MarkedRuntimeAttempt.prefixState A prepass (t+1) =
        runLayered ((A i).circuit i) (MarkedRuntimeAttempt.prefixState A prepass t) :=
      MarkedRuntimeAttempt.prefixState_succ A prepass t i.isLt
    rw [hStep]
    exact historySupport_of_commutes _ inspect valid _ hTogether (ih ht'.le)

/-- The protected source tape can be fixed before or after executing
the literal prefix, including an arbitrary entangled input amplitude. -/
theorem scheduledPrefix_baseFiber {rounds cap time privateWidth : ℕ} {f : Str → Str}
    {U H : Type*} [DecidableEq H] (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (work : Fin rounds → Fin privateWidth ↪ Fin base) (seed : U → Fin base)
    (hOff : ∀ i j, seed j ∉ Set.range (work i)) (read : (U → Bool) → H) (h : H) (t : ℕ) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire))
      (anchors : Fin rounds → Fin 9) (ψ : QState area),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchors i)
    let inspect (x : Qubits area) := read (x ∘ baseWire ∘ seed)
    let word := MarkedRuntimeAttempt.prefixCircuit A [] t
    markedHistoryFiber inspect h (runLayered word ψ) = runLayered word (markedHistoryFiber inspect h ψ) := by
  intro W reserved area baseWire formats anchors ψ A inspect word
  let run (φ : QState area) (i : Fin rounds) := runLayered ((A i).circuit i) φ
  have hStep (i : Fin rounds) (φ : QState area) :
      markedHistoryFiber inspect h (run φ i) = run (markedHistoryFiber inspect h φ) i :=
    scheduledMarkedAttempt_baseFiber (time := time) P base M hWidth i (work i) seed (hOff i) read h
      (formats i) (anchors i) φ
  have hFold (indices : List (Fin rounds)) (φ : QState area) :
      markedHistoryFiber inspect h (indices.foldl run φ) = indices.foldl run (markedHistoryFiber inspect h φ) := by
    induction indices generalizing φ with
    | nil => rfl
    | cons i tail ih => rw [List.foldl_cons,List.foldl_cons,ih,hStep]
  change markedHistoryFiber inspect h (runLayered (MarkedRuntimeAttempt.prefixCircuit A [] t) ψ) =
    runLayered (MarkedRuntimeAttempt.prefixCircuit A [] t) (markedHistoryFiber inspect h ψ)
  rw [MarkedRuntimeAttempt.prefixCircuit_run_from,MarkedRuntimeAttempt.prefixCircuit_run_from]
  exact hFold _ ψ

/-- Before either literal reply, the protected source tape and its
own message slot satisfy the same joint condition as the prepass. -/
theorem scheduledBeforeReply_slotBase_support {rounds cap time privateWidth : ℕ} {f : Str → Str}
    {U H J : Type*} [DecidableEq H] [DecidableEq J] (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (b : Bool)
    (work : Fin rounds → Fin privateWidth ↪ Fin base) (seed : U → Fin base)
    (hOff : ∀ j k, seed k ∉ Set.range (work j)) (readBase : (U → Bool) → H)
    (readSlot : Qubits (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat))
      (Padded.width M.toTM2ComputableAux cap time)) → J) (valid : H × J → Prop) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let slot := (scheduledProgramSlot P base W i b).trans (arenaTail P.n rounds extra)
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire))
      (anchors : Fin rounds → Fin 9) (prepass : Layered area),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchors j)
    let inspect (x : Qubits area) := (readBase (x ∘ baseWire ∘ seed),readSlot (x ∘ slot))
    (∀ x, runLayered prepass (zeroState area) x ≠ 0 → valid (inspect x)) →
    let φ := MarkedRuntimeAttempt.prefixState A prepass i.val
    ∀ x, (if b then (A i).beforeSecond i φ else φ) x ≠ 0 → valid (inspect x) := by
  intro W reserved extra area baseWire slot formats anchors prepass A inspect hInitial φ
  have hPrior : ∀ x, φ x ≠ 0 → valid (inspect x) :=
    scheduledPrefix_slotBase_support (time := time) P base M hWidth i b work seed hOff readBase readSlot valid
      formats anchors prepass hInitial i.val le_rfl
  cases b with
  | false => exact hPrior
  | true =>
    let current := A i
    let body := (current.firstPorts.circuit rounds ++ current.formatRecord) ++
      placedCircuit (extra := extra) i current.second current.anchor
    have hRun (ψ : QState area) : runLayered body ψ = current.beforeSecond i ψ := by
      unfold body MarkedRuntimeAttempt.beforeSecond
      rw [show ∀ (u v : Layered area) (state : QState area), runLayered (u++v) state = runLayered v (runLayered u state) from
        fun _ _ _ => List.foldl_append ..]
      exact congrArg (runLayered (placedCircuit (extra := extra) i current.second current.anchor)) (List.foldl_append ..)
    let fmt := (formats i).inBank (show Set.range ((work i).trans baseWire) ⊆ Set.range baseWire from by
      rintro u ⟨k,rfl⟩
      exact ⟨work i k,rfl⟩)
    let left (x : Qubits area) := readBase (x ∘ baseWire ∘ seed)
    let right (x : Qubits area) := readSlot (x ∘ slot)
    have hLeft (h : H) (ψ : QState area) : markedHistoryFiber left h (runLayered body ψ) =
        runLayered body (markedHistoryFiber left h ψ) := by
      rw [hRun,hRun]
      exact scheduledMarkedAttempt_beforeSecond_baseFiber (time := time) P base M hWidth i (work i) seed (hOff i)
        readBase h (formats i) (anchors i) ψ
    have hRight (h : J) (ψ : QState area) : markedHistoryFiber right h (runLayered body ψ) =
        runLayered body (markedHistoryFiber right h ψ) := by
      rw [hRun,hRun]
      exact scheduledMarkedAttempt_beforeSecond_slotFiber (time := time) P base M hWidth i i true
        (fun h => Bool.false_ne_true (congrArg Prod.snd h).symm)
        fmt (anchors i) readSlot h ψ
    have hTogether (h : H × J) : markedHistoryFiber inspect h (runLayered body φ) =
        runLayered body (markedHistoryFiber inspect h φ) := by
      obtain ⟨a,b⟩ := h
      exact runLayered_historyFiber_pair body left right a b (hLeft a) (hRight b) φ
    change ∀ x, current.beforeSecond i φ x ≠ 0 → valid (inspect x)
    rw [← hRun]
    exact historySupport_of_commutes body inspect valid φ hTogether hPrior

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
