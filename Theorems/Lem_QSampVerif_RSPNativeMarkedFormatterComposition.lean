import Theorems.Lem_QSampVerif_RSPNativeMarkedPolicyRecord
import Theorems.Lem_QSampVerif_RSPNativeMarkedFreshWork

set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativeTapeTemplate
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

theorem priorAbortLoad_target_eq {n rounds extra : ℕ} (i : Fin rounds)
    {l : List (Instr (arenaWidth n rounds extra))} (hl : l ∈ priorAbortLoad n rounds extra i)
    {g : Instr (arenaWidth n rounds extra)} (hg : g ∈ l)
    {u : Fin (arenaWidth n rounds extra)} (hu : historyMixingWire g = some u) :
    priorAbortPort n rounds extra i = u := by
  unfold priorAbortLoad at hl
  split at hl
  · obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp hg
    exact Option.some.inj hu
  · cases hl

theorem priorAbortLoad_target_mem {n rounds extra : ℕ} (i : Fin rounds)
    {l : List (Instr (arenaWidth n rounds extra))} (hl : l ∈ priorAbortLoad n rounds extra i)
    {g : Instr (arenaWidth n rounds extra)} (hg : g ∈ l)
    {u : Fin (arenaWidth n rounds extra)} (hu : historyMixingWire g = some u) :
    u ∈ Set.range (attemptPlacement n rounds extra i) :=
  ⟨outcome n .priorAbort,priorAbortLoad_target_eq i hl hg hu⟩

/-- Loading the old abort carrier never writes the current extractor. -/
theorem priorAbortLoad_chartTarget_free {n rounds extra : ℕ} (i : Fin rounds) (j : Fin (regularTagWidth n)) :
    ∀ l ∈ priorAbortLoad n rounds extra i, ∀ g ∈ l,
      historyMixingWire g ≠ some (attemptPlacement n rounds extra i ((defect n).data j)) := by
  unfold priorAbortLoad
  split
  · intro l hl g hg he
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp hg
    have h : outcome n .priorAbort = (defect n).data j :=
      (attemptPlacement n rounds extra i).injective (Option.some.inj he)
    exact (kept n).outcomeOff .priorAbort (by decide) ⟨j,h.symm⟩
  · intro l hl
    cases hl

/-- A format stage confined to its designated private work bank and the
current attempt slot can be inserted into the literal chronology. -/
structure PlacedMarkedFormat {n rounds extra privateWidth : ℕ} (i : Fin rounds)
    (privateBank : Fin privateWidth ↪ Fin (arenaWidth n rounds extra)) where
  circuit : Layered (arenaWidth n rounds extra)
  localTarget : ∀ l ∈ circuit, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
    u ∈ Set.range privateBank ∨ u ∈ Set.range (attemptPlacement n rounds extra i)

namespace PlacedMarkedFormat

/-- A formatter can also be viewed in a containing private bank. -/
def inBank {n rounds extra smaller larger : ℕ} {i : Fin rounds}
    {small : Fin smaller ↪ Fin (arenaWidth n rounds extra)} {large : Fin larger ↪ Fin (arenaWidth n rounds extra)}
    (A : PlacedMarkedFormat i small) (hBank : Set.range small ⊆ Set.range large) : PlacedMarkedFormat i large where
  circuit := A.circuit
  localTarget l hl g hg u hu := (A.localTarget l hl g hg u hu).imp (fun he => hBank he) id

def append {n rounds extra privateWidth : ℕ} {i : Fin rounds}
    {privateBank : Fin privateWidth ↪ Fin (arenaWidth n rounds extra)}
    (A B : PlacedMarkedFormat i privateBank) : PlacedMarkedFormat i privateBank where
  circuit := A.circuit ++ B.circuit
  localTarget l hl g hg u hu :=
    (List.mem_append.mp hl).elim (fun ha => A.localTarget l ha g hg u hu) (fun hb => B.localTarget l hb g hg u hu)

/-- Preserve the literal old abort record while writing this attempt's
fresh carrier. -/
def abort {n rounds extra privateWidth : ℕ} (i : Fin rounds)
    (privateBank : Fin privateWidth ↪ Fin (arenaWidth n rounds extra)) : PlacedMarkedFormat i privateBank where
  circuit := priorAbortLoad n rounds extra i
  localTarget _ hl _ hg _ hu := Or.inr (priorAbortLoad_target_mem i hl hg hu)

private theorem workRange {m w privateWidth : ℕ} (work : Fin w ↪ Fin m) (privateBank : Fin privateWidth ↪ Fin m)
    (hWork : ∀ j, work j ∈ Set.range privateBank) : Set.range work ⊆ Set.range privateBank := by
  rintro u ⟨j,rfl⟩
  exact hWork j

/-- Place the two actual diagnosis and continuation programs alongside
the current local extraction. -/
noncomputable def diagnosis {n rounds extra privateWidth tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁)
    (privateBank : Fin privateWidth ↪ Fin (arenaWidth n rounds extra))
    (hWork₀ : ∀ j, P₀.work j ∈ Set.range privateBank) (hWork₁ : ∀ j, P₁.work j ∈ Set.range privateBank) :
    PlacedMarkedFormat i privateBank where
  circuit := S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁
  localTarget _ hl _ hg _ hu := by
    rcases S.programCircuit_target_mem i D C _ _ _ _ P₀ P₁ w₀ w₁ hl hg hu with h | h | h
    · exact Or.inl (workRange _ _ hWork₀ h)
    · exact Or.inl (workRange _ _ hWork₁ h)
    · exact Or.inr h

/-- Place the stopped-policy and selected-side program in its own
private work bank. -/
noncomputable def controls {n rounds extra privateWidth tape cap time : ℕ} {f : Str → Str}
    (i : Fin rounds) (port : Fin 3 ↪ Fin extra) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (P : ProgramLayout (arenaWidth n rounds extra) tape (Padded.width M.toTM2ComputableAux cap time))
    (w : Template tape) (privateBank : Fin privateWidth ↪ Fin (arenaWidth n rounds extra))
    (hWork : ∀ j, P.work j ∈ Set.range privateBank) : PlacedMarkedFormat i privateBank where
  circuit := markedPolicyProgramCircuit i port M P w
  localTarget _ hl _ hg _ hu :=
    (markedPolicyProgramCircuit_target_mem i port M P w hl hg hu).imp (fun h => workRange _ _ hWork h) id

end PlacedMarkedFormat

namespace MarkedReplyPorts

/-- Older copied G/B, failure, abort and label wires survive every
later original reply and formatter as protected spectators. -/
theorem scheduledMarkedAttempt_olderAuxFiber {rounds cap time privateWidth : ℕ} {f : Str → Str}
    {W H : Type*} [DecidableEq H] (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (i old : Fin rounds) (hOld : old ≠ i) (bank : Fin privateWidth ↪ Fin base)
    (wire : W → Fin (width P.n)) (hOff : ∀ j, wire j ∉ Set.range (proverCore P.n))
    (read : (W → Bool) → H) (h : H) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (format : PlacedMarkedFormat i (bank.trans baseWire)) (anchor : Fin 9)
      (ψ : QState (arenaWidth P.n rounds extra)),
    let A := scheduledMarkedAttempt (time := time) P base M hWidth i format.circuit anchor
    let inspect := fun x => read (x ∘ attemptPlacement P.n rounds extra old ∘ wire)
    markedHistoryFiber inspect h (runLayered (A.circuit i) ψ) =
      runLayered (A.circuit i) (markedHistoryFiber inspect h ψ) := by
  intro reserved extra baseWire format anchor ψ A inspect
  let e := fun j => attemptPlacement P.n rounds extra old (wire j)
  have hCore (j : W) : e j ∉ Set.range (arenaCore P.n rounds extra) := by
    rintro ⟨k,hk⟩
    rw [← attemptPlacement_core P.n rounds extra old k] at hk
    exact hOff j ⟨k,(attemptPlacement P.n rounds extra old).injective hk⟩
  have hTail (j : W) : e j ∉ Set.range (arenaTail P.n rounds extra) := by
    rintro ⟨k,hk⟩
    exact arenaTail_off_attempt P.n rounds extra old k ⟨wire j,hk.symm⟩
  have hReply (b : Bool) (j : W) : e j ∉ Set.range ((scheduledPorts (time := time) P base M hWidth i b).placement rounds) := by
    rintro ⟨k,hk⟩
    have hPlace := (scheduledPorts (time := time) P base M hWidth i b).placement_mem_core_or_tail rounds k
    rw [hk] at hPlace
    exact hPlace.elim (hCore j) (hTail j)
  have hKeep (j : W) : e j ∉ Set.range (attemptPlacement P.n rounds extra i) := by
    rintro ⟨k,hk⟩
    have hkOff : k ∉ Set.range (proverCore P.n) := by
      rintro ⟨a,rfl⟩
      rw [attemptPlacement_core] at hk
      exact hCore j ⟨a,hk⟩
    exact attemptPlacement_disjoint_ancillas P.n rounds extra old i hOld (wire j) k (hOff j) hkOff hk.symm
  have hFmt (l : List (Instr (arenaWidth P.n rounds extra))) (hl : l ∈ format.circuit)
      (g : Instr (arenaWidth P.n rounds extra)) (hg : g ∈ l) (u : Fin (arenaWidth P.n rounds extra))
      (hu : historyMixingWire g = some u) (j : W) : e j ≠ u := by
    intro he
    rcases format.localTarget l hl g hg u hu with ⟨k,hk⟩ | hc
    · exact hTail j ⟨NativePacket.coreWire base reserved (bank k),hk.trans he.symm⟩
    · exact hKeep j (he.symm ▸ hc)
  exact MarkedRuntimeAttempt.circuit_historyFiber A i e read h (hReply false) (hReply true) hKeep hFmt ψ

/-- Both original replies and the actual extraction preserve all shared
seed wires and all other formatter banks in the reserved base prefix. -/
theorem scheduledMarkedAttempt_baseFiber {rounds cap time privateWidth : ℕ} {f : Str → Str}
    {W H : Type*} [DecidableEq H] (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (bank : Fin privateWidth ↪ Fin base)
    (wire : W → Fin base) (hOff : ∀ j, wire j ∉ Set.range bank) (read : (W → Bool) → H) (h : H) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (format : PlacedMarkedFormat i (bank.trans baseWire)) (anchor : Fin 9)
      (ψ : QState (arenaWidth P.n rounds (base+reserved))),
    let A := scheduledMarkedAttempt (time := time) P base M hWidth i format.circuit anchor
    let inspect := fun x => read (x ∘ baseWire ∘ wire)
    markedHistoryFiber inspect h (runLayered (A.circuit i) ψ) =
      runLayered (A.circuit i) (markedHistoryFiber inspect h ψ) := by
  intro reserved baseWire format anchor ψ A inspect
  let e := fun j => baseWire (wire j)
  have hKeep (j : W) : e j ∉ Set.range (attemptPlacement P.n rounds (base+reserved) i) := by
    exact arenaTail_off_attempt P.n rounds (base+reserved) i (NativePacket.coreWire base reserved (wire j))
  have hFmt (l : List (Instr (arenaWidth P.n rounds (base+reserved)))) (hl : l ∈ format.circuit)
      (g : Instr (arenaWidth P.n rounds (base+reserved))) (hg : g ∈ l)
      (u : Fin (arenaWidth P.n rounds (base+reserved))) (hu : historyMixingWire g = some u) (j : W) : e j ≠ u := by
    intro he
    rcases format.localTarget l hl g hg u hu with ⟨k,hk⟩ | hc
    · exact hOff j ⟨k,baseWire.injective (hk.trans he.symm)⟩
    · exact hKeep j (he.symm ▸ hc)
  exact MarkedRuntimeAttempt.circuit_historyFiber A i e read h
    (fun j => scheduledPorts_off_formatterBase (time := time) P base M hWidth i false (wire j))
    (fun j => scheduledPorts_off_formatterBase (time := time) P base M hWidth i true (wire j)) hKeep hFmt ψ

/-- The precomputed source tape remains protected while the first
reply and marked instrument prepare the reserved second call. -/
theorem scheduledMarkedAttempt_beforeSecond_baseFiber {rounds cap time privateWidth : ℕ} {f : Str → Str}
    {W H : Type*} [DecidableEq H] (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (bank : Fin privateWidth ↪ Fin base)
    (wire : W → Fin base) (hOff : ∀ j, wire j ∉ Set.range bank) (read : (W → Bool) → H) (h : H) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (format : PlacedMarkedFormat i (bank.trans baseWire)) (anchor : Fin 9)
      (ψ : QState (arenaWidth P.n rounds (base+reserved))),
    let A := scheduledMarkedAttempt (time := time) P base M hWidth i format.circuit anchor
    let inspect := fun x => read (x ∘ baseWire ∘ wire)
    markedHistoryFiber inspect h (A.beforeSecond i ψ) = A.beforeSecond i (markedHistoryFiber inspect h ψ) := by
  intro reserved baseWire format anchor ψ A inspect
  let e := fun j => baseWire (wire j)
  have hKeep (j : W) : e j ∉ Set.range (attemptPlacement P.n rounds (base+reserved) i) :=
    arenaTail_off_attempt P.n rounds (base+reserved) i (NativePacket.coreWire base reserved (wire j))
  have hFmt (l) (hl : l ∈ format.circuit) (g) (hg : g ∈ l) (u) (hu : historyMixingWire g = some u) (j : W) : e j ≠ u := by
    intro he
    rcases format.localTarget l hl g hg u hu with ⟨k,hk⟩ | hc
    · exact hOff j ⟨k,baseWire.injective (hk.trans he.symm)⟩
    · exact hKeep j (he.symm ▸ hc)
  exact MarkedRuntimeAttempt.beforeSecond_historyFiber A i e read h
    (fun j => scheduledPorts_off_formatterBase (time := time) P base M hWidth i false (wire j)) hKeep hFmt ψ

/-- The entire placed formatter, including the absorbing abort carrier
and active branch controls, commutes with earlier measured raw replies. -/
theorem scheduledMarkedAttempt_placedFormat_rawFiber {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i old : Fin rounds) (b : Bool) (hOld : old < i) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base + reserved
    let before := markedFormatterBaseWire P.n rounds base reserved
    ∀ (format : PlacedMarkedFormat i before) (anchor : Fin 9),
    let A := scheduledMarkedAttempt (time := time) P base M hWidth i format.circuit anchor
    let prior := scheduledPorts (time := time) P base M hWidth old b
    let wire := prior.report.trans (arenaTail P.n rounds extra)
    ∀ (raw : Qubits (markedOriginalStep P (2*old.val+b.toNat)).outW.length)
      (ψ : QState (arenaWidth P.n rounds extra)),
      markedHistoryFiber (fun x => x ∘ wire) raw (runLayered (A.circuit i) ψ) =
        runLayered (A.circuit i) (markedHistoryFiber (fun x => x ∘ wire) raw ψ) := by
  intro W reserved extra before format anchor A prior wire raw ψ
  apply scheduledMarkedAttempt_rawFiber (time := time) P base M hWidth i old b hOld format.circuit anchor raw _ ψ
  intro l hl g hg u hu j he
  rcases format.localTarget l hl g hg u hu with hBase | hCurrent
  · exact scheduledReport_off_formatterBase (time := time) P base M hWidth old b j (he.symm ▸ hBase)
  · exact arenaTail_off_attempt P.n rounds extra i (prior.report j) (he.symm ▸ hCurrent)

/-- Every message prepass workspace is in the tail, disjoint from
every local attempt chart and the live prover core. -/
theorem scheduledMessageLayout_target_tail {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (words : Fin (2*rounds) → Template base) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base + (2*rounds)*(W+P.size+4)
    let area := arenaWidth P.n rounds extra
    let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
    ∀ (l : List (Instr area)), l ∈ programListCircuit M cap time layout words →
      ∀ g ∈ l, ∀ u, historyMixingWire g = some u → u ∈ Set.range (arenaTail P.n rounds extra) := by
  intro W extra area layout l hl g hg u hu
  obtain ⟨⟨i,j⟩,rfl⟩ := programListCircuit_target_mem M cap time layout words hl hg hu
  exact ⟨_,rfl⟩

/-- With the literal prepass and placed formatters installed, every fresh
local chart stays clean through its first prover reply. -/
theorem scheduledMarkedAttempt_firstReply_blank_aux {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (words : Fin (2*rounds) → Template base)
    (future : Fin rounds) (w : Fin (width P.n)) (hw : w ∉ Set.range (proverCore P.n)) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base + reserved
    let area := arenaWidth P.n rounds extra
    let before := markedFormatterBaseWire P.n rounds base reserved
    let wire := attemptPlacement P.n rounds extra future w
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i before) (anchor : Fin rounds → Fin 9)
      (initial : Layered area),
    (∀ x, x wire = true → runLayered initial (zeroState area) x = 0) →
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchor i)
    let prepass := initial ++ programListCircuit M cap time (scheduledMessageLayout (time := time) P rounds base M hWidth) words
    ∀ x, x wire = true →
      runLayered ((A future).firstPorts.circuit rounds) (MarkedRuntimeAttempt.prefixState A prepass future.val) x = 0 := by
  intro W reserved extra area before wire formats anchor initial hInitial A prepass
  have hPrepass : ∀ x, x wire = true → runLayered prepass (zeroState area) x = 0 := by
    have hSeq : runLayered prepass (zeroState area) =
        runLayered (programListCircuit M cap time (scheduledMessageLayout (time := time) P rounds base M hWidth) words)
          (runLayered initial (zeroState area)) := List.foldl_append ..
    rw [hSeq]
    apply runLayered_blank_targets _ wire _ _ hInitial
    intro l hl g hg hu
    obtain ⟨j,hj⟩ := scheduledMessageLayout_target_tail (time := time) P rounds base M hWidth words l hl g hg wire hu
    exact arenaTail_off_attempt P.n rounds extra future j ⟨w,hj.symm⟩
  apply MarkedRuntimeAttempt.firstReply_blank_aux (A future) future w hw
  apply MarkedRuntimeAttempt.prefixState_blank_aux_of_formatPlacement A prepass future w hw hPrepass _ future.val le_rfl
  intro i l hl g hg u hu
  rcases (formats i).localTarget l hl g hg u hu with ⟨j,rfl⟩ | h
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr h

end MarkedReplyPorts

end QSampVerif.HNTest.NativeLabel
