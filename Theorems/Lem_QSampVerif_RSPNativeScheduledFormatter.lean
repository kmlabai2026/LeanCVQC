import Theorems.Lem_QSampVerif_RSPNativeMarkedFormatterPrograms
import Theorems.Lem_QSampVerif_RSPNativeMarkedMessagePorts
import Theorems.Lem_QSampVerif_NativeTapeProgramTargets

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 450000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativeTapeTemplate NativePacket
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace MarkedFormatterPorts

/-- A formatter gate writes one machine workspace or an installed record. -/
theorem programCircuit_target_record {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) {l : List (Instr (arenaWidth n rounds extra))}
    (hl : l ∈ S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) {g : Instr (arenaWidth n rounds extra)}
    (hg : g ∈ l) {u : Fin (arenaWidth n rounds extra)} (hu : historyMixingWire g = some u) :
    u ∈ Set.range P₀.work ∨ u ∈ Set.range P₁.work ∨ u ∈ Set.range (S.layout i).output := by
  unfold programCircuit at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact Or.inl (NativeTapeTemplate.programCircuit_target_mem D _ _ P₀ w₀ hl hg hu)
    · exact Or.inr (Or.inl (NativeTapeTemplate.programCircuit_target_mem C _ _ P₁ w₁ hl hg hu))
  · exact Or.inr (Or.inr (gather_target_mem (S.layout (n := n) i) hl hg hu))

/-- The physical formatter may depend on earlier raw reports, while all its
targets lie in the two machine workspaces or the current attempt's slot. -/
theorem programCircuit_target_mem {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) {l : List (Instr (arenaWidth n rounds extra))}
    (hl : l ∈ S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) {g : Instr (arenaWidth n rounds extra)}
    (hg : g ∈ l) {u : Fin (arenaWidth n rounds extra)} (hu : historyMixingWire g = some u) :
    u ∈ Set.range P₀.work ∨ u ∈ Set.range P₁.work ∨ u ∈ Set.range (attemptPlacement n rounds extra i) := by
  rcases S.programCircuit_target_record i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁ hl hg hu with h | h | ⟨j,hj⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_,hj⟩)

end MarkedFormatterPorts

/-- The formatter work is reserved within the tail prefix, before the first
literal message loader and prover reply. -/
def markedFormatterBaseWire (n rounds base reserved : ℕ) :
    Fin base ↪ Fin (arenaWidth n rounds (base+reserved)) :=
  (coreWire base reserved).trans (arenaTail n rounds (base+reserved))

namespace MarkedReplyPorts

/-- Every wire in the original reply and its physical loader lies outside
the formatter prefix. This covers the full padded tape and report bank. -/
theorem scheduledPorts_off_formatterBase {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (b : Bool) (j : Fin base) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let ports := scheduledPorts (time := time) P base M hWidth i b
    markedFormatterBaseWire P.n rounds base reserved j ∉ Set.range (ports.placement rounds) := by
  intro W reserved ports
  let extra := base + reserved
  let tail := arenaTail P.n rounds extra
  let slot := scheduledProgramSlot P base W i b
  have hSlot (k : Fin (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat)) W)) :
      tail (slot k) ≠ markedFormatterBaseWire P.n rounds base reserved j := by
    intro h
    have he := congrArg Fin.val (tail.injective h)
    change (slot k).val = j.val at he
    have hAfter : base ≤ (slot k).val := scheduledProgramSlot_afterPrefix P base W i b k
    exact (Nat.not_lt_of_ge hAfter) (he.symm ▸ j.isLt)
  rintro ⟨k,hk⟩
  rcases ports.placement_mem_core_or_bank rounds k with ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩
  · have he := congrArg Fin.val (ha.trans hk)
    change a.val = P.n + 326*rounds + j.val at he
    omega
  · exact hSlot (coreWire _ _ a) (ha.trans hk)
  · exact hSlot (packetWire _ _ a) (ha.trans hk)

theorem scheduledReport_off_formatterBase {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (old : Fin rounds) (b : Bool)
    (j : Fin (markedOriginalStep P (2*old.val+b.toNat)).outW.length) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let prior := scheduledPorts (time := time) P base M hWidth old b
    arenaTail P.n rounds (base+reserved) (prior.report j) ∉
      Set.range (markedFormatterBaseWire P.n rounds base reserved) := by
  intro W reserved prior
  rintro ⟨k, hk⟩
  have he := congrArg Fin.val ((arenaTail P.n rounds (base+reserved)).injective hk)
  change k.val = (prior.report j).val at he
  have hReport : base ≤ (prior.report j).val :=
    scheduledProgramSlot_afterPrefix P base W old b (packetWire _ _ j)
  have hK := k.isLt
  omega

/-- The complete compiled formatter and both original prover replies
commute with projection onto an earlier raw report. The private
formatter still reads that report coherently when its program needs it. -/
theorem scheduledMarkedAttempt_formatter_rawFiber {rounds cap time tape₀ tape₁ : ℕ} {f f₀ f₁ : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i old : Fin rounds) (b : Bool) (hOld : old < i)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ r, Fintype (D.tm.Γ r)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ r, Fintype (C.tm.Γ r)]
    (cap₀ time₀ cap₁ time₁ : ℕ) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base + reserved
    let area := arenaWidth P.n rounds extra
    let before := markedFormatterBaseWire P.n rounds base reserved
    ∀ (S : MarkedFormatterPorts extra)
      (P₀ : ProgramLayout area tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
      (P₁ : ProgramLayout area tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
      (w₀ : Template tape₀) (w₁ : Template tape₁) (anchor : Fin 9),
    (∀ j, P₀.work j ∈ Set.range before) →
    (∀ j, P₁.work j ∈ Set.range before) →
    let formatRecord := S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁
    let A := scheduledMarkedAttempt (time := time) P base M hWidth i formatRecord anchor
    let prior := scheduledPorts (time := time) P base M hWidth old b
    let wire := prior.report.trans (arenaTail P.n rounds extra)
    ∀ (raw : Qubits (markedOriginalStep P (2*old.val+b.toNat)).outW.length) (ψ : QState area),
      markedHistoryFiber (fun x => x ∘ wire) raw (runLayered (A.circuit i) ψ) =
        runLayered (A.circuit i) (markedHistoryFiber (fun x => x ∘ wire) raw ψ) := by
  intro W reserved extra area before S P₀ P₁ w₀ w₁ anchor hWork₀ hWork₁ formatRecord A prior wire raw ψ
  apply scheduledMarkedAttempt_rawFiber (time := time) P base M hWidth i old b hOld formatRecord anchor raw _ ψ
  intro l hl g hg u hu j he
  have hOff := scheduledReport_off_formatterBase (time := time) P base M hWidth old b j
  have hOffAttempt := arenaTail_off_attempt P.n rounds extra i (prior.report j)
  rcases S.programCircuit_target_mem i D C _ _ _ _ P₀ P₁ w₀ w₁ hl hg hu with h | h | h
  · obtain ⟨k, hk⟩ := h
    exact hOff (he.symm ▸ hk ▸ hWork₀ k)
  · obtain ⟨k, hk⟩ := h
    exact hOff (he.symm ▸ hk ▸ hWork₁ k)
  · exact hOffAttempt (he.symm ▸ h)

end MarkedReplyPorts

end QSampVerif.HNTest.NativeLabel
