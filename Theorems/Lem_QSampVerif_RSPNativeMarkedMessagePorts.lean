import Theorems.Lem_QSampVerif_RSPIndependentMarkedArena
import Theorems.Lem_QSampVerif_RSPNativeMarkedMeasuredHistory
import Theorems.Lem_QSampVerif_NativeTapeProgramList

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMarkedKeepLayout NativeTapeTemplate
open NativePacket (coreWire packetWire)
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem replyCore_ne_packet (m p : ℕ) (i : Fin m) (j : Fin p) : coreWire m p i ≠ packetWire m p j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = m + j.val at hv
  omega

/-- A private message program's work bank, the original loader scratch,
and the raw reply occupy disjoint regions of the reserved slot. -/
abbrev programSlotWidth {n : ℕ} (step : RoundStep n) (work : ℕ) := work + (step.inW.length + 4) + step.outW.length

/-- The original ordered input ports receive precisely the padded prefix
of the real machine output. Repeated prover input addresses remain part
of the original grouped loader. -/
noncomputable def ofProgram {n extra cap time : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) : MarkedReplyPorts step extra :=
  let W := Padded.width M.toTM2ComputableAux cap time
  let s := step.inW.length
  let r := step.outW.length
  { tapeWidth := W + (s+4)
    tape := (coreWire (W+(s+4)) r).trans slot
    report := (packetWire (W+(s+4)) r).trans slot
    disjoint := fun i j h => replyCore_ne_packet (W+(s+4)) r i j (slot.injective h)
    bank := { input := (Fin.castLEEmb hWidth).trans ((Padded.outputWire M.toTM2ComputableAux cap time).trans (coreWire W (s+4)))
              scratch := packetWire W (s+4)
              apart := fun _i j => replyCore_ne_packet W (s+4) _ j } }

/-- The physical program is installed exactly on the work portion of the
runtime reply tape, outside both its loader scratch and raw report bank. -/
noncomputable def programWorkPlacement {n rounds extra cap time : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) :
    Fin (Padded.width M.toTM2ComputableAux cap time) ↪ Fin (arenaWidth n rounds extra) :=
  let W := Padded.width M.toTM2ComputableAux cap time
  (coreWire W (step.inW.length+4)).trans ((ofProgram step M slot hWidth).tape.trans (arenaTail n rounds extra))

theorem ofProgram_bank_input {n rounds extra cap time : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) (state : Qubits (arenaWidth n rounds extra)) (msg : Str)
    (hOutput : state ∘ (Padded.outputWire M.toTM2ComputableAux cap time).trans
      (programWorkPlacement (rounds := rounds) step M slot hWidth) = paddedBank cap msg) :
    let ports := ofProgram step M slot hWidth
    let tape := state ∘ arenaTail n rounds extra ∘ ports.tape
    ∀ j, tape (ports.bank.input j) = (padEnc msg).getD j.val false := by
  intro ports tape j
  exact congrFun hOutput (Fin.castLE hWidth j)

/-- Loading the machine output cannot overwrite its own control tape or
its future raw response bank. -/
theorem ofProgram_work_off_scratch_report {n rounds extra cap time : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) :
    let ports := ofProgram step M slot hWidth
    let work := programWorkPlacement (rounds := rounds) step M slot hWidth
    (∀ j, arenaTail n rounds extra (ports.tape (ports.bank.scratch j)) ∉ Set.range work) ∧
      (∀ j, arenaTail n rounds extra (ports.report j) ∉ Set.range work) := by
  intro ports work
  constructor
  · intro j h
    rcases h with ⟨i,hi⟩
    exact replyCore_ne_packet _ _ i j (ports.tape.injective ((arenaTail n rounds extra).injective hi))
  · intro j h
    rcases h with ⟨i,hi⟩
    exact ports.disjoint _ _ ((arenaTail n rounds extra).injective hi)

/-- A native machine emitting a marked source message supplies the exact
input bank of the unchanged scheduled prover reply. The construction uses
the original plaintext-independent padding and ordered raw output ports. -/
theorem programMessage_basis {n rounds extra cap time source : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) (P : ProgramLayout (arenaWidth n rounds extra) source (Padded.width M.toTM2ComputableAux cap time))
    (word : Template source) (state : Qubits (arenaWidth n rounds extra)) (msg : Str)
    (hWork : P.work = programWorkPlacement (rounds := rounds) step M slot hWidth)
    (hMsg : f (instantiate (state ∘ P.source) word) = msg)
    (hZero : ∀ j, state (P.work j) = false) (hTime : M.time.eval word.length ≤ time)
    (hCap : word.length + time * pushMax M.tm.m ≤ cap) :
    let ports := ofProgram step M slot hWidth
    ∃ final, runLayered (programCircuit M cap time P word) (basisAmplitudes state) = basisAmplitudes final ∧
      (∀ j, (final ∘ arenaTail n rounds extra ∘ ports.tape) (ports.bank.input j) = (padEnc msg).getD j.val false) ∧
      (∀ j, final (arenaTail n rounds extra (ports.tape (ports.bank.scratch j))) =
        state (arenaTail n rounds extra (ports.tape (ports.bank.scratch j)))) ∧
      (∀ j, final (arenaTail n rounds extra (ports.report j)) = state (arenaTail n rounds extra (ports.report j))) := by
  intro ports
  obtain ⟨z,hRun,hOut⟩ := programCircuit_basis M cap time P word state hZero hTime hCap
  let final := Steane.replaceBits P.work state z
  have hPorts : final ∘ (Padded.outputWire M.toTM2ComputableAux cap time).trans P.work = paddedBank cap msg := by
    have hRead : final ∘ (Padded.outputWire M.toTM2ComputableAux cap time).trans P.work =
        z ∘ Padded.outputWire M.toTM2ComputableAux cap time := by
      funext j
      exact Steane.replaceBits_inside _ _ _ _
    rw [hRead,hOut,hMsg]
  rw [hWork] at hPorts
  refine ⟨final,hRun,ofProgram_bank_input step M slot hWidth final msg hPorts,?_,?_⟩
  · intro j
    apply Steane.replaceBits_outside
    rw [hWork]
    exact (ofProgram_work_off_scratch_report (rounds := rounds) step M slot hWidth).1 j
  · intro j
    apply Steane.replaceBits_outside
    rw [hWork]
    exact (ofProgram_work_off_scratch_report (rounds := rounds) step M slot hWidth).2 j

/-- The two reply banks per attempt have product-bounded width even
when the submitted prover skips a step or repeats input destinations. -/
theorem originalStep_size_le (P : Prover) (i : ℕ) :
    let s := markedOriginalStep P i
    s.inW.length + numInstr s.circ + s.outW.length ≤ P.size := by
  cases hs : P.steps[i]? with
  | none =>
    simp only [markedOriginalStep,hs,Option.getD_none,List.length_nil,numInstr,List.map_nil,List.sum_nil,Nat.zero_add]
    exact Nat.zero_le _
  | some s =>
    let cost (t : RoundStep P.n) := t.inW.length + numInstr t.circ + t.outW.length
    have hStep : cost s ≤ (P.steps.map cost).sum := List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hs))
    rw [markedOriginalStep_present P i s hs]
    exact hStep.trans (Nat.le_add_left _ _)

private def scheduleSlot (base slots stride len : ℕ) (i : Fin slots) (hLen : len ≤ stride) :
    Fin len ↪ Fin (base + slots*stride) where
  toFun j := ⟨base + stride*i.val + j.val,by
    have hEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ,Nat.mul_comm stride slots] at hEnd
    have hj := j.isLt
    omega⟩
  inj' := fun a b h => Fin.ext (by have hs := congrArg Fin.val h; dsimp only at hs; omega)

private theorem scheduleSlot_disjoint (base slots stride len other : ℕ) (i j : Fin slots)
    (hLen : len ≤ stride) (hOther : other ≤ stride) (h : i ≠ j) (u : Fin len) (v : Fin other) :
    scheduleSlot base slots stride len i hLen u ≠ scheduleSlot base slots stride other j hOther v := by
  intro he
  have hv : base + stride*i.val + u.val = base + stride*j.val + v.val := congrArg Fin.val he
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hij | hji
  · have hEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hij)
    rw [Nat.mul_succ] at hEnd
    have hu := u.isLt
    omega
  · have hEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hji)
    rw [Nat.mul_succ] at hEnd
    have hv' := v.isLt
    omega

/-- The chronological reply number is its original prover step index. -/
def scheduledStepIndex {rounds : ℕ} (i : Fin rounds) (second : Bool) : Fin (2*rounds) :=
  ⟨2*i.val+second.toNat,by
    cases second
    · simp only [Bool.toNat_false,Nat.add_zero]
      omega
    · simp only [Bool.toNat_true]
      omega⟩

theorem scheduledStepIndex_injective {rounds : ℕ} :
    Function.Injective (fun p : Fin rounds × Bool => scheduledStepIndex p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hv : 2*i.val+a.toNat = 2*j.val+b.toNat := congrArg Fin.val h
  have hAttempt : i.val = j.val := by
    cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at hv <;> omega
  have hSecond : a = b := by
    cases a <;> cases b <;> try rfl
    all_goals simp only [Bool.toNat_false,Bool.toNat_true] at hv; omega
  exact Prod.ext (Fin.ext hAttempt) hSecond

private theorem programSlotWidth_fit (P : Prover) (work i : ℕ) :
    programSlotWidth (markedOriginalStep P i) work ≤ work+P.size+4 := by
  have h := originalStep_size_le P i
  change work+((markedOriginalStep P i).inW.length+4)+(markedOriginalStep P i).outW.length ≤ _
  dsimp only at h
  omega

private def scheduledRawProgramSlot (P : Prover) (base work : ℕ) {jobs : ℕ} (i : Fin jobs) :
    Fin (programSlotWidth (markedOriginalStep P i.val) work) ↪ Fin (base + jobs*(work+P.size+4)) :=
  scheduleSlot base _ _ _ i (programSlotWidth_fit P work i.val)

/-- Place all independent message programs, loaders and raw replies at
fixed disjoint offsets. The prefix region can hold the original fair
tape, independent forced-axis tape and private formatting programs. -/
def scheduledProgramSlot (P : Prover) (base work : ℕ) {rounds : ℕ} (i : Fin rounds) (second : Bool) :
    Fin (programSlotWidth (markedOriginalStep P (2*i.val+second.toNat)) work) ↪
      Fin (base + (2*rounds)*(work+P.size+4)) :=
  scheduledRawProgramSlot P base work (scheduledStepIndex i second)

theorem scheduledProgramSlot_disjoint (P : Prover) (base work : ℕ) {rounds : ℕ} (i j : Fin rounds)
    (a b : Bool) (h : (i,a) ≠ (j,b))
    (u : Fin (programSlotWidth (markedOriginalStep P (2*i.val+a.toNat)) work))
    (v : Fin (programSlotWidth (markedOriginalStep P (2*j.val+b.toNat)) work)) :
    scheduledProgramSlot P base work i a u ≠ scheduledProgramSlot P base work j b v :=
  scheduleSlot_disjoint _ _ _ _ _ _ _ (programSlotWidth_fit P work _) (programSlotWidth_fit P work _)
    (fun he => h (scheduledStepIndex_injective he)) u v

/-- The placed reply slot never targets the private base bank. -/
theorem scheduledProgramSlot_afterPrefix (P : Prover) (base work : ℕ) {rounds : ℕ} (i : Fin rounds) (b : Bool)
    (u : Fin (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat)) work)) :
    base ≤ (scheduledProgramSlot P base work i b u).val := by
  change base ≤ base + (work+P.size+4)*(2*i.val+b.toNat) + u.val
  omega

/-- Assemble the two message programs of every attempt against their
literal original prover indices. All programs read the same private
prepass region and use disjoint work, loader, and reply registers. -/
noncomputable def scheduledMessageLayout {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hCap : P.size ≤ 2*cap) :
    let work := Padded.width M.toTM2ComputableAux cap time
    ProgramListLayout (arenaWidth P.n rounds (base + (2*rounds)*(work+P.size+4))) base (2*rounds) work :=
  let work := Padded.width M.toTM2ComputableAux cap time
  let tail := arenaTail P.n rounds (base + (2*rounds)*(work+P.size+4))
  let source := (coreWire base ((2*rounds)*(work+P.size+4))).trans tail
  let fit (i : Fin (2*rounds)) : (markedOriginalStep P i.val).inW.length ≤ 2*cap :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((originalStep_size_le P i.val).trans hCap))
  let workspace (i : Fin (2*rounds)) := programWorkPlacement (rounds := rounds) (markedOriginalStep P i.val) M
    (scheduledRawProgramSlot P base work i) (fit i)
  { source := source
    workspace := ⟨fun p => workspace p.1 p.2,by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      by_cases hij : i = j
      · subst j
        exact Prod.ext rfl ((workspace i).injective h)
      · exfalso
        apply scheduleSlot_disjoint base (2*rounds) (work+P.size+4) _ _ i j
          (programSlotWidth_fit P work i.val) (programSlotWidth_fit P work j.val) hij
          (coreWire _ _ (coreWire _ _ u)) (coreWire _ _ (coreWire _ _ v))
        exact tail.injective h⟩
    disjoint := by
      intro i j h
      have hd := tail.injective h
      have hv := congrArg Fin.val hd
      change i.val = base + (work+P.size+4)*j.1.val +
        (coreWire _ _ (coreWire _ _ j.2) : Fin (programSlotWidth (markedOriginalStep P j.1.val) work)).val at hv
      omega }

theorem scheduledSlot_afterWork_off_workspace {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (b : Bool) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base+(2*rounds)*(W+P.size+4)
    ∀ u : Fin (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat)) W), W ≤ u.val →
      arenaTail P.n rounds extra (scheduledProgramSlot P base W i b u) ∉
        Set.range (scheduledMessageLayout (time := time) P rounds base M hWidth).workspace := by
  intro W extra u hu
  let k := scheduledStepIndex i b
  rintro ⟨⟨j,v⟩,hj⟩
  have hEq := (arenaTail P.n rounds extra).injective hj
  change scheduledRawProgramSlot P base W j (coreWire _ _ (coreWire _ _ v)) = scheduledRawProgramSlot P base W k u at hEq
  by_cases he : j = k
  · subst j
    have hv := congrArg Fin.val ((scheduledRawProgramSlot P base W k).injective hEq)
    change v.val = u.val at hv
    have hlt := v.isLt
    omega
  · exact scheduleSlot_disjoint base (2*rounds) (W+P.size+4) _ _ j k
      (programSlotWidth_fit P W j.val) (programSlotWidth_fit P W k.val) he _ _ hEq

/-- The chronological auxiliary program list actually writes every
original reply loader's declared input bank from its own framed word. -/
theorem scheduledMessageLayout_basis {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (words : Fin (2*rounds) → Template base)
    (x : Qubits (arenaWidth P.n rounds (base + (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4))))
    (hZero : ∀ i j, x (((scheduledMessageLayout (time := time) P rounds base M hWidth).slot i).work j) = false)
    (hTime : ∀ i, M.time.eval (words i).length ≤ time)
    (hCap : ∀ i, (words i).length + time * pushMax M.tm.m ≤ cap) :
    let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
    let W := Padded.width M.toTM2ComputableAux cap time
    let tail := arenaTail P.n rounds (base + (2*rounds)*(W+P.size+4))
    ∃ y, runLayered (programListCircuit M cap time layout words) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range layout.workspace → y j = x j) ∧
      ∀ (i : Fin rounds) (second : Bool),
        let idx := scheduledStepIndex i second
        let s := markedOriginalStep P idx.val
        let msg := f (instantiate (x ∘ layout.source) (words idx))
        let fit : s.inW.length ≤ 2*cap := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
          ((originalStep_size_le P idx.val).trans hWidth))
        let ports := ofProgram s M (scheduledProgramSlot P base W i second) fit
        ∀ j, (y ∘ tail ∘ ports.tape) (ports.bank.input j) = (padEnc msg).getD j.val false := by
  intro layout W tail
  obtain ⟨y,hRun,hOff,hRead⟩ := programListCircuit_basis M cap time layout words x hZero hTime hCap
  refine ⟨y,hRun,hOff,?_⟩
  intro i second idx s msg fit ports j
  exact congrFun (hRead idx) (Fin.castLE fit j)

/-- Every occupied basis fiber of the coherent prepass uses its own
protected original tape and produces the exact scheduled message.
Its two reply ports therefore retain the prover's original load order. -/
theorem scheduledMessageLayout_support {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (words : Fin (2*rounds) → Template base)
    (ψ : QState (arenaWidth P.n rounds (base + (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4))))
    (hZero : ∀ x, ψ x ≠ 0 → ∀ i j, x (((scheduledMessageLayout (time := time) P rounds base M hWidth).slot i).work j) = false)
    (hTime : ∀ i, M.time.eval (words i).length ≤ time)
    (hCap : ∀ i, (words i).length + time * pushMax M.tm.m ≤ cap) :
    let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
    let W := Padded.width M.toTM2ComputableAux cap time
    let tail := arenaTail P.n rounds (base + (2*rounds)*(W+P.size+4))
    ∀ y, runLayered (programListCircuit M cap time layout words) ψ y ≠ 0 →
      ∃ x, ψ x ≠ 0 ∧ (∀ j, j ∉ Set.range layout.workspace → y j = x j) ∧
        ∀ (i : Fin rounds) (second : Bool),
          let idx := scheduledStepIndex i second
          let s := markedOriginalStep P idx.val
          let msg := f (instantiate (y ∘ layout.source) (words idx))
          let fit : s.inW.length ≤ 2*cap := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
            ((originalStep_size_le P idx.val).trans hWidth))
          let ports := ofProgram s M (scheduledProgramSlot P base W i second) fit
          ∀ j, (y ∘ tail ∘ ports.tape) (ports.bank.input j) = (padEnc msg).getD j.val false := by
  classical
  intro layout W tail y hy
  let width := arenaWidth P.n rounds (base + (2*rounds)*(W+P.size+4))
  let body := programListCircuit M cap time layout words
  have hExpand : ψ = ∑ x : Qubits width, ψ x • basisAmplitudes x := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisAmplitudes,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hx
      exact if_neg hx.symm
    · simp
  have hLayer : runLayered body ψ = ∑ x : Qubits width, ψ x • runLayered body (basisAmplitudes x) := by
    rw [← nativeCircuitLinear_apply]
    conv_lhs => rw [hExpand,map_sum]
    simp only [map_smul,nativeCircuitLinear_apply]
  obtain ⟨x,hx,hyBasis⟩ : ∃ x : Qubits width, ψ x ≠ 0 ∧ runLayered body (basisAmplitudes x) y ≠ 0 := by
    by_contra hn
    apply hy
    change runLayered body ψ y = 0
    rw [hLayer,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : ψ x = 0
    · simp [hx]
    · have h := fun hRun => hn ⟨x,hx,hRun⟩
      simp [show runLayered body (basisAmplitudes x) y = 0 from not_not.mp h]
  obtain ⟨z,hRun,hOff,hPorts⟩ := scheduledMessageLayout_basis P rounds base M hWidth words x (hZero x hx) hTime hCap
  have hyz : y = z := by
    apply Classical.byContradiction
    intro hne
    apply hyBasis
    unfold body
    rw [hRun]
    exact if_neg hne
  subst y
  have hTape : z ∘ layout.source = x ∘ layout.source := by
    funext j
    apply hOff
    rintro ⟨i,hi⟩
    exact layout.disjoint j i hi.symm
  refine ⟨x,hx,hOff,?_⟩
  intro i second idx s msg fit ports j
  change (z ∘ tail ∘ ports.tape) (ports.bank.input j) =
    (padEnc (f (instantiate (z ∘ layout.source) (words idx)))).getD j.val false
  rw [hTape]
  exact hPorts i second j

/-- The reply port allocation used by each scheduled original prover
step, with its native loader and untouched original raw reply order. -/
noncomputable def scheduledPorts {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (second : Bool) :
    let W := Padded.width M.toTM2ComputableAux cap time
    MarkedReplyPorts (markedOriginalStep P (2*i.val+second.toNat)) (base + (2*rounds)*(W+P.size+4)) :=
  let W := Padded.width M.toTM2ComputableAux cap time
  let s := markedOriginalStep P (2*i.val+second.toNat)
  let fit : s.inW.length ≤ 2*cap :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((originalStep_size_le P (2*i.val+second.toNat)).trans hWidth))
  ofProgram s M (scheduledProgramSlot P base W i second) fit

/-- Distinct scheduled steps have separate input banks, loader scratch
and raw reports. Their only shared mutable coordinates are the prover core. -/
theorem scheduledProgramSlot_off_placedReply {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i j : Fin rounds) (a b : Bool) (h : (i,a) ≠ (j,b)) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base + (2*rounds)*(W+P.size+4)
    let slot := scheduledProgramSlot P base W i a
    let next := scheduledPorts (time := time) P base M hWidth j b
    ∀ r, arenaTail P.n rounds extra (slot r) ∉ Set.range (next.placement rounds) := by
  intro W extra slot next r
  rintro ⟨g,hg⟩
  rcases next.placement_mem_core_or_bank rounds g with hCore | hTape | hReply
  · rcases hCore with ⟨k,hk⟩
    have hv := congrArg Fin.val (hk.trans hg)
    change k.val = P.n + 326*rounds + (slot r).val at hv
    omega
  · rcases hTape with ⟨k,hk⟩
    have hh := (arenaTail P.n rounds extra).injective (hk.trans hg)
    exact scheduledProgramSlot_disjoint P base W j i b a (fun hNe => h hNe.symm)
      (coreWire _ _ k) r hh
  · rcases hReply with ⟨k,hk⟩
    have hh := (arenaTail P.n rounds extra).injective (hk.trans hg)
    exact scheduledProgramSlot_disjoint P base W j i b a (fun hNe => h hNe.symm)
      (packetWire _ _ k) r hh

/-- An earlier original raw reply cannot be overwritten by any other
literal prover round, including the reserved second reply of the same
attempt. Its private continuation may use this raw report as a control. -/
theorem scheduledRawReport_off_placedReply {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i j : Fin rounds) (a b : Bool) (h : (i,a) ≠ (j,b))
    (r : Fin (markedOriginalStep P (2*i.val+a.toNat)).outW.length) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base + (2*rounds)*(W+P.size+4)
    let first := scheduledPorts (time := time) P base M hWidth i a
    let next := scheduledPorts (time := time) P base M hWidth j b
    arenaTail P.n rounds extra (first.report r) ∉ Set.range (next.placement rounds) :=
  scheduledProgramSlot_off_placedReply (time := time) P base M hWidth i j a b h (packetWire _ _ r)

/-- The scheduled coherent attempt combines the literal two prover
steps with the private formatter and its own extraction slot. -/
noncomputable def scheduledMarkedAttempt {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i : Fin rounds)
    (formatRecord : Layered (arenaWidth P.n rounds (base +
      (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)))) (anchor : Fin 9) :
    MarkedRuntimeAttempt P.n rounds (base + (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)) :=
  MarkedRuntimeAttempt.ofProver P i (scheduledPorts (time := time) P base M hWidth i false)
    (scheduledPorts (time := time) P base M hWidth i true) formatRecord anchor

/-- Measuring an older original report commutes with the new scheduled
attempt. The original first and second responses and the current
extraction preserve it by the actual disjoint slot allocation. -/
theorem scheduledMarkedAttempt_rawFiber {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i old : Fin rounds) (b : Bool) (hOld : old < i)
    (formatRecord : Layered (arenaWidth P.n rounds (base +
      (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)))) (anchor : Fin 9) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base + (2*rounds)*(W+P.size+4)
    let A := scheduledMarkedAttempt (time := time) P base M hWidth i formatRecord anchor
    let prior := scheduledPorts (time := time) P base M hWidth old b
    let wire := prior.report.trans (arenaTail P.n rounds extra)
    ∀ raw : Qubits (markedOriginalStep P (2*old.val+b.toNat)).outW.length,
    (∀ l ∈ formatRecord, ∀ g ∈ l, ∀ u, historyMixingWire g = some u → ∀ j, wire j ≠ u) →
    ∀ ψ : QState (arenaWidth P.n rounds extra),
      markedHistoryFiber (fun x => x ∘ wire) raw (runLayered (A.circuit i) ψ) =
        runLayered (A.circuit i) (markedHistoryFiber (fun x => x ∘ wire) raw ψ) := by
  intro W extra A prior wire raw hFormat ψ
  have hNe (second : Bool) : (old,b) ≠ (i,second) := fun he => hOld.ne (congrArg Prod.fst he)
  have hFirst := scheduledRawReport_off_placedReply (time := time) P base M hWidth old i b false (hNe false)
  have hSecond := scheduledRawReport_off_placedReply (time := time) P base M hWidth old i b true (hNe true)
  have hKeep (j : Fin (markedOriginalStep P (2*old.val+b.toNat)).outW.length) :
      wire j ∉ Set.range (attemptPlacement P.n rounds extra i) := arenaTail_off_attempt P.n rounds extra i (prior.report j)
  exact MarkedRuntimeAttempt.circuit_historyFiber A i wire id raw hFirst hSecond hKeep hFormat ψ

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
