import Theorems.Lem_QSampVerif_MBQCTerminalSchedule

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeControlledGates MBQCPadWord

private theorem map_controlledPhase {n m : ℕ} (e : Fin n ↪ Fin m) (b : Bool) (c t a : Fin n)
    (hct : c ≠ t) (hca : c ≠ a) (hta : t ≠ a) :
    (controlledPhase b c t a hct hca hta).map (Steane.embedInstr e) =
      controlledPhase b (e c) (e t) (e a) (fun h => hct (e.injective h))
        (fun h => hca (e.injective h)) (fun h => hta (e.injective h)) := by
  cases b <;> rfl

private theorem map_angle_turn {n m : ℕ} (e : Fin n ↪ Fin m) (L : AngleLayout n) (P : AngleLayout m)
    (hT : e L.target = P.target) (hS : e L.scratch = P.scratch)
    (hC : ∀ j, e (L.command j) = P.command j) :
    L.turn.map (Steane.embedInstr e) = P.turn := by
  simp only [AngleLayout.turn,List.map_append,map_controlledPhase,controlledZ]
  simp [Steane.embedInstr,hT,hS,hC]

private theorem map_angle_horizontal {n m : ℕ} (e : Fin n ↪ Fin m) (L : AngleLayout n) (P : AngleLayout m)
    (s : Fin n) (t : Fin m) (hs : L.target ≠ s) (ht : P.target ≠ t)
    (hT : e L.target = P.target) (hS : e L.scratch = P.scratch) (hRight : e s = t)
    (hC : ∀ j, e (L.command j) = P.command j) :
    (L.horizontal s hs).map (Steane.embedInstr e) = P.horizontal t ht := by
  simp only [AngleLayout.horizontal,AngleLayout.turn,List.map_append,map_controlledPhase,controlledZ]
  congr 1 <;> simp [Steane.embedInstr,hT,hS,hRight,hC]

private theorem remap_singleton_word {n m : ℕ} (e : Fin n ↪ Fin m) (word : List (Instr n)) :
    singletonLayers (Steane.embedCircuit e (singletonLayers [word])) = singletonLayers [word.map (Steane.embedInstr e)] := by
  simp [singletonLayers,Steane.embedCircuit,List.map_map,Function.comp_def]
  induction word with
  | nil => rfl
  | cons _ _ ih => simp [ih]

namespace MBQCHorizontalPorts

/-- A nine-wire horizontal template is placed by the public vertex and
scratch addresses, with no dependence on the private mode or command. -/
def standard : MBQCHorizontalPorts 9 where
  message := wireOffset 3 (by decide)
  left := 0
  right := 1
  scratch := 2
  messageLeft := by intro j h; have h' := congrArg Fin.val h; change 3+j.val = 0 at h'; omega
  messageRight := by intro j h; have h' := congrArg Fin.val h; change 3+j.val = 1 at h'; omega
  messageScratch := by intro j h; have h' := congrArg Fin.val h; change 3+j.val = 2 at h'; omega
  leftRight := by decide
  leftScratch := by decide
  rightScratch := by decide

private def orderedWires {n : ℕ} (P : MBQCHorizontalPorts n) : List (Fin n) :=
  [P.left,P.right,P.scratch] ++ List.ofFn P.message

private theorem orderedWires_len {n : ℕ} (P : MBQCHorizontalPorts n) : P.orderedWires.length = 9 := by
  simp [orderedWires]

private theorem orderedWires_nodup {n : ℕ} (P : MBQCHorizontalPorts n) : P.orderedWires.Nodup := by
  have hm : (List.ofFn P.message).Nodup := List.nodup_ofFn_ofInjective P.message.injective
  have ha : P.left ∉ List.ofFn P.message := by
    simp only [List.mem_ofFn]
    rintro ⟨j,h⟩
    exact P.messageLeft j h
  have hb : P.right ∉ List.ofFn P.message := by
    simp only [List.mem_ofFn]
    rintro ⟨j,h⟩
    exact P.messageRight j h
  have hc : P.scratch ∉ List.ofFn P.message := by
    simp only [List.mem_ofFn]
    rintro ⟨j,h⟩
    exact P.messageScratch j h
  simp only [orderedWires,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,ha,hb,hc,hm,
    P.leftRight,P.leftScratch,P.rightScratch,false_or,not_false_eq_true,true_and]

def placement {n : ℕ} (P : MBQCHorizontalPorts n) : Fin 9 ↪ Fin n :=
  (finCongr P.orderedWires_len.symm).toEmbedding.trans
    ⟨P.orderedWires.get,List.nodup_iff_injective_get.mp P.orderedWires_nodup⟩

@[simp] theorem placement_left {n : ℕ} (P : MBQCHorizontalPorts n) : P.placement 0 = P.left := rfl

@[simp] theorem placement_right {n : ℕ} (P : MBQCHorizontalPorts n) : P.placement 1 = P.right := rfl

@[simp] theorem placement_scratch {n : ℕ} (P : MBQCHorizontalPorts n) : P.placement 2 = P.scratch := rfl

@[simp] theorem placement_message {n : ℕ} (P : MBQCHorizontalPorts n) (j : Fin 6) :
    P.placement (standard.message j) = P.message j := by
  fin_cases j <;> rfl

theorem placement_step {n : ℕ} (P : MBQCHorizontalPorts n) : remapStep P.placement standard.step = P.step := by
  have hCommand (j : Fin 3) : P.placement (standard.angle.command j) = P.angle.command j :=
    P.placement_message (BoundedStackExecution.payloadWire 3 j)
  have hWord := map_angle_horizontal P.placement standard.angle P.angle standard.right P.right standard.leftRight
    P.leftRight (P.placement_left) (P.placement_scratch) (P.placement_right) hCommand
  have hInput : (List.ofFn standard.message).map P.placement = List.ofFn P.message := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext P.placement_message)
  simp only [remapStep,step,RoundStep.mk.injEq,hInput,remap_singleton_word,hWord]
  change True ∧ True ∧ [P.placement 0] = [P.left]
  simp only [placement_left,and_self]

end MBQCHorizontalPorts

def mbqcVerticalPlacement {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a,b],by intro i j he; fin_cases i <;> fin_cases j <;> simp_all⟩

theorem mbqcVerticalRound_placement {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    remapStep (mbqcVerticalPlacement a b h) (mbqcVerticalRound 0 1 (by decide : (0 : Fin 2) ≠ 1)) = mbqcVerticalRound a b h := by
  simp only [remapStep,mbqcVerticalRound,List.map_nil,remap_singleton_word]
  rfl

namespace MBQCDowngradePorts

/-- Seven-wire local template for the two-bit terminal pad conversion. -/
def standard : MBQCDowngradePorts 7 where
  angle := {
    command := ⟨![2,4,6],by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
    target := 0
    scratch := 1
    commandTarget := by intro j; fin_cases j <;> decide
    commandScratch := by intro j; fin_cases j <;> decide
    targetScratch := by decide }
  message := wireOffset 3 (by decide)
  fits := by intro j; fin_cases j <;> rfl

end MBQCDowngradePorts

namespace MBQCQuantumGrid

def downgradePlacement {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (r : Fin rows) (c : Fin cols) : Fin 7 ↪ Fin n where
  toFun := ![L.data (r,c),L.work ((r,c),6),L.work ((r,c),4),L.work ((r,c),0),L.work ((r,c),1),L.work ((r,c),2),L.work ((r,c),3)]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals first | exact False.elim (L.separate _ _ h) | exact False.elim (L.separate _ _ h.symm) | skip
    all_goals
      have he := congrArg Prod.snd (L.work.injective h)
      exact False.elim (by revert he; decide)

theorem downgradePlacement_step {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (r : Fin rows) (c : Fin cols) :
    remapStep (L.downgradePlacement r c) MBQCDowngradePorts.standard.step = (L.downgradePorts r c).step := by
  let P := L.downgradePorts r c
  let e := L.downgradePlacement r c
  let S := MBQCDowngradePorts.standard
  have hCommand (j : Fin 3) : e (S.angle.command j) = P.angle.command j := by fin_cases j <;> rfl
  have hWord := map_angle_turn e S.angle P.angle rfl rfl hCommand
  have hInput : (List.ofFn S.message).map e = List.ofFn P.message := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (fun j : Fin 4 => by fin_cases j <;> rfl))
  change remapStep e S.step = P.step
  simp only [remapStep,MBQCDowngradePorts.step,hInput,remap_singleton_word,hWord,List.map_nil]

end MBQCQuantumGrid

end QSampVerif
