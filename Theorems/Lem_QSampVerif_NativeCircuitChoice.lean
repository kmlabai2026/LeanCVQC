import Theorems.Lem_QSampVerif_NativeControlledWord
import Theorems.Lem_QSampVerif_NativeControlReflection
import Theorems.Lem_QSampVerif_NativePacketResponse
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeControlledGates NativePacket

private def choiceLayout (n : ℕ) : ControlledWordLayout n (n + 1 + 1) where
  data := (afterControl n).trans (coreWire (n + 1) 1)
  control := coreWire (n + 1) 1 0
  scratch := packetWire (n + 1) 1 0
  controlOffData i h := (Fin.succ_ne_zero i) ((coreWire (n + 1) 1).injective h).symm
  scratchOffData i h := by
    have hVal := congrArg Fin.val h
    change n + 1 + 0 = i.val + 1 at hVal
    have hi := i.isLt
    omega
  distinct h := by
    have hVal := congrArg Fin.val h
    change 0 = n + 1 + 0 at hVal
    omega

private def selectTrue {n : ℕ} (c : Layered n) : Layered (n + 1 + 1) := (choiceLayout n).circuit c.flatten

noncomputable def choiceFresh {n : ℕ} (ψ : QState (n + 1)) : QState (n + 1 + 1) :=
  withPacket ψ (fun _ => false)

private noncomputable def chooseData {n : ℕ} (c : Layered n) (ψ : QState (n + 1)) : QState (n + 1) :=
  fun x => if x 0 then runLayered (Steane.embedCircuit (afterControl n) c) ψ x else ψ x

private theorem chooseData_fiber {n : ℕ} (c : Layered n) (ψ : QState (n + 1)) (b : Bool) (x : Qubits n) :
    chooseData c ψ (controlCons b x) =
      if b then runLayered c (fun y => ψ (controlCons b y)) x else ψ (controlCons b x) := by
  have h := congrFun (embedAfterControl_fiber c ψ b) x
  cases b
  · rfl
  · exact h

private theorem flatten_embedTwice {n p m : ℕ} (u : Fin n ↪ Fin p) (v : Fin p ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit v (Steane.embedCircuit u c)).flatten = c.flatten.map (Steane.embedInstr (u.trans v)) := by
  have h (g : Instr n) : Steane.embedInstr v (Steane.embedInstr u g) = Steane.embedInstr (u.trans v) g := by
    cases g <;> rfl
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change ((l.map (Steane.embedInstr u)).map (Steane.embedInstr v)) ++
      (Steane.embedCircuit v (Steane.embedCircuit u ls)).flatten =
      (l ++ ls.flatten).map (Steane.embedInstr (u.trans v))
    rw [ih, List.map_append, List.map_map]
    rw [show (Steane.embedInstr v ∘ Steane.embedInstr u) = Steane.embedInstr (u.trans v) from funext h]

private theorem packetOne_blank {n : ℕ} (x : Qubits (n + 1)) :
    (x ∘ packetWire n 1 = fun _ => false) ↔ x (packetWire n 1 0) = false := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext j
    exact (congrArg x (congrArg (packetWire n 1) (Subsingleton.elim j 0))).trans h

private theorem selectTrue_run {n : ℕ} (c : Layered n) (ψ : QState (n + 1)) :
    runLayered (selectTrue c) (choiceFresh ψ) = choiceFresh (chooseData c ψ) := by
  funext x
  let L := choiceLayout n
  let D := coreWire (n + 1) 1
  by_cases h : x L.scratch = false
  · have hBlank : x ∘ packetWire (n + 1) 1 = fun _ => false := (packetOne_blank x).mpr h
    rw [selectTrue, L.run c.flatten _ x h]
    change (if x (D 0) then runLayer (c.flatten.map (Steane.embedInstr ((afterControl n).trans D))) (choiceFresh ψ) x
      else choiceFresh ψ x) = _
    rw [← flatten_embedTwice (afterControl n) D c, ← runLayered_eq_runLayer_flatten]
    unfold choiceFresh
    rw [withPacket_embed]
    simp only [withPacket, hBlank, if_true, chooseData]
    rfl
  · have hOne : x L.scratch = true := Bool.eq_true_of_not_eq_false h
    have hDirty (y : Qubits (n + 1 + 1)) (hy : y L.scratch = true) : choiceFresh ψ y = 0 := by
      have hN : ¬ y ∘ packetWire (n + 1) 1 = (fun _ => false) := by
        intro hn
        have hz := (packetOne_blank y).mp hn
        change y L.scratch = false at hz
        simp [hy] at hz
      exact if_neg hN
    rw [selectTrue, L.clean c.flatten _ hDirty _ hOne]
    have hN : ¬ x ∘ packetWire (n + 1) 1 = (fun _ => false) := fun hp => h ((packetOne_blank x).mp hp)
    exact (if_neg hN).symm

private def controlFlip {n : ℕ} : Layered (n + 1 + 1) := Steane.embedCircuit (coreWire (n + 1) 1) [[.x 0]]

private theorem controlFlip_run {n : ℕ} (ψ : QState (n + 1)) :
    runLayered controlFlip (choiceFresh ψ) = choiceFresh (runLayered [[.x 0]] ψ) :=
  withPacket_embed _ _ _

private theorem flip_fiber {n : ℕ} (ψ : QState (n + 1)) (b : Bool) (x : Qubits n) :
    runLayered [[.x 0]] ψ (controlCons b x) = ψ (controlCons (!b) x) := by
  rw [show runLayered [[.x 0]] ψ (controlCons b x) = (Instr.x 0).apply ψ (controlCons b x) from rfl, x_apply_update]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    rfl

private theorem run_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

/-- Select two arbitrary Clifford+T circuits coherently with one control
and a single reusable scratch qubit. -/
def nativeCircuitChoice {n : ℕ} (whenFalse whenTrue : Layered n) : Layered (n + 1 + 1) :=
  controlFlip ++ selectTrue whenFalse ++ controlFlip ++ selectTrue whenTrue

/-- Extend a placement of the data to a choice's leading control and trailing scratch. -/
def nativeChoicePlacement {n m : ℕ} (e : Fin n ↪ Fin m) : Fin (n + 1 + 1) ↪ Fin (m + 1 + 1) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((((finSuccEquiv n).toEmbedding.trans (e.optionMap.trans (finSuccEquiv m).symm.toEmbedding)).sumMap
      (Function.Embedding.refl (Fin 1))).trans finSumFinEquiv.toEmbedding)

theorem nativeChoicePlacement_core {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) :
    nativeChoicePlacement e (coreWire (n + 1) 1 i.succ) = coreWire (m + 1) 1 (e i).succ := by
  simp only [nativeChoicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  change Fin.castAdd 1 ((finSuccEquiv m).symm (e.optionMap ((finSuccEquiv n) i.succ))) =
    Fin.castAdd 1 (e i).succ
  rw [finSuccEquiv_succ]
  rfl

theorem nativeChoicePlacement_control {n m : ℕ} (e : Fin n ↪ Fin m) :
    nativeChoicePlacement e (coreWire (n + 1) 1 0) = coreWire (m + 1) 1 0 := by
  simp only [nativeChoicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  change Fin.castAdd 1 ((finSuccEquiv m).symm (e.optionMap ((finSuccEquiv n) 0))) = Fin.castAdd 1 0
  rw [finSuccEquiv_zero]
  rfl

theorem nativeChoicePlacement_scratch {n m : ℕ} (e : Fin n ↪ Fin m) :
    nativeChoicePlacement e (packetWire (n + 1) 1 0) = packetWire (m + 1) 1 0 := by
  simp only [nativeChoicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,packetWire,
    Fin.natAddEmb_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem nativeCircuitChoice_place {n m : ℕ} (e : Fin n ↪ Fin m) (a b : Layered n) :
    nativeCircuitChoice (Steane.embedCircuit e a) (Steane.embedCircuit e b) =
      Steane.embedCircuit (nativeChoicePlacement e) (nativeCircuitChoice a b) := by
  have hFlat (c : Layered n) : (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
    induction c with
    | nil => rfl
    | cons l ls ih =>
      change l.map (Steane.embedInstr e) ++ (Steane.embedCircuit e ls).flatten =
        (l ++ ls.flatten).map (Steane.embedInstr e)
      rw [ih,List.map_append]
  have hSelect (c : Layered n) : selectTrue (Steane.embedCircuit e c) =
      Steane.embedCircuit (nativeChoicePlacement e) (selectTrue c) := by
    simp only [selectTrue,hFlat]
    exact (choiceLayout n).circuit_place (choiceLayout m) e (nativeChoicePlacement e)
      (fun i => (nativeChoicePlacement_core e i).symm) (nativeChoicePlacement_control e).symm
      (nativeChoicePlacement_scratch e).symm _
  have hFlip : (controlFlip : Layered (m + 1 + 1)) =
      Steane.embedCircuit (nativeChoicePlacement e) (controlFlip : Layered (n + 1 + 1)) := by
    change [[Instr.x (coreWire (m + 1) 1 0)]] =
      [[Instr.x (nativeChoicePlacement e (coreWire (n + 1) 1 0))]]
    rw [nativeChoicePlacement_control]
  simp only [nativeCircuitChoice,native_embedCircuit_append,← hSelect,← hFlip]

theorem nativeCircuitChoice_numInstr_le {n : ℕ} (a b : Layered n) :
    numInstr (nativeCircuitChoice a b) ≤ 75 * (numInstr a + numInstr b) + 2 := by
  have hApp (u v : Layered (n + 1 + 1)) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hA := (choiceLayout n).circuit_numInstr_le a.flatten
  have hB := (choiceLayout n).circuit_numInstr_le b.flatten
  have hFlat (c : Layered n) : c.flatten.length = numInstr c := by simp [numInstr, List.length_flatten]
  rw [hFlat] at hA hB
  simp only [nativeCircuitChoice, selectTrue, controlFlip, hApp, NativeRoutedLookup.embedCircuit_numInstr]
  have hOne : numInstr ([[Instr.x (0 : Fin (n + 1))]] : Layered (n + 1)) = 1 := rfl
  rw [hOne]
  omega

theorem nativeCircuitChoice_run {n : ℕ} (whenFalse whenTrue : Layered n) (ψ : QState (n + 1)) :
    runLayered (nativeCircuitChoice whenFalse whenTrue) (choiceFresh ψ) = choiceFresh (fun z =>
      runLayered (if z 0 then whenTrue else whenFalse) (fun x => ψ (controlCons (z 0) x)) (Fin.tail z)) := by
  simp only [nativeCircuitChoice, run_append, controlFlip_run, selectTrue_run]
  apply congrArg choiceFresh
  funext z
  have hz : controlCons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
  let b := z 0
  let x := Fin.tail z
  have h (c : Bool) (y : Qubits n) :
      chooseData whenTrue (runLayered [[.x 0]] (chooseData whenFalse (runLayered [[.x 0]] ψ))) (controlCons c y) =
        runLayered (if c then whenTrue else whenFalse) (fun q => ψ (controlCons c q)) y := by
    cases c <;> simp only [chooseData_fiber, flip_fiber, Bool.false_eq_true, if_false, if_true,
      Bool.not_false, Bool.not_true]
  exact (congrArg (chooseData whenTrue (runLayered [[.x 0]] (chooseData whenFalse (runLayered [[.x 0]] ψ)))) hz).symm.trans
    (h b x)

end QSampVerif
