import Theorems.Lem_QSampVerif_CCZUseHonestProgram
import Theorems.Lem_QSampVerif_CCZUseComplexChronology

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped Matrix

private def extendUse {n : ℕ} (d : Qubits 6) (a : Qubits n) : Qubits 6 :=
  fun i => if h : i.val < n then a ⟨i.val,h⟩ else d i

private def sliceUse {Ref : Type*} {n : ℕ} (d : Qubits 6) (f : UsePlain 6 Ref) : UsePlain n Ref :=
  fun a r => f (extendUse d a) r

private theorem extendUse_wire {n : ℕ} (hn : n ≤ 6) (d : Qubits 6) (a : Qubits n) (i : Fin n) :
    extendUse d a (Fin.castLE hn i) = a i := dif_pos i.isLt

private theorem extendUse_update {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (a : Qubits n) (j : Fin n) (b : Bool) :
    extendUse d (Function.update a j b) = Function.update (extendUse d a) (Fin.castLE hn j) b := by
  funext i
  by_cases he : i = Fin.castLE hn j
  · rw [he, extendUse_wire, Function.update_self, Function.update_self]
  rw [Function.update_of_ne he]
  unfold extendUse
  split
  · have hne : (⟨i.val, ‹i.val < n›⟩ : Fin n) ≠ j := fun e => he (Fin.ext (congrArg (fun i : Fin n => i.val) e))
    rw [Function.update_of_ne hne]
  · rfl

private theorem extendUse_snoc {n : ℕ} (hn : n+1 ≤ 6) (d : Qubits 6) (a : Qubits n) (b : Bool) :
    extendUse d (Fin.snoc a b) =
      Function.update (extendUse d a) (Fin.castLE hn (Fin.last n)) b := by
  funext i
  classical
  by_cases he : i = Fin.castLE hn (Fin.last n)
  · rw [he, extendUse_wire, Function.update_self, Fin.snoc_last]
  rw [Function.update_of_ne he]
  by_cases hi : i.val < n
  · have hp : i.val < n+1 := by omega
    simp only [extendUse, dif_pos hi, dif_pos hp]
    exact Fin.snoc_castSucc (α := fun _ => Bool) b a ⟨i.val,hi⟩
  · have hi' : ¬i.val < n+1 := by
      have hne : i.val ≠ n := fun e => he (Fin.ext e)
      omega
    simp only [extendUse, dif_neg hi, dif_neg hi']

private theorem sliceUse_cnot {Ref : Type*} {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (a b : Fin n) (h : a ≠ b) (f : UsePlain 6 Ref) :
    logicalCNOTAt (useAddressPair a b h) (sliceUse d f) =
      sliceUse d (fun y r => (Instr.cnot (Fin.castLE hn a) (Fin.castLE hn b)
        (fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e)))).apply (fun x => f x r) y) := by
  funext x r
  change f (extendUse d (Function.update x b (xor (x a) (x b)))) r =
    f (Function.update (extendUse d x) (Fin.castLE hn b)
      (xor (extendUse d x (Fin.castLE hn b)) (extendUse d x (Fin.castLE hn a)))) r
  rw [extendUse_update hn, extendUse_wire hn, extendUse_wire hn, Bool.xor_comm]

private theorem hadamard_eq_hMat (a b : Bool) : hadamard a b = hMat a b := by
  cases a <;> cases b <;> simp [hadamard,hMat]

private theorem sliceUse_h {Ref : Type*} {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (i : Fin n) (f : UsePlain 6 Ref) :
    logicalHadamardAt i (sliceUse d f) =
      sliceUse d (fun y r => (Instr.h (Fin.castLE hn i)).apply (fun x => f x r) y) := by
  funext x r
  unfold logicalHadamardAt sliceUse Instr.apply apply1
  simp only [extendUse_update hn, extendUse_wire hn, hadamard_eq_hMat]

private theorem sliceUse_controlled {Ref : Type*} {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (a b : Fin n) (h : a ≠ b) (g j : Fin 3) (t : Reports) (f : UsePlain 6 Ref) :
    (if useDecodedBit t j then logicalCNOTAt (useAddressPair a b h) (sliceUse d f) else sliceUse d f) =
      sliceUse d (fun y r =>
        (NativeUseInstruction.controlledCNOT g (Fin.castLE hn a) (Fin.castLE hn b)
          (fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))) j).apply t (fun x => f x r) y) := by
  cases hd : useDecodedBit t j
  · simp only [hd, Bool.false_eq_true, if_false, NativeUseInstruction.apply, id_eq]
  · simp only [hd, if_true, NativeUseInstruction.apply]
    exact sliceUse_cnot hn d a b h f

private theorem sliceUse_measure {Ref : Type*} {n : ℕ} (hn : n+1 ≤ 6) (d : Qubits 6)
    (basis : MeasurementBasis) (j : Fin 3) (t : Reports) (f : UsePlain 6 Ref)
    (hd : d (Fin.castLE hn (Fin.last n)) = useDecodedBit t j) :
    logicalReadLast (n := n) basis (useDecodedBit t j) (sliceUse d f) =
      sliceUse d (fun y r => (NativeUseInstruction.measure (Fin.castLE hn (Fin.last n)) basis j).apply
        t (fun x => f x r) y) := by
  funext x r
  let i := Fin.castLE hn (Fin.last n)
  let b := useDecodedBit t j
  have hb : extendUse d x i = b := by
    unfold i extendUse b
    rw [dif_neg (by simp)]
    exact hd
  cases basis with
  | x =>
    change (∑ y, hadamard b y * f (extendUse d (Fin.snoc x y)) r) =
      if extendUse d x i = b then (Instr.h i).apply (fun y => f y r) (extendUse d x) else 0
    rw [if_pos hb]
    simp only [extendUse_snoc hn, Instr.apply, apply1, hb, hadamard_eq_hMat]
    rfl
  | z =>
    change f (extendUse d (Fin.snoc x b)) r =
      if extendUse d x i = b then f (extendUse d x) r else 0
    rw [if_pos hb, extendUse_snoc hn, ← hb]
    exact congrArg (fun y => f y r) (Function.update_eq_self i (extendUse d x))

private theorem x_at_apply (i : Fin 6) (f : QState 6) (a : Qubits 6) :
    (Instr.x i).apply f a = f (Function.update a i (!a i)) := by
  cases h : a i <;> simp [Instr.apply, apply1, xMat, h]

private theorem s_once_apply (i : Fin 6) (f : QState 6) (a : Qubits 6) :
    (Instr.s i).apply f a = (if a i then Complex.I else 1) * f a := by
  have hu (b : Bool) (h : a i = b) : Function.update a i b = a := by
    rw [← h, Function.update_eq_self]
  cases ha : a i <;> simp [Instr.apply, apply1, sMat, ha, hu _ ha]

private theorem s_twice_apply (i : Fin 6) (f : QState 6) (a : Qubits 6) :
    (Instr.s i).apply ((Instr.s i).apply f) a = (if a i then -1 else 1) * f a := by
  rw [s_once_apply, s_once_apply]
  cases a i <;> simp [← mul_assoc, Complex.I_mul_I]

private theorem sliceUse_pauli {Ref : Type*} {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (i : Fin n) (x z : Bool) (hAxis : (x && z) = false) (j : Fin 3) (t : Reports) (f : UsePlain 6 Ref) :
    logicalFrameAt i (x && useDecodedBit t j) (z && useDecodedBit t j) (sliceUse d f) =
      sliceUse d (fun y r => (NativeUseInstruction.pauli (Fin.castLE hn i) x z j).apply t (fun a => f a r) y) := by
  funext a r
  cases h : useDecodedBit t j <;> cases x <;> cases z <;>
    simp only [logicalFrameAt, sliceUse, NativeUseInstruction.apply, h, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, if_false, if_true, Bool.xor_false, Bool.xor_true,
      Function.update_eq_self, extendUse_update hn, x_at_apply, s_twice_apply, extendUse_wire hn] <;>
    simp_all


/-- The literal schedule that drops each measured wire immediately has the
same logical branch as the parked-wire formulation of the injection proof. -/
theorem nativeHonestUseProgram_logical_apply {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (t : Reports) (f : UsePlain 6 Ref) (x : Qubits 3) (r : Ref) :
    (nativeHonestUseProgram split tr π aux t).logical f x r =
      (nativeUseInstructions.foldl (fun g op => op.apply t g) (fun y => f y r))
        ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] := by
  let d : Qubits 6 := ![false,false,false,t.2.2,t.2.1,t.1]
  have hFull : sliceUse (n := 6) d f = f := by
    funext y q
    have h (i : Fin 6) : extendUse d y i = y i := dif_pos i.isLt
    exact congrArg (fun z => f z q) (funext h)
  have hSlice : extendUse d x = ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] := by
    funext i
    fin_cases i <;> rfl
  have hx (g : UsePlain 6 Ref) := sliceUse_measure (n := 5) (by decide) d .x 0 t g rfl
  have hz4 (g : UsePlain 6 Ref) := sliceUse_measure (n := 4) (by decide) d .z 1 t g rfl
  have hz3 (g : UsePlain 6 Ref) := sliceUse_measure (n := 3) (by decide) d .z 2 t g rfl
  have hp2 (g : UsePlain 6 Ref) := sliceUse_pauli (n := 5) (by decide) d 2 false true rfl 0 t g
  have hp1 (g : UsePlain 6 Ref) := sliceUse_pauli (n := 4) (by decide) d 1 true false rfl 1 t g
  have hp0 (g : UsePlain 6 Ref) := sliceUse_pauli (n := 3) (by decide) d 0 true false rfl 2 t g
  have hCnot {n : ℕ} (hn : n ≤ 6) (a b : Fin n) (h : a ≠ b) (g : UsePlain 6 Ref) :=
    sliceUse_cnot hn d a b h g
  have hH {n : ℕ} (hn : n ≤ 6) (i : Fin n) (g : UsePlain 6 Ref) :=
    sliceUse_h hn d i g
  have hC {n : ℕ} (hn : n ≤ 6) (a b : Fin n) (h : a ≠ b) (e j : Fin 3) (g : UsePlain 6 Ref) :=
    sliceUse_controlled hn d a b h e j t g
  conv_lhs => rw [← hFull]
  simp only [nativeHonestUseProgram, HonestUseProgram.logical, cnotUseStage, hadamardUseStage,
    measureUseStage, controlledUseStage, pauliUseStage]
  rw [hCnot (by decide) 0 3 (by decide), hCnot (by decide) 1 4 (by decide),
    hH (by decide) 5, hCnot (by decide) 5 2 (by decide), hx,
    hH (by decide) 1, hC (by decide) 0 1 (by decide) 0 0, hH (by decide) 1, hp2, hz4,
    hC (by decide) 0 2 (by decide) 1 1, hp1, hz3,
    hC (by decide) 1 2 (by decide) 2 2, hp0, hH (by decide) 2]
  simp only [sliceUse, hSlice, nativeUseInstructions, List.foldl_cons, List.foldl_nil]
  rfl

/-- The normalized ideal CCZ action of the decoded address-level schedule,
before multiplying by its independent physical trap/gadget scalar. -/
theorem nativeHonestUseProgram_logical_ccz {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (t : Reports) (ψ : UsePlain 3 Ref) :
    (nativeHonestUseProgram split tr π aux t).logical
      (fun y q => (magicState (y 0,y 1,y 2) : ℂ) * ψ ![y 3,y 4,y 5] q) =
      (branchScale : ℂ) • logicalInstruction (.ccz 0 1 2) ψ := by
  funext x r
  rw [nativeHonestUseProgram_logical_apply]
  let ψ' : Bits → Ref → ℂ := fun b q => ψ ![b.1,b.2.1,b.2.2] q
  have h := nativeUseInstructions_apply_complex t ψ' x r
  have hx : ![x 0,x 1,x 2] = x := by
    funext j
    fin_cases j <;> rfl
  change _ = (branchScale : ℂ) * (if x 0 && x 1 && x 2 then -ψ x r else ψ x r)
  rw [h]
  unfold ψ'
  simp only [hx, sign, Complex.ofReal_mul]
  split <;> simp

end QSampVerif.CCZInjection
