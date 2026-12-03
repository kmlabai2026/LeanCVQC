import Theorems.Lem_QSampVerif_NativeHeadPhase

set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- Pack a coherent selector bit with arbitrary data and a fresh control
scratch wire at the end. -/
noncomputable def retainedSelector {n : ℕ} (v : Bool → QState n) : QState (n + 1 + 1) :=
  choiceFresh (fun x => v (x 0) (Fin.tail x))

/-- Carry a native circuit on the data underneath a retained selector. -/
def underSelector {n : ℕ} (c : Layered n) : Layered (n + 1 + 1) :=
  Steane.embedCircuit (coreWire (n + 1) 1) (Steane.embedCircuit (afterControl n) c)

theorem run_underSelector {n : ℕ} (c : Layered n) (v : Bool → QState n) :
    runLayered (underSelector c) (retainedSelector v) =
      retainedSelector (fun b => runLayered c (v b)) := by
  unfold underSelector retainedSelector
  unfold choiceFresh
  rw [withPacket_embed]
  apply congrArg (fun w => withPacket w (fun _ => false))
  funext x
  let b := x 0
  let y := Fin.tail x
  have hx : controlCons b y = x := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  have h := congrFun (embedAfterControl_fiber c
    (fun z => v (z 0) (Fin.tail z)) b) y
  rw [hx] at h
  exact h

theorem run_underSelector_pair {n : ℕ} (c : Layered n) (v : Qubits 2 → QState n) :
    runLayered (underSelector (underSelector c)) (state 2 v) =
      state 2 (fun b => runLayered c (v b)) := by
  change runLayered (underSelector (underSelector c))
    (retainedSelector (fun b => retainedSelector (fun d =>
      v (controlCons b (controlCons d (fun i : Fin 0 => i.elim0)))))) =
    retainedSelector (fun b => retainedSelector (fun d =>
      runLayered c (v (controlCons b (controlCons d (fun i : Fin 0 => i.elim0))))))
  rw [run_underSelector]
  apply congrArg retainedSelector
  funext b
  rw [run_underSelector]

@[simp] theorem underSelector_numInstr {n : ℕ} (c : Layered n) :
    numInstr (underSelector c) = numInstr c := by
  rw [underSelector, NativeRoutedLookup.embedCircuit_numInstr, NativeRoutedLookup.embedCircuit_numInstr]

/-- Flip the leading selector bit with one physical X gate. -/
def flipSelector (n : ℕ) : Layered (n + 1 + 1) :=
  Steane.embedCircuit (coreWire (n + 1) 1) [[.x 0]]

theorem run_flipSelector {n : ℕ} (v : Bool → QState n) :
    runLayered (flipSelector n) (retainedSelector v) = retainedSelector (fun b => v (!b)) := by
  change runLayered (Steane.embedCircuit (coreWire (n + 1) 1) [[.x 0]]) (withPacket _ _) = _
  rw [withPacket_embed]
  apply congrArg choiceFresh
  funext x
  have hUpdate (d : Bool) : Function.update x 0 d = controlCons d (Fin.tail x) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
  change (Instr.x (0 : Fin (n + 1))).apply (fun y => v (y 0) (Fin.tail y)) x = v (!(x 0)) (Fin.tail x)
  cases h : x 0 <;> simp [Instr.apply, apply1, xMat, hUpdate, controlCons, h]

@[simp] theorem flipSelector_numInstr (n : ℕ) : numInstr (flipSelector n) = 1 := by
  exact NativeRoutedLookup.embedCircuit_numInstr _ _

/-- Adding a fixed clean packet preserves the sum of squared amplitudes. -/
theorem withPacket_bornWeight {n p : ℕ} (ψ : QState n) (a : Qubits p) :
    bornWeight (withPacket ψ a) = bornWeight ψ := by
  simpa only [bornWeight, if_true] using withPacket_event ψ a (fun _ => true)

private theorem retainedSelector_bornWeight {n : ℕ} (v : Bool → QState n) :
    bornWeight (retainedSelector v) = ∑ b : Bool, bornWeight (v b) := by
  unfold retainedSelector choiceFresh
  rw [withPacket_bornWeight]
  unfold bornWeight
  let f (p : Bool × Qubits n) : ℝ := ‖v p.1 p.2‖ ^ 2
  calc
    _ = ∑ p, f p := Fintype.sum_equiv (controlSplit n) _ f (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type f

/-- All coherent selector branches have their original norm and each
selector scratch wire remains in a fixed basis state. -/
theorem state_bornWeight {n : ℕ} (k : ℕ) (v : Qubits k → QState n) :
    bornWeight (state k v) = ∑ t, bornWeight (v t) := by
  induction k with
  | zero =>
    let t : Qubits 0 := fun i => i.elim0
    change bornWeight (v t) = ∑ u, bornWeight (v u)
    have h : (Finset.univ : Finset (Qubits 0)) = {t} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim i t
    rw [h, Finset.sum_singleton]
  | succ k ih =>
    change bornWeight (retainedSelector (fun b => state k (fun t => v (controlCons b t)))) = _
    rw [retainedSelector_bornWeight]
    simp only [ih]
    let f (p : Bool × Qubits k) : ℝ := bornWeight (v (controlCons p.1 p.2))
    calc
      _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
      _ = _ := Fintype.sum_equiv (controlSplit k).symm f _ (fun _ => rfl)

end QSampVerif.NativeFiniteChoice
