import Theorems.Lem_QSampVerif_NativeCircuitChoice
import Theorems.Lem_QSampVerif_NativeForgottenCHSH
import Definitions.QSampVerif_SteaneEncoderCorrectness

set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- Each selector qubit has one reusable control scratch qubit. -/
def width (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => width n k + 1 + 1

/-- The joint amplitudes of the selector and data, with every scratch qubit fresh. -/
noncomputable def state {n : ℕ} : (k : ℕ) → (Qubits k → QState n) → QState (width n k)
  | 0, v => v (fun i => i.elim0)
  | k + 1, v => choiceFresh (fun x => state k (fun y => v (controlCons (x 0) y)) (Fin.tail x))

/-- Select a native circuit for every basis label in a finite control register.
The construction acts on coherent superpositions of labels and data. -/
def circuit {n : ℕ} : (k : ℕ) → (Qubits k → Layered n) → Layered (width n k)
  | 0, c => c (fun i => i.elim0)
  | k + 1, c => nativeCircuitChoice (circuit k (fun x => c (controlCons false x)))
    (circuit k (fun x => c (controlCons true x)))

theorem circuit_run {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (v : Qubits k → QState n) :
    runLayered (circuit k c) (state k v) = state k (fun x => runLayered (c x) (v x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change runLayered (nativeCircuitChoice (circuit k (fun x => c (controlCons false x)))
      (circuit k (fun x => c (controlCons true x))))
      (choiceFresh (fun z => state k (fun y => v (controlCons (z 0) y)) (Fin.tail z))) =
      choiceFresh (fun z => state k (fun y => runLayered (c (controlCons (z 0) y)) (v (controlCons (z 0) y)))
        (Fin.tail z))
    rw [nativeCircuitChoice_run]
    apply congrArg choiceFresh
    funext z
    have h (b : Bool) : runLayered (circuit k (fun x => c (controlCons b x)))
        (state k (fun y => v (controlCons b y))) (Fin.tail z) =
      state k (fun y => runLayered (c (controlCons b y)) (v (controlCons b y))) (Fin.tail z) :=
      congrFun (ih _ _) _
    have hHead (b : Bool) (x : Qubits (width n k)) : controlCons b x 0 = b := rfl
    have hTail (b : Bool) (x : Qubits (width n k)) : Fin.tail (controlCons b x) = x := rfl
    simp only [hHead, hTail]
    cases hb : z 0 <;> simpa only [hb, Bool.false_eq_true, if_false, if_true] using h _

/-- The finite selection overhead depends only on the number of selector
qubits. It is uniform in the sizes of the chosen native circuits. -/
theorem circuit_numInstr_le {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (m : ℕ)
    (h : ∀ x, numInstr (c x) ≤ m) : numInstr (circuit k c) ≤ 152 ^ k * (m + 1) := by
  induction k with
  | zero =>
    simp only [circuit, pow_zero, one_mul]
    exact (h _).trans (Nat.le_succ m)
  | succ k ih =>
    let L := circuit k (fun x => c (controlCons false x))
    let R := circuit k (fun x => c (controlCons true x))
    have hL : numInstr L ≤ 152 ^ k * (m + 1) := ih _ (fun x => h (controlCons false x))
    have hR : numInstr R ≤ 152 ^ k * (m + 1) := ih _ (fun x => h (controlCons true x))
    let C := 152 ^ k * (m + 1)
    have hPos : 1 ≤ C := Nat.succ_le_of_lt (show 0 < C by dsimp only [C]; positivity)
    have hBound := nativeCircuitChoice_numInstr_le L R
    change numInstr (nativeCircuitChoice L R) ≤ _
    rw [pow_succ', mul_assoc]
    change numInstr (nativeCircuitChoice L R) ≤ 152 * C
    omega

theorem state_zero {n : ℕ} (k : ℕ) : state k (fun _ => (0 : QState n)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change choiceFresh (fun z => state k (fun _ => 0) (Fin.tail z)) = _
    rw [ih]
    funext x
    unfold choiceFresh withPacket
    split <;> rfl

theorem state_smul {n : ℕ} (k : ℕ) (a : ℂ) (v : Qubits k → QState n) :
    state k (fun x => a • v x) = a • state k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change choiceFresh (fun z => state k (fun y => a • v (controlCons (z 0) y)) (Fin.tail z)) =
      a • choiceFresh (fun z => state k (fun y => v (controlCons (z 0) y)) (Fin.tail z))
    simp only [ih]
    funext x
    simp only [choiceFresh, withPacket, Pi.smul_apply, smul_eq_mul]
    split <;> simp

/-- Hadamards on the selector wires, leaving the data and clean scratch alone. -/
def prepareUniform (n : ℕ) : (k : ℕ) → Layered (width n k)
  | 0 => []
  | k + 1 =>
    Steane.embedCircuit (coreWire (width n k + 1) 1)
      (Steane.embedCircuit (afterControl (width n k)) (prepareUniform n k) ++ [[.h 0]])

theorem prepareUniform_numInstr (n k : ℕ) : numInstr (prepareUniform n k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hAppend {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
    change numInstr (Steane.embedCircuit (coreWire (width n k + 1) 1)
      (Steane.embedCircuit (afterControl (width n k)) (prepareUniform n k) ++ [[.h 0]])) = k + 1
    rw [NativeRoutedLookup.embedCircuit_numInstr, hAppend, NativeRoutedLookup.embedCircuit_numInstr, ih]
    rfl

noncomputable def selectorScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

noncomputable def blankLabels {n : ℕ} (k : ℕ) (ψ : QState n) (label : Qubits k) : QState n :=
  if label = (fun _ => false) then ψ else 0

private theorem blankLabels_cons {n k : ℕ} (ψ : QState n) (b : Bool) (x : Qubits k) :
    blankLabels (k + 1) ψ (controlCons b x) = if b then 0 else blankLabels k ψ x := by
  have h : controlCons b x = (fun _ => false) ↔ b = false ∧ x = (fun _ => false) := by
    constructor
    · intro he
      exact ⟨congrFun he 0, congrArg Fin.tail he⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
  cases b <;> simp [blankLabels, h]

/-- The native selector preparation gives one amplitude `2^(-k/2)` per
label, for any surrounding data state. -/
theorem prepareUniform_run {n : ℕ} (k : ℕ) (ψ : QState n) :
    runLayered (prepareUniform n k) (state k (blankLabels k ψ)) =
      state k (fun _ => selectorScale ^ k • ψ) := by
  induction k with
  | zero =>
    change ψ = (selectorScale ^ 0) • ψ
    simp
  | succ k ih =>
    let s := width n k
    let v : QState (s + 1) := fun z => state k (fun y => blankLabels (k + 1) ψ (controlCons (z 0) y)) (Fin.tail z)
    let D : Layered (s + 1) := Steane.embedCircuit (afterControl s) (prepareUniform n k)
    let H : Layered (s + 1) := [[.h 0]]
    let m : QState s := state k (fun _ => selectorScale ^ k • ψ)
    change runLayered (Steane.embedCircuit (coreWire (s + 1) 1) (D ++ H)) (choiceFresh v) =
      choiceFresh (fun z => state k (fun _ => selectorScale ^ (k + 1) • ψ) (Fin.tail z))
    have hEmbed : runLayered (Steane.embedCircuit (coreWire (s + 1) 1) (D ++ H)) (choiceFresh v) =
        choiceFresh (runLayered (D ++ H) v) := withPacket_embed _ _ _
    rw [hEmbed]
    apply congrArg choiceFresh
    have hApp : runLayered (D ++ H) v = runLayered H (runLayered D v) := List.foldl_append
    rw [hApp]
    have hV (b : Bool) (x : Qubits s) : v (controlCons b x) =
        if b then 0 else state k (blankLabels k ψ) x := by
      cases b
      · change state k (fun y => blankLabels (k + 1) ψ (controlCons false y)) x = _
        simp only [blankLabels_cons, Bool.false_eq_true, if_false]
      · change state k (fun y => blankLabels (k + 1) ψ (controlCons true y)) x = _
        simp only [blankLabels_cons, if_true, state_zero, Pi.zero_apply]
    have hD (b : Bool) (x : Qubits s) : runLayered D v (controlCons b x) = if b then 0 else m x := by
      have hFiber := congrFun (embedAfterControl_fiber (prepareUniform n k) v b) x
      change runLayered D v (controlCons b x) = _ at hFiber
      rw [hFiber]
      cases b
      · simp only [hV, Bool.false_eq_true, if_false, ih, m]
      · simp only [hV, if_true]
        exact congrFun (Steane.runLayered_zero (prepareUniform n k)) x
    have hH (b : Bool) (x : Qubits s) : runLayered H (runLayered D v) (controlCons b x) = selectorScale * m x := by
      have h := controlHadamard_run (runLayered D v) b x
      change runLayered H (runLayered D v) (controlCons b x) = _ at h
      rw [h, Fintype.sum_bool]
      cases b <;> simp [hD, hadamard, selectorScale]
    funext z
    have hz : controlCons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
    rw [← hz, hH]
    have hScale : state k (fun _ => selectorScale ^ (k + 1) • ψ) = selectorScale • m := by
      rw [pow_succ', mul_smul]
      exact state_smul k _ _
    rw [hScale]
    rfl

/-- The regular-basis dilation is a literal prepare-and-select native circuit. -/
def uniformDilation {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) : Layered (width n k) :=
  prepareUniform n k ++ circuit k c

/-- Place the data in a wider finite selection, preserving every selector and scratch. -/
def placement {n m : ℕ} (e : Fin n ↪ Fin m) : (k : ℕ) → Fin (width n k) ↪ Fin (width m k)
  | 0 => e
  | k + 1 => nativeChoicePlacement (placement e k)

theorem circuit_place {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (c : Qubits k → Layered n) :
    circuit k (fun x => Steane.embedCircuit e (c x)) = Steane.embedCircuit (placement e k) (circuit k c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nativeCircuitChoice (circuit k (fun x => Steane.embedCircuit e (c (controlCons false x))))
      (circuit k (fun x => Steane.embedCircuit e (c (controlCons true x)))) = _
    rw [ih (fun x => c (controlCons false x)),ih (fun x => c (controlCons true x)),nativeCircuitChoice_place]
    rfl

theorem prepareUniform_place {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) :
    prepareUniform m k = Steane.embedCircuit (placement e k) (prepareUniform n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := width n k
    let b := width m k
    let f := placement e k
    have hData : ((afterControl a).trans (coreWire (a + 1) 1)).trans (nativeChoicePlacement f) =
        (f.trans (afterControl b)).trans (coreWire (b + 1) 1) :=
      Function.Embedding.ext fun i => nativeChoicePlacement_core f i
    have hH : Steane.embedCircuit (nativeChoicePlacement f) (Steane.embedCircuit (coreWire (a + 1) 1) [[.h 0]]) =
        Steane.embedCircuit (coreWire (b + 1) 1) [[.h 0]] := by
      change [[Instr.h (nativeChoicePlacement f (coreWire (a + 1) 1 0))]] = [[Instr.h (coreWire (b + 1) 1 0)]]
      rw [nativeChoicePlacement_control]
    change Steane.embedCircuit (coreWire (b + 1) 1)
      (Steane.embedCircuit (afterControl b) (prepareUniform m k) ++ [[.h 0]]) =
      Steane.embedCircuit (nativeChoicePlacement f) (Steane.embedCircuit (coreWire (a + 1) 1)
        (Steane.embedCircuit (afterControl a) (prepareUniform n k) ++ [[.h 0]]))
    simp only [ih,native_embedCircuit_append,hH,native_embedCircuit_trans,hData]
    rfl

theorem uniformDilation_place {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (c : Qubits k → Layered n) :
    uniformDilation k (fun x => Steane.embedCircuit e (c x)) =
      Steane.embedCircuit (placement e k) (uniformDilation k c) := by
  simp only [uniformDilation,native_embedCircuit_append,prepareUniform_place e,circuit_place]

theorem uniformDilation_numInstr_le {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (size : ℕ)
    (hSize : ∀ y, numInstr (c y) ≤ size) : numInstr (uniformDilation k c) ≤ k + 152 ^ k * (size + 1) := by
  have h : numInstr (uniformDilation k c) = numInstr (prepareUniform n k) + numInstr (circuit k c) := by
    simp [uniformDilation, numInstr]
  rw [h, prepareUniform_numInstr]
  exact Nat.add_le_add_left (circuit_numInstr_le k c size hSize) k

theorem uniformDilation_run {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (ψ : QState n) :
    runLayered (uniformDilation k c) (state k (blankLabels k ψ)) =
      state k (fun x => selectorScale ^ k • runLayered (c x) ψ) := by
  have h : runLayered (uniformDilation k c) (state k (blankLabels k ψ)) =
      runLayered (circuit k c) (runLayered (prepareUniform n k) (state k (blankLabels k ψ))) := List.foldl_append
  rw [h, prepareUniform_run k ψ, circuit_run]
  congr 1
  funext x
  rw [Steane.runLayered_smul]

end QSampVerif.NativeFiniteChoice
