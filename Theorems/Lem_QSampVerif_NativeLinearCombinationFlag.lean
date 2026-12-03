import Theorems.Lem_QSampVerif_NativeLinearCombination
import Theorems.Lem_QSampVerif_NativeFiniteInput

set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket

private theorem sum_controlCons {A : Type*} [AddCommMonoid A] (k : ℕ) (f : Qubits (k + 1) → A) :
    (∑ x, f x) = ∑ b : Bool, ∑ y : Qubits k, f (controlCons b y) := by
  calc
    _ = ∑ x, f (controlCons ((controlSplit k) x).1 ((controlSplit k) x).2) :=
      Finset.sum_congr rfl fun x _ => congrArg f (Fin.cons_self_tail x).symm
    _ = ∑ p : Bool × Qubits k, f (controlCons p.1 p.2) :=
      (controlSplit k).sum_comp (fun p => f (controlCons p.1 p.2))
    _ = _ := Fintype.sum_prod_type (fun p : Bool × Qubits k => f (controlCons p.1 p.2))

theorem state_dataEvent {n : ℕ} (k : ℕ) (v : Qubits k → QState n) (event : Qubits n → Bool) :
    (∑ x : Qubits (width n k), if event (x ∘ bodyWire n k) then ‖state k v x‖ ^ 2 else 0) =
      ∑ t : Qubits k, ∑ x : Qubits n, if event x then ‖v t x‖ ^ 2 else 0 := by
  induction k with
  | zero =>
    let z : Qubits 0 := fun i => i.elim0
    have h (x : Qubits 0) : x = z := Subsingleton.elim _ _
    have hb (x : Qubits n) : x ∘ bodyWire n 0 = x := by
      funext i
      apply congrArg x
      apply Fin.ext
      exact Nat.zero_add i.val
    change (∑ x : Qubits n, if event (x ∘ bodyWire n 0) then ‖v z x‖ ^ 2 else 0) = _
    simp only [hb, h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      pow_zero, one_nsmul]
  | succ k ih =>
    let s := width n k
    let φ : QState (s + 1) := fun z => state k (fun t => v (controlCons (z 0) t)) (Fin.tail z)
    let ok (z : Qubits (s + 1)) := event (Fin.tail z ∘ bodyWire n k)
    have hb (x : Qubits (s + 1 + 1)) :
        event (x ∘ bodyWire n (k + 1)) = ok (x ∘ coreWire (s + 1) 1) := by
      apply congrArg event
      funext i
      apply congrArg x
      apply Fin.ext
      change k + 1 + i.val = k + i.val + 1
      omega
    change (∑ x : Qubits (s + 1 + 1), if event (x ∘ bodyWire n (k + 1)) then
        ‖withPacket φ (fun _ : Fin 1 => false) x‖ ^ 2 else 0) = _
    simp only [hb]
    rw [withPacket_event, sum_controlCons s]
    rw [sum_controlCons k]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact ih (fun t => v (controlCons b t))

private theorem withPacket_add {n packet : ℕ} (u v : QState n) (x : Qubits packet) :
    withPacket (u + v) x = withPacket u x + withPacket v x := by
  funext y
  simp only [withPacket, Pi.add_apply]
  split <;> simp

private theorem withPacket_smul {n packet : ℕ} (c : ℂ) (u : QState n) (x : Qubits packet) :
    withPacket (c • u) x = c • withPacket u x := by
  funext y
  simp only [withPacket, Pi.smul_apply]
  split <;> simp

private theorem mixLabels_withPacket {n packet : ℕ} (k : ℕ) (v : Qubits k → QState n)
    (x : Qubits packet) (b : Qubits k) :
    mixLabels k (fun j => withPacket (v j) x) b = withPacket (mixLabels k v b) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mixLabels, Fintype.sum_bool, ih, withPacket_add, withPacket_smul]

private def marker (n : ℕ) : Fin (n + 1) := packetWire n 1 0

private theorem marker_run {n : ℕ} (ψ : QState n) :
    runLayered [[.x (marker n)]] (withPacket ψ (fun _ : Fin 1 => false)) =
      withPacket ψ (fun _ : Fin 1 => true) := by
  funext x
  change (Instr.x (marker n)).apply (withPacket ψ (fun _ : Fin 1 => false)) x = _
  rw [x_apply_update]
  have hCore : Function.update x (marker n) (!x (marker n)) ∘ coreWire n 1 = x ∘ coreWire n 1 := by
    funext i
    have hne : coreWire n 1 i ≠ marker n := by
      intro he
      have h := congrArg Fin.val he
      change i.val = n + 0 at h
      have hi := i.isLt
      omega
    exact Function.update_of_ne hne _ _
  have hVal : Function.update x (marker n) (!x (marker n)) (packetWire n 1 0) = !x (marker n) :=
    Function.update_self _ _ _
  have hOne (h : Bool) : (Function.update x (marker n) (!x (marker n)) ∘ packetWire n 1 = fun _ => h) ↔
      (!x (marker n)) = h := by
    constructor
    · intro he
      have h0 := congrFun he 0
      change Function.update x (marker n) (!x (marker n)) (packetWire n 1 0) = h at h0
      rwa [hVal] at h0
    · intro he
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change Function.update x (marker n) (!x (marker n)) (packetWire n 1 0) = h
      rwa [hVal]
  have hTrue : (x ∘ packetWire n 1 = fun _ => true) ↔ x (marker n) = true := by
    constructor
    · exact fun he => congrFun he 0
    · intro he
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact he
  simp only [withPacket, hCore, hOne false, hTrue]
  cases x (marker n) <;> rfl

private theorem marker_event {n : ℕ} (ψ : QState n) (b : Bool) :
    (∑ x : Qubits (n + 1), if x (marker n) then ‖withPacket ψ (fun _ : Fin 1 => b) x‖ ^ 2 else 0) =
      if b then bornWeight ψ else 0 := by
  have hLocal (x : Qubits (n + 1)) :
      (if x (marker n) then ‖withPacket ψ (fun _ : Fin 1 => b) x‖ ^ 2 else 0) =
        if b then ‖withPacket ψ (fun _ : Fin 1 => b) x‖ ^ 2 else 0 := by
    by_cases h : x ∘ packetWire n 1 = fun _ => b
    · simp [show x (marker n) = b from congrFun h 0]
    · simp [withPacket, h]
  simp only [hLocal]
  cases b
  · simp
  · simp only [if_true]
    simpa only [if_true, bornWeight] using withPacket_event ψ (fun _ : Fin 1 => true) (fun _ => true)

private def markerWords (n k : ℕ) (b : Qubits k) : Layered (n + 1) :=
  if b = (fun _ => false) then [[.x (marker n)]] else []

/-- A one-bit native effect measures the all-zero selector outcome after
coherently combining the chosen words. -/
def linearCombinationFlag {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) : Layered (width (n + 1) k) :=
  linearCombination k (fun b => Steane.embedCircuit (coreWire n 1) (c b)) ++ circuit k (markerWords n k)

theorem linearCombinationFlag_numInstr_le {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (m : ℕ)
    (hSize : ∀ j, numInstr (c j) ≤ m) :
    numInstr (linearCombinationFlag k c) ≤ 2 * k + 152 ^ k * (m + 3) := by
  have hSel := linearCombination_numInstr_le k (fun j => Steane.embedCircuit (coreWire n 1) (c j)) m
    (fun j => by rw [NativeRoutedLookup.embedCircuit_numInstr]; exact hSize j)
  have hMark (j : Qubits k) : numInstr (markerWords n k j) ≤ 1 := by
    unfold markerWords
    split <;> simp [numInstr]
  have hEnd := circuit_numInstr_le k (markerWords n k) 1 hMark
  have hApp (u v : Layered (width (n + 1) k)) : numInstr (u ++ v) = numInstr u + numInstr v := by
    simp [numInstr]
  rw [linearCombinationFlag, hApp, show m + 3 = (m + 1) + 2 by omega, Nat.mul_add]
  simpa only [Nat.add_assoc] using Nat.add_le_add hSel hEnd

def linearCombinationFlag_answer {n : ℕ} (k : ℕ) : Fin (width (n + 1) k) :=
  bodyWire (n + 1) k (marker n)

theorem linearCombinationFlag_value {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (ψ : QState n) :
    (∑ x : Qubits (width (n + 1) k), if x (linearCombinationFlag_answer k) then
      ‖runLayered (linearCombinationFlag k c)
        (state k (blankLabels k (withPacket ψ (fun _ : Fin 1 => false)))) x‖ ^ 2 else 0) =
      (((2 : ℝ) ^ k)⁻¹) ^ 2 * bornWeight (∑ x, runLayered (c x) ψ) := by
  let φ (b : Qubits k) := selectorScale ^ k • runLayered (c b) ψ
  let v := mixLabels k φ
  have hAppend (a b : Layered (width (n + 1) k)) (η : QState (width (n + 1) k)) :
      runLayered (a ++ b) η = runLayered b (runLayered a η) := List.foldl_append
  have hInitial (b : Qubits k) : selectorScale ^ k • runLayered (Steane.embedCircuit (coreWire n 1) (c b))
        (withPacket ψ (fun _ : Fin 1 => false)) = withPacket (φ b) (fun _ : Fin 1 => false) := by
    rw [withPacket_embed, withPacket_smul]
  rw [linearCombinationFlag, hAppend, linearCombination_run]
  simp only [hInitial, mixLabels_withPacket, circuit_run]
  have hMarker (b : Qubits k) :
      runLayered (markerWords n k b) (withPacket (v b) (fun _ : Fin 1 => false)) =
        withPacket (v b) (fun _ : Fin 1 => decide (b = (fun _ => false))) := by
    unfold markerWords
    by_cases h : b = (fun _ => false)
    · simp only [h, if_true, decide_true]
      exact marker_run _
    · simp only [if_neg h, h, decide_false]
      rfl
  change (∑ x, if x (bodyWire (n + 1) k (marker n)) then
    ‖state k (fun b => runLayered (markerWords n k b) (withPacket (v b) (fun _ : Fin 1 => false))) x‖ ^ 2 else 0) = _
  simp only [hMarker]
  have h := state_dataEvent k (fun b => withPacket (v b) (fun _ : Fin 1 => decide (b = (fun _ => false))))
    (fun x => x (marker n))
  change (∑ x, if x (bodyWire (n + 1) k (marker n)) then
    ‖state k (fun b => withPacket (v b) (fun _ : Fin 1 => decide (b = (fun _ => false)))) x‖ ^ 2 else 0) = _ at h
  rw [h]
  simp only [marker_event, decide_eq_true_eq, Fintype.sum_ite_eq']
  change bornWeight (mixLabels k φ (fun _ => false)) = _
  rw [linearCombination_zero_label]
  have hNonneg : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
  have hNorm : ‖(((2 : ℝ) ^ k)⁻¹ : ℂ)‖ = ((2 : ℝ) ^ k)⁻¹ := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using
      (Complex.norm_real (((2 : ℝ) ^ k)⁻¹)).trans (Real.norm_of_nonneg hNonneg)
  simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, hNorm, mul_pow, Finset.mul_sum]

end QSampVerif.NativeFiniteChoice
