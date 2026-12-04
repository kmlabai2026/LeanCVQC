import Theorems.Lem_QSampVerif_NativeTapeTemplate
import Theorems.Lem_QSampVerif_NativeBlankRegister

set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable def uniformFactor : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private def fairWord {m : ℕ} : List (Fin m) → Layered m
  | [] => []
  | i :: rest => fairWord rest ++ [[.h i]]

private def cleanOff {m : ℕ} (w : List (Fin m)) (x : Qubits m) : Prop :=
  ∀ j, j ∉ w → x j = false

private theorem cleanOff_update {m : ℕ} (i : Fin m) (rest : List (Fin m)) (h : i ∉ rest)
    (x : Qubits m) (b : Bool) :
    cleanOff rest (Function.update x i b) ↔ cleanOff (i :: rest) x ∧ b = false := by
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj' : j ≠ i ∧ j ∉ rest := by simpa using hj
      exact (Function.update_of_ne hj'.1 b x).symm.trans (hc _ hj'.2)
    · simpa only [Function.update_self] using hc i h
  · rintro ⟨hc, rfl⟩ j hj
    by_cases hji : j = i
    · subst j
      exact Function.update_self ..
    · rw [Function.update_of_ne hji]
      exact hc j (by simp [hji, hj])

private theorem fairWord_amplitude {m : ℕ} (w : List (Fin m)) (h : w.Nodup) (x : Qubits m) :
    runLayered (fairWord w) (zeroState m) x =
      if cleanOff w x then uniformFactor ^ w.length else 0 := by
  induction w generalizing x with
  | nil =>
    have hEq : cleanOff [] x ↔ x = fun _ => false := by
      exact ⟨fun h => funext fun j => h j (by simp), fun h => by subst x; simp [cleanOff]⟩
    change zeroState m x = _
    simp [zeroState, hEq]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.nodup_cons.mp h
    have hAppend {n : ℕ} (a b : Layered n) (φ : QState n) :
        runLayered (a ++ b) φ = runLayered b (runLayered a φ) := List.foldl_append
    rw [fairWord, hAppend]
    change (∑ b : Bool, hMat (x i) b * runLayered (fairWord w) (zeroState m) (Function.update x i b)) = _
    simp only [ih hw, cleanOff_update i w hi x, Fintype.sum_bool, Bool.true_eq_false]
    by_cases hHere : cleanOff (i :: w) x
    · simp [hHere, hMat, uniformFactor, pow_succ, mul_comm]
    · simp [hHere]

/-- Prepare a fair coherent private tape on arbitrary distinct wires. All
scratch and spectator wires outside the tape start and remain zero. -/
def fairTapeCircuit {m tape : ℕ} (e : Fin tape ↪ Fin m) : Layered m :=
  fairWord ((List.finRange tape).map e)

theorem fairTapeCircuit_embed {m n tape : ℕ} (e : Fin tape ↪ Fin m) (f : Fin m ↪ Fin n) :
    Steane.embedCircuit f (fairTapeCircuit e) = fairTapeCircuit (e.trans f) := by
  have h (w : List (Fin m)) : Steane.embedCircuit f (fairWord w) = fairWord (w.map f) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change Steane.embedCircuit f (fairWord w ++ [[.h i]]) = fairWord (w.map f) ++ [[.h (f i)]]
      rw [show Steane.embedCircuit f (fairWord w ++ [[.h i]]) =
        Steane.embedCircuit f (fairWord w) ++ Steane.embedCircuit f [[.h i]] from List.map_append ..,ih]
      rfl
  simp only [fairTapeCircuit,h,List.map_map,Function.comp_def]
  rfl

theorem fairTapeCircuit_amplitude {m tape : ℕ} (e : Fin tape ↪ Fin m) (x : Qubits m) :
    runLayered (fairTapeCircuit e) (zeroState m) x =
      if Steane.outsideZero e x then uniformFactor ^ tape else 0 := by
  have hd := (List.nodup_finRange tape).map e.injective
  have hOutside : cleanOff ((List.finRange tape).map e) x ↔ Steane.outsideZero e x := by
    simp only [cleanOff, Steane.outsideZero, List.mem_map, List.mem_finRange, true_and]
  rw [fairTapeCircuit, fairWord_amplitude _ hd, List.length_map, List.length_finRange]
  exact if_congr hOutside rfl rfl

theorem initializedTape_criterion {m tape : ℕ} (e : Fin tape ↪ Fin m) (a : Qubits tape) (x : Qubits m) :
    x = Steane.replaceBits e (fun _ => false) a ↔ Steane.outsideZero e x ∧ x ∘ e = a := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => Steane.replaceBits_outside _ _ _ _ hj,
      funext (Steane.replaceBits_inside _ _ _)⟩
  · rintro ⟨ho, h⟩
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      exact (congrFun h i).trans (Steane.replaceBits_inside _ _ _ i).symm
    · exact (ho j hj).trans (Steane.replaceBits_outside e (fun _ => false) a j hj).symm

theorem initializedTape_basis {m tape : ℕ} (e : Fin tape ↪ Fin m) (a : Qubits tape) :
    basisAmplitudes (Steane.replaceBits e (fun _ => false) a) =
      Steane.onRegister e (basisAmplitudes a) := by
  funext x
  simp only [basisAmplitudes, initializedTape_criterion, Steane.onRegister]
  by_cases h : Steane.outsideZero e x <;> simp [h]

theorem withPacket_zero_basis (n tape : ℕ) (a : Qubits tape) :
    NativePacket.withPacket (zeroState n) a = Steane.onRegister (NativePacket.packetWire n tape) (basisAmplitudes a) := by
  funext x
  let core := NativePacket.coreWire n tape
  let packet := NativePacket.packetWire n tape
  have hSep (i : Fin n) (j : Fin tape) : core i ≠ packet j := by
    intro h
    have e := congrArg Fin.val h
    change i.val = n + j.val at e
    have hi := i.isLt
    omega
  have hOutside : Steane.outsideZero packet x ↔ x ∘ core = (fun _ => false) := by
    constructor
    · intro h
      funext i
      exact h _ (fun ⟨j, hj⟩ => hSep i j hj.symm)
    · intro h j hj
      let k := finSumFinEquiv.symm j
      have hk : finSumFinEquiv k = j := finSumFinEquiv.apply_symm_apply j
      cases t : k with
      | inl i =>
        rw [t] at hk
        exact (congrArg x hk).symm.trans (congrFun h i)
      | inr i =>
        rw [t] at hk
        exact (hj ⟨i, hk⟩).elim
  change (if x ∘ packet = a then zeroState n (x ∘ core) else 0) =
    (if Steane.outsideZero packet x then basisAmplitudes a (x ∘ packet) else 0)
  simp only [zeroState, basisAmplitudes, hOutside]
  split <;> split <;> rfl

/-- The native fair tape is a coherent sum over all literal coin assignments.
Keeping those wires through subsequent computation makes the assignments
orthogonal when probabilities are read. -/
theorem fairTapeCircuit_basis_sum {m tape : ℕ} (e : Fin tape ↪ Fin m) :
    runLayered (fairTapeCircuit e) (zeroState m) =
      ∑ a : Qubits tape, (uniformFactor ^ tape) • basisAmplitudes (Steane.replaceBits e (fun _ => false) a) := by
  funext x
  rw [fairTapeCircuit_amplitude]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, initializedTape_criterion]
  by_cases hx : Steane.outsideZero e x
  · simp only [hx, true_and, if_true]
    rw [Finset.sum_eq_single (x ∘ e)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · simp [hx]

theorem uniformFactor_norm_sq (tape : ℕ) : ‖uniformFactor ^ tape‖ ^ 2 = (2 ^ tape : ℝ)⁻¹ := by
  have hScale : ‖uniformFactor‖ ^ 2 = (2 : ℝ)⁻¹ := by
    simp only [uniformFactor, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ‖uniformFactor ^ tape‖ ^ 2 = (‖uniformFactor‖ ^ 2) ^ tape := by
      rw [norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by rw [hScale, inv_pow]


theorem fairTapeCircuit_numInstr {m tape : ℕ} (e : Fin tape ↪ Fin m) :
    numInstr (fairTapeCircuit e) = tape := by
  have h (w : List (Fin m)) : numInstr (fairWord w) = w.length := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      have ha : numInstr (fairWord w ++ [[.h i]]) = numInstr (fairWord w) + 1 := by simp [numInstr]
      exact ha.trans (by rw [ih, List.length_cons])
  rw [fairTapeCircuit, h, List.length_map, List.length_finRange]

theorem fairTapeCircuit_valid {m tape : ℕ} (e : Fin tape ↪ Fin m) :
    ∀ l ∈ fairTapeCircuit e, LayerOk l := by
  have h (w : List (Fin m)) : ∀ l ∈ fairWord w, LayerOk l := by
    induction w with
    | nil => simp [fairWord]
    | cons i w ih =>
      intro l hl
      rcases List.mem_append.mp hl with hb | hc
      · exact ih l hb
      · exact singletonLayers_layerOk [[.h i]] l hc
  exact h _

/-- Running a single circuit on the coherent fair tape gives the actual
uniform average whenever each final branch retains its original tape.
The terminal decision may depend jointly on the tape and the raw report. -/
theorem fairTapeCircuit_event {m tape : ℕ} (e : Fin tape ↪ Fin m) (body : Layered m)
    (read : Qubits m → Qubits tape) (event : Qubits m → Bool)
    (preserved : ∀ a x,
      runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) x ≠ 0 → read x = a) :
    let ψ := runLayered body (runLayered (fairTapeCircuit e) (zeroState m))
    (∑ x : Qubits m, if event x then ‖ψ x‖ ^ 2 else 0) =
      (2 ^ tape : ℝ)⁻¹ * ∑ a : Qubits tape, ∑ x : Qubits m, if event x then
        ‖runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) x‖ ^ 2 else 0 := by
  let branch (a : Qubits tape) := runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a))
  let out := runLayered body (runLayered (fairTapeCircuit e) (zeroState m))
  have hOut : out = ∑ a : Qubits tape, (uniformFactor ^ tape) • branch a := by
    change runLayered body (runLayered (fairTapeCircuit e) (zeroState m)) = _
    rw [fairTapeCircuit_basis_sum, ← nativeCircuitLinear_apply, map_sum]
    simp only [map_smul, nativeCircuitLinear_apply, branch]
  have hz (a : Qubits tape) (x : Qubits m) (h : a ≠ read x) : branch a x = 0 := by
    by_contra hAmplitude
    exact h (preserved a x hAmplitude).symm
  have hOnly (x : Qubits m) : out x = uniformFactor ^ tape * branch (read x) x := by
    rw [hOut, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (read x)]
    · intro a _ ha
      rw [hz a x ha, mul_zero]
    · simp
  have hValue (x : Qubits m) :
      ‖out x‖ ^ 2 = (2 ^ tape : ℝ)⁻¹ * ∑ a : Qubits tape, ‖branch a x‖ ^ 2 := by
    rw [hOnly, norm_mul, mul_pow, uniformFactor_norm_sq, Finset.sum_eq_single (read x)]
    · intro a _ ha
      simp [hz a x ha]
    · simp
  change (∑ x : Qubits m, if event x then ‖out x‖ ^ 2 else 0) =
    (2 ^ tape : ℝ)⁻¹ * ∑ a : Qubits tape, ∑ x : Qubits m, if event x then ‖branch a x‖ ^ 2 else 0
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : event x
  · simp only [h, if_true, hValue]
  · simp [h]

end QSampVerif.NativeTapeTemplate
