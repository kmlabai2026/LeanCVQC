import Definitions.QSampVerif_SteaneEncoder
import Theorems.Thm_QSampVerif_runLayered_preserves_born_weight

/-!
# Semantics of the concatenated Steane encoder

The outer encoder produces a superposition of seven-bit words. Running the
inner encoders separately replaces every basis word by the tensor product
of its seven encoded bits. At each output word, the inner block parities
select at most one outer word. The recursive dual checks determine the
support, and preservation of Born weight fixes the common amplitude.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity CSS PauliBinary
open scoped BigOperators Matrix

open Classical in
private def basisAmp {n : ℕ} (x : Qubits n) : QState n := fun y => if y = x then 1 else 0

private def input {n : ℕ} (i : Fin n) (b : Bool) : Qubits n := Function.update (fun _ => false) i b

private noncomputable def instrLinear {n : ℕ} (g : Instr n) : QState n →ₗ[ℂ] QState n where
  toFun := g.apply
  map_add' f h := by
    funext x
    cases g <;> simp [Instr.apply, apply1, cnotState, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    cases g <;> simp [Instr.apply, apply1, cnotState, smul_eq_mul, mul_left_comm, mul_add]

private noncomputable def layerLinear {n : ℕ} : List (Instr n) → QState n →ₗ[ℂ] QState n
  | [] => LinearMap.id
  | g :: l => (layerLinear l).comp (instrLinear g)

private lemma layerLinear_apply {n : ℕ} (l : List (Instr n)) (ψ : QState n) :
    layerLinear l ψ = runLayer l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    exact ih (g.apply ψ)

private noncomputable def circuitLinear {n : ℕ} : Layered n → QState n →ₗ[ℂ] QState n
  | [] => LinearMap.id
  | l :: c => (circuitLinear c).comp (layerLinear l)

private lemma circuitLinear_apply {n : ℕ} (c : Layered n) (ψ : QState n) :
    circuitLinear c ψ = runLayered c ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    change circuitLinear c (layerLinear l ψ) = runLayered c (runLayer l ψ)
    rw [layerLinear_apply, ih]

private lemma runLayered_smul {n : ℕ} (c : Layered n) (a : ℂ) (ψ : QState n) :
    runLayered c (a • ψ) = a • runLayered c ψ := by
  simp only [← circuitLinear_apply, map_smul]

private lemma runLayered_sum {α : Type*} {n : ℕ} (c : Layered n) (s : Finset α) (ψ : α → QState n) :
    runLayered c (∑ x ∈ s, ψ x) = ∑ x ∈ s, runLayered c (ψ x) := by
  simp only [← circuitLinear_apply, map_sum]

private lemma runLayered_append {n : ℕ} (c d : Layered n) (ψ : QState n) :
    runLayered (c ++ d) ψ = runLayered d (runLayered c ψ) := by simp [runLayered, List.foldl_append]

private def blockFactors {v : ℕ} (ψ : Fin 7 → QState (7 ^ v)) : QState (7 ^ (v + 1)) :=
  fun x => ∏ i, ψ i (x ∘ blockWire v i)

private lemma blockWire_eq {v : ℕ} {i k : Fin 7} {j r : Fin (7 ^ v)}
    (h : blockWire v i j = blockWire v k r) : i = k ∧ j = r := by
  have hPair : (i, j) = (k, r) := finProdFinEquiv.injective (Fin.cast_injective (pow_succ' 7 v).symm h)
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

private lemma replaceBits_block_other {v : ℕ} (x : Qubits (7 ^ (v + 1))) (y : Qubits (7 ^ v))
    {i k : Fin 7} (h : k ≠ i) : replaceBits (blockWire v i) x y ∘ blockWire v k = x ∘ blockWire v k := by
  funext j
  exact replaceBits_outside (blockWire v i) x y _ fun ⟨r, he⟩ => h (blockWire_eq he).1.symm

private lemma replaceBits_block_same {v : ℕ} (x : Qubits (7 ^ (v + 1))) (y : Qubits (7 ^ v))
    (i : Fin 7) : replaceBits (blockWire v i) x y ∘ blockWire v i = y := by
  funext j
  exact replaceBits_inside (blockWire v i) x y j

private lemma run_blockFactors {v : ℕ} (c : Layered (7 ^ v)) (i : Fin 7) (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (embedCircuit (blockWire v i) c) (blockFactors ψ) =
      blockFactors (Function.update ψ i (runLayered c (ψ i))) := by
  classical
  funext x
  let k : ℂ := ∏ j ∈ (Finset.univ : Finset (Fin 7)).erase i, ψ j (x ∘ blockWire v j)
  have hfiber : (fun y => blockFactors ψ (replaceBits (blockWire v i) x y)) = k • ψ i := by
    funext y
    change (∏ j, ψ j (replaceBits (blockWire v i) x y ∘ blockWire v j)) = k * ψ i y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), replaceBits_block_same, mul_comm (ψ i y)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [replaceBits_block_other x y (Finset.ne_of_mem_erase hj)]
  rw [runEmbedded_apply, hfiber, runLayered_smul]
  change k * runLayered c (ψ i) (x ∘ blockWire v i) =
    ∏ j, (Function.update ψ i (runLayered c (ψ i))) j (x ∘ blockWire v j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    mul_comm k]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma run_blocks {v : ℕ} (s : List (Fin 7)) (hs : s.Nodup) (c : Layered (7 ^ v))
    (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (s.flatMap (fun i => embedCircuit (blockWire v i) c)) (blockFactors ψ) =
      blockFactors (fun i => if i ∈ s then runLayered c (ψ i) else ψ i) := by
  induction s generalizing ψ with
  | nil => simp [runLayered]
  | cons j s ih =>
    have hj : j ∉ s := (List.nodup_cons.1 hs).1
    have hs' := (List.nodup_cons.1 hs).2
    rw [List.flatMap_cons, runLayered_append, run_blockFactors, ih hs']
    congr 1
    funext i
    by_cases h : i = j
    · subst i
      simp [hj]
    · simp [h]

private lemma run_each_block {v : ℕ} (c : Layered (7 ^ v)) (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (List.ofFn fun i => embedCircuit (blockWire v i) c).flatten (blockFactors ψ) =
      blockFactors (fun i => runLayered c (ψ i)) := by
  let f (i : Fin 7) := embedCircuit (blockWire v i) c
  have h (l : List (Fin 7)) : (l.map f).flatten = l.flatMap f := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  rw [List.ofFn_eq_map, h, run_blocks _ (List.nodup_finRange 7)]
  simp

private def outsideZero {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) : Prop :=
  ∀ j, (¬∃ i, e i = j) → x j = false

private noncomputable def onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (ψ : QState n) : QState m :=
  open Classical in fun x => if outsideZero e x then ψ (x ∘ e) else 0

private lemma outsideZero_replace {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n) :
    outsideZero e (replaceBits e x y) ↔ outsideZero e x := by
  constructor
  · intro h j hj
    rw [← replaceBits_outside e x y j hj]
    exact h j hj
  · intro h j hj
    rw [replaceBits_outside e x y j hj]
    exact h j hj

private lemma onRegister_input {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) (b : Bool) :
    onRegister e (basisAmp (input i b)) = basisAmp (input (e i) b) := by
  classical
  funext x
  have hEq : outsideZero e x ∧ x ∘ e = input i b ↔ x = input (e i) b := by
    constructor
    · rintro ⟨ho, hi⟩
      funext j
      by_cases hj : ∃ k, e k = j
      · obtain ⟨k, rfl⟩ := hj
        have hk := congrFun hi k
        change x (e k) = input i b k at hk
        by_cases hki : k = i
        · subst k
          simpa [input] using hk
        · simpa [input, Function.update_of_ne hki,
            Function.update_of_ne (fun h => hki (e.injective h))] using hk
      · have hji : j ≠ e i := fun he => hj ⟨i, he.symm⟩
        exact (ho j hj).trans (by simp [input, hji])
    · rintro rfl
      refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨i, h.symm⟩) _ _, ?_⟩
      funext k
      by_cases hki : k = i
      · subst k
        simp [input]
      · have he : e k ≠ e i := fun h => hki (e.injective h)
        simp [input, Function.update_of_ne hki, Function.update_of_ne he]
  unfold onRegister basisAmp
  by_cases hx : x = input (e i) b
  · obtain ⟨ho, hi⟩ := hEq.2 hx
    rw [if_pos ho, if_pos hi, if_pos hx]
  · rw [if_neg hx]
    by_cases ho : outsideZero e x
    · rw [if_pos ho, if_neg (fun h => hx (hEq.1 ⟨ho, h⟩))]
    · rw [if_neg ho]

private lemma run_onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (ψ : QState n) :
    runLayered (embedCircuit e c) (onRegister e ψ) = onRegister e (runLayered c ψ) := by
  classical
  funext x
  rw [runEmbedded_apply]
  have hFiber : (fun y => onRegister e ψ (replaceBits e x y)) = if outsideZero e x then ψ else 0 := by
    funext y
    by_cases hx : outsideZero e x
    · have he : replaceBits e x y ∘ e = y := funext (replaceBits_inside e x y)
      simp only [onRegister, if_pos hx, if_pos ((outsideZero_replace e x y).2 hx), he]
    · simp only [onRegister, if_neg hx, if_neg (fun h => hx ((outsideZero_replace e x y).1 h)), Pi.zero_apply]
  rw [hFiber, onRegister]
  split_ifs
  · rfl
  · simp [← circuitLinear_apply]

private lemma blockWire_surjective (v : ℕ) (j : Fin (7 ^ (v + 1))) : ∃ i k, blockWire v i k = j := by
  let e : Fin 7 × Fin (7 ^ v) ≃ Fin (7 ^ (v + 1)) :=
    finProdFinEquiv.trans (Fin.castOrderIso (pow_succ' 7 v).symm).toEquiv
  obtain ⟨⟨i, k⟩, h⟩ := e.surjective j
  exact ⟨i, k, h⟩

private lemma onRegister_block_basis (v : ℕ) (z : Qubits 7) :
    onRegister (outerWires v) (basisAmp z) =
      blockFactors (fun i => basisAmp (input (encoderInput v) (z i))) := by
  classical
  funext x
  let a := encoderInput v
  have hNo (i : Fin 7) (j : Fin (7 ^ v)) (hj : j ≠ a) :
      ¬∃ i', outerWires v i' = blockWire v i j := by
    rintro ⟨i', hi'⟩
    exact hj (blockWire_eq hi').2.symm
  have hCriterion : outsideZero (outerWires v) x ∧ x ∘ outerWires v = z ↔
      ∀ i, x ∘ blockWire v i = input a (z i) := by
    constructor
    · rintro ⟨ho, hz⟩ i
      funext j
      by_cases hj : j = a
      · subst j
        have hi := congrFun hz i
        change x (blockWire v i a) = z i at hi
        simpa [input] using hi
      · exact (ho _ (hNo i j hj)).trans (by simp [input, hj])
    · intro h
      constructor
      · intro j hj
        obtain ⟨i, k, rfl⟩ := blockWire_surjective v j
        have hk : k ≠ a := fun he => hj ⟨i, by rw [he]; rfl⟩
        have h0 := congrFun (h i) k
        simpa [input, Function.update_of_ne hk] using h0
      · funext i
        have hi := congrFun (h i) a
        change x (blockWire v i a) = z i
        simpa [input] using hi
  simp only [onRegister, basisAmp, blockFactors, Fintype.prod_ite_zero, Finset.prod_const_one]
  by_cases h : ∀ i, x ∘ blockWire v i = input a (z i)
  · obtain ⟨ho, hz⟩ := hCriterion.2 h
    rw [if_pos h, if_pos ho, if_pos hz]
  · rw [if_neg h]
    by_cases ho : outsideZero (outerWires v) x
    · rw [if_pos ho, if_neg (fun hz => h (hCriterion.1 ⟨ho, hz⟩))]
    · rw [if_neg ho]

private lemma onRegister_expansion {n m : ℕ} (e : Fin n ↪ Fin m) (ψ : QState n) :
    onRegister e ψ = ∑ z : Qubits n, ψ z • onRegister e (basisAmp z) := by
  classical
  funext x
  simp only [onRegister, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : outsideZero e x
  · simp only [if_pos hx, basisAmp]
    rw [Finset.sum_eq_single (x ∘ e)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · simp [hx]

private lemma raw_encodedState {n : ℕ} (c : Layered n) (i : Fin n) (b : Bool) :
    (encodedState c i b).ofLp = runLayered c (basisAmp (input i b)) := rfl

private lemma encoded_succ_expansion (v : ℕ) (b : Bool)
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = CSS.logicalState (v + 1) b) :
    (encodedState (encoder (v + 2)) (encoderInput (v + 2)) b).ofLp =
      ∑ z : Qubits 7, (CSS.logicalState 1 b).ofLp z •
        blockFactors (fun i => (CSS.logicalState (v + 1) (z i)).ofLp) := by
  rw [raw_encodedState]
  change runLayered (embedCircuit (outerWires (v + 1)) baseEncoder ++
    (List.ofFn fun i => embedCircuit (blockWire (v + 1) i) (encoder (v + 1))).flatten)
    (basisAmp (input (outerWires (v + 1) baseInputWire) b)) = _
  rw [runLayered_append, ← onRegister_input, run_onRegister, ← raw_encodedState, baseEncoder_correct,
    onRegister_expansion, runLayered_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [runLayered_smul, onRegister_block_basis, run_each_block]
  have hFactors : (fun i : Fin 7 =>
      runLayered (encoder (v + 1)) (basisAmp (input (encoderInput (v + 1)) (z i)))) =
      (fun i : Fin 7 => (logicalState (v + 1) (z i)).ofLp) := by
    funext i
    rw [← raw_encodedState, hInner]
  rw [hFactors]

private abbrev Word (n : ℕ) := Fin n → ZMod 2

private def restrictBlock {v : ℕ} (x : Word (7 ^ (v + 1))) (i : Fin 7) : Word (7 ^ v) :=
  x ∘ blockWire v i

private def parityWord {v : ℕ} (x : Word (7 ^ (v + 1))) : Word 7 :=
  fun i => ∑ j, restrictBlock x i j

private lemma parityWord_bit {v : ℕ} (x : Word (7 ^ (v + 1))) (i : Fin 7) :
    bitsOfZMod (parityWord x) i = logicalParity (restrictBlock x i) := rfl

private lemma parityWord_parity {v : ℕ} (x : Word (7 ^ (v + 1))) :
    logicalParity (parityWord x) = logicalParity x := by
  have h : (∑ i, parityWord x i) = ∑ j, x j := by
    change (∑ i, ∑ j, x (blockWire v i j)) = _
    rw [← Fintype.sum_prod_type (fun p : Fin 7 × Fin (7 ^ v) => x (blockWire v p.1 p.2))]
    exact Equiv.sum_comp (finProdFinEquiv.trans (Fin.castOrderIso (pow_succ' 7 v).symm).toEquiv) x
  change decide ((∑ i, parityWord x i) = 1) = decide ((∑ j, x j) = 1)
  rw [h]

private lemma mem_dual_cast {n m : ℕ} (h : n = m)
    (C : Submodule (ZMod 2) (Word n)) (x : Word m) :
    x ∈ binDual (h ▸ C) ↔ (x ∘ Fin.cast h) ∈ binDual C := by
  subst m
  rfl

private lemma dual_succ_iff (v : ℕ) (x : Word (7 ^ (v + 1))) :
    x ∈ binDual (checks (v + 1)) ↔ (∀ i, restrictBlock x i ∈ binDual (checks v)) ∧
      parityWord x ∈ binDual (checks 1) := by
  rw [checks, mem_dual_cast, mem_binDual_checks_next_iff]
  change (∀ i, restrictBlock x i ∈ binDual (checks v)) ∧ parityWord x ∈ binDual checkSpace ↔ _
  rw [checks_one_eq]

private lemma encoded_succ_amplitude (v : ℕ) (b : Bool) (x : Word (7 ^ (v + 2)))
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = logicalState (v + 1) b) :
    (encodedState (encoder (v + 2)) (encoderInput (v + 2)) b).ofLp (bitsOfZMod x) =
      open Classical in if x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b then
        logicalNormalization 1 * logicalNormalization (v + 1) ^ 7 else 0 := by
  classical
  rw [encoded_succ_expansion v b hInner]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockFactors]
  have hRestrict (i : Fin 7) : bitsOfZMod x ∘ blockWire (v + 1) i = bitsOfZMod (restrictBlock x i) := rfl
  simp_rw [hRestrict, logicalState_amplitude]
  let z := bitsOfZMod (parityWord x)
  rw [Finset.sum_eq_single z]
  · rw [show z = bitsOfZMod (parityWord x) from rfl, logicalState_amplitude, parityWord_parity]
    simp only [← parityWord_bit x, and_true, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hDual := dual_succ_iff (v + 1) x
    by_cases hIn : ∀ i, restrictBlock x i ∈ binDual (checks (v + 1))
    · by_cases hOut : parityWord x ∈ binDual (checks 1) ∧ logicalParity x = b
      · have hFull : x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b :=
          ⟨hDual.2 ⟨hIn, hOut.1⟩, hOut.2⟩
        rw [if_pos hIn, if_pos hOut, if_pos hFull]
      · have hFull : ¬ (x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b) :=
          fun h => hOut ⟨(hDual.1 h.1).2, h.2⟩
        rw [if_pos hIn, if_neg hOut, if_neg hFull, zero_mul]
    · have hFull : ¬ (x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b) := fun h => hIn (hDual.1 h.1).1
      rw [if_neg hIn, if_neg hFull, mul_zero]
  · intro w _ hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hGuard : ¬ (restrictBlock x i ∈ binDual (checks (v + 1)) ∧
        logicalParity (restrictBlock x i) = w i) := by
      intro h
      exact hi (h.2.symm.trans (parityWord_bit x i).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hGuard), mul_zero]
  · simp

private lemma encodedState_norm {n : ℕ} (c : Layered n) (i : Fin n) (b : Bool) :
    ‖encodedState c i b‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  change √(∑ x, ‖(encodedState c i b).ofLp x‖ ^ 2) = 1
  rw [raw_encodedState, runLayered_preserves_born_weight,
    Finset.sum_eq_single (input i b)]
  · simp [basisAmp]
  · intro z _ hz
    simp [basisAmp, hz]
  · simp

private lemma logicalNormalization_real_pos (v : ℕ) :
    ∃ r : ℝ, 0 < r ∧ logicalNormalization v = (r : ℂ) := by
  have hNonzero : logicalNormalization v ≠ 0 := by
    intro h0
    have hState : logicalState v false = 0 := by
      apply WithLp.ofLp_injective 2
      funext q
      obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ v)).surjective q
      simp [logicalState_amplitude, h0]
    have h := logicalState_norm v false
    simp [hState] at h
  unfold logicalNormalization
  refine ⟨_, lt_of_le_of_ne (by positivity) ?_, rfl⟩
  intro h0
  apply hNonzero
  unfold logicalNormalization
  rw [← h0, Complex.ofReal_zero]

private lemma encoder_succ_correct (v : ℕ) (b : Bool)
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = logicalState (v + 1) b) :
    encodedState (encoder (v + 2)) (encoderInput (v + 2)) b = logicalState (v + 2) b := by
  obtain ⟨a, ha, hA⟩ := logicalNormalization_real_pos 1
  obtain ⟨d, hd, hD⟩ := logicalNormalization_real_pos (v + 1)
  obtain ⟨r, hr, hR⟩ := logicalNormalization_real_pos (v + 2)
  let scale := a * d ^ 7 / r
  have hScale : (scale : ℂ) * logicalNormalization (v + 2) =
      logicalNormalization 1 * logicalNormalization (v + 1) ^ 7 := by
    rw [hA, hD, hR, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hr.ne']
  have hState : encodedState (encoder (v + 2)) (encoderInput (v + 2)) b =
      (scale : ℂ) • logicalState (v + 2) b := by
    apply WithLp.ofLp_injective 2
    funext q
    obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ (v + 2))).surjective q
    simp only [bitsEquiv_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      encoded_succ_amplitude v b x hInner, logicalState_amplitude]
    split_ifs
    · exact hScale.symm
    · simp
  have hNorm := encodedState_norm (encoder (v + 2)) (encoderInput (v + 2)) b
  have hScalePos : 0 ≤ scale := by dsimp [scale]; positivity
  rw [hState, norm_smul, logicalState_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hScalePos] at hNorm
  rw [hState, hNorm, Complex.ofReal_one, one_smul]

/-- The explicit concatenated Clifford circuit prepares the normalized logical state at every
positive depth. -/
lemma encoder_correct (v : ℕ) (hv : 1 ≤ v) (b : Bool) :
    encodedState (encoder v) (encoderInput v) b = logicalState v b := by
  have h : ∀ (k : ℕ) (b : Bool),
      encodedState (encoder (k + 1)) (encoderInput (k + 1)) b = logicalState (k + 1) b := by
    intro k
    induction k with
    | zero => exact baseEncoder_correct
    | succ k ih => exact fun b => encoder_succ_correct k b ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  exact h k b

end QSampVerif.Steane
