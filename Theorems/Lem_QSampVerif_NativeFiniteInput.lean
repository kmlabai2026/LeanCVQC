import Theorems.Lem_QSampVerif_NativeFiniteChoice
import Theorems.Lem_QSampVerif_BoundedStackPaddedRound
import Theorems.Lem_QSampVerif_NativeRoundSerializer

set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket BoundedStackExecution
open NativeRoundSerializer
open scoped Classical

theorem width_count (n k : ℕ) : width n k = k + n + k := by
  induction k with
  | zero => simp [width]
  | succ k ih => simp only [width, ih]; omega

/-- Ordered input, computational, and reusable zero registers of the finite
choice circuit. The nested binary selection lays them out contiguously. -/
def selectorWire (n k : ℕ) : Fin k ↪ Fin (width n k) :=
  Fin.castLEEmb (by rw [width_count]; omega)

def bodyWire (n k : ℕ) : Fin n ↪ Fin (width n k) :=
  wireOffset k (by rw [width_count]; omega)

def cleanWire (n k : ℕ) : Fin k ↪ Fin (width n k) :=
  wireOffset (k + n) (by rw [width_count])

private theorem prefix_off_body (n k : ℕ) (i : Fin k) (j : Fin n) :
    selectorWire n k i ≠ bodyWire n k j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = k + j.val at hv
  have hi := i.isLt
  omega

private theorem prefix_off_clean (n k : ℕ) (i j : Fin k) :
    selectorWire n k i ≠ cleanWire n k j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = k + n + j.val at hv
  have hi := i.isLt
  omega

theorem selector_body_clean_cover (n k : ℕ) (i : Fin (width n k)) :
    (∃ j, selectorWire n k j = i) ∨ (∃ j, bodyWire n k j = i) ∨ (∃ j, cleanWire n k j = i) := by
  by_cases hSel : i.val < k
  · exact Or.inl ⟨⟨i.val, hSel⟩, Fin.ext rfl⟩
  · by_cases hBody : i.val < k + n
    · let j : Fin n := ⟨i.val - k, by omega⟩
      refine Or.inr (Or.inl ⟨j, ?_⟩)
      apply Fin.ext
      change k + (i.val - k) = i.val
      omega
    · have hp : i.val < k + n + k := i.isLt.trans_le (width_count n k).le
      let j : Fin k := ⟨i.val - (k + n), by omega⟩
      refine Or.inr (Or.inr ⟨j, ?_⟩)
      apply Fin.ext
      change k + n + (i.val - (k + n)) = i.val
      omega

theorem placement_selectorWire {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (j : Fin k) :
    placement e k (selectorWire n k j) = selectorWire m k j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · change nativeChoicePlacement (placement e k) (coreWire (width n k + 1) 1 0) =
        coreWire (width m k + 1) 1 0
      exact nativeChoicePlacement_control _
    · change nativeChoicePlacement (placement e k)
        (coreWire (width n k + 1) 1 (selectorWire n k i).succ) =
        coreWire (width m k + 1) 1 (selectorWire m k i).succ
      rw [nativeChoicePlacement_core,ih]

theorem placement_bodyWire {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (j : Fin n) :
    placement e k (bodyWire n k j) = bodyWire m k (e j) := by
  induction k with
  | zero =>
    have hBody (d : ℕ) (i : Fin d) : bodyWire d 0 i = i := Fin.ext (Nat.zero_add i.val)
    change e (bodyWire n 0 j) = bodyWire m 0 (e j)
    rw [hBody,hBody]
  | succ k ih =>
    have hBody (d : ℕ) (i : Fin d) : bodyWire d (k + 1) i =
        coreWire (width d k + 1) 1 (bodyWire d k i).succ := by
      apply Fin.ext
      change k + 1 + i.val = k + i.val + 1
      omega
    rw [hBody,hBody]
    change nativeChoicePlacement (placement e k) (coreWire (width n k + 1) 1 (bodyWire n k j).succ) = _
    rw [nativeChoicePlacement_core,ih]

theorem placement_cleanWire {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (j : Fin k) :
    placement e k (cleanWire n k j) = cleanWire m k j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hLast (d : ℕ) : cleanWire d (k + 1) (Fin.last k) = packetWire (width d k + 1) 1 0 := by
        apply Fin.ext
        change k + 1 + d + k = width d k + 1 + 0
        rw [width_count]
        omega
      rw [hLast,hLast]
      exact nativeChoicePlacement_scratch (placement e k)
    · have hClean (d : ℕ) : cleanWire d (k + 1) i.castSucc =
          coreWire (width d k + 1) 1 (cleanWire d k i).succ := by
        apply Fin.ext
        change k + 1 + d + i.val = k + d + i.val + 1
        omega
      rw [hClean,hClean]
      change nativeChoicePlacement (placement e k) (coreWire (width n k + 1) 1 (cleanWire n k i).succ) = _
      rw [nativeChoicePlacement_core,ih]

/-- The existing coherent selector state, expressed in the ordered physical
coordinates used to receive the verifier's literal message. -/
theorem state_apply {n : ℕ} (k : ℕ) (v : Qubits k → QState n) (x : Qubits (width n k)) :
    state k v x =
      if ∀ i, x (cleanWire n k i) = false then v (x ∘ selectorWire n k) (x ∘ bodyWire n k) else 0 := by
  induction k with
  | zero =>
    have hFun : (fun i : Fin 0 => i.elim0) = x ∘ selectorWire n 0 := Subsingleton.elim _ _
    have hBody : x ∘ bodyWire n 0 = x := by
      funext i
      apply congrArg x
      apply Fin.ext
      exact Nat.zero_add i.val
    have hBlank (i : Fin 0) : x (cleanWire n 0 i) = false := i.elim0
    simp only [state, hFun, hBody, if_pos hBlank]
  | succ k ih =>
    let w := width n k
    let core : Qubits (w + 1) := x ∘ NativePacket.coreWire (w + 1) 1
    let inner : Qubits w := Fin.tail core
    have hLabel : controlCons (core 0) (inner ∘ selectorWire n k) = x ∘ selectorWire n (k + 1) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    have hBody : inner ∘ bodyWire n k = x ∘ bodyWire n (k + 1) := by
      funext i
      apply congrArg x
      apply Fin.ext
      change k + i.val + 1 = k + 1 + i.val
      omega
    have hOuter : (x ∘ packetWire (w + 1) 1 = fun _ => false) ↔ x (cleanWire n (k + 1) (Fin.last k)) = false := by
      have he : packetWire (w + 1) 1 0 = cleanWire n (k + 1) (Fin.last k) := by
        apply Fin.ext
        change w + 1 + 0 = k + 1 + n + k
        rw [show w = k + n + k from width_count n k]
        omega
      constructor
      · intro h
        have hh := congrFun h 0
        change x (packetWire (w + 1) 1 0) = false at hh
        rwa [he] at hh
      · intro h
        funext i
        have hi : i = 0 := Subsingleton.elim ..
        change x (packetWire (w + 1) 1 i) = false
        rwa [hi, he]
    have hInner (i : Fin k) : inner (cleanWire n k i) = x (cleanWire n (k + 1) i.castSucc) := by
      apply congrArg x
      apply Fin.ext
      change k + n + i.val + 1 = k + 1 + n + i.val
      omega
    have hBoth :
        ((x ∘ packetWire (w + 1) 1 = fun _ => false) ∧ ∀ i, inner (cleanWire n k i) = false) ↔
        ∀ i, x (cleanWire n (k + 1) i) = false := by
      constructor
      · rintro ⟨h₁, h₂⟩ i
        refine Fin.lastCases (hOuter.mp h₁) (fun j => (hInner j).symm ▸ h₂ j) i
      · intro h
        exact ⟨hOuter.mpr (h _), fun i => (hInner i).trans (h _)⟩
    change choiceFresh (fun z => state k (fun y => v (controlCons (z 0) y)) (Fin.tail z)) x = _
    unfold choiceFresh withPacket
    change (if x ∘ packetWire (w + 1) 1 = (fun _ => false) then
        state k (fun y => v (controlCons (core 0) y)) inner else 0) = _
    rw [ih, hLabel, hBody]
    by_cases h : x ∘ packetWire (w + 1) 1 = (fun _ => false)
    · rw [if_pos h]
      exact if_congr (by simpa only [h, true_and] using hBoth) rfl rfl
    · rw [if_neg h, if_neg (fun hh => h (hBoth.mpr hh).1)]

/-- The published X loader puts the message in the selector coordinates and
preserves the data and unused zero registers. -/
theorem load_state {n : ℕ} (k : ℕ) (msg : Str) (ψ : QState n) :
    loadX (List.ofFn (selectorWire n k)) msg (state k (blankLabels k ψ)) =
      state k (fun w => if w = (fun i => msg.getD i.val false) then ψ else 0) := by
  funext x
  let s := selectorWire n k
  let msgBits (i : Fin k) := msg.getD i.val false
  let mask := Steane.replaceBits s (fun _ => false) msgBits
  let y : Qubits (width n k) := fun i => xor (x i) (mask i)
  rw [loadX, Padded.xmask_ofFn]
  change state k (blankLabels k ψ) y = _
  rw [state_apply, state_apply]
  have hData : y ∘ bodyWire n k = x ∘ bodyWire n k := by
    funext j
    have hz : mask (bodyWire n k j) = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨i, h⟩ => prefix_off_body n k i j h)
    exact show xor (x (bodyWire n k j)) (mask (bodyWire n k j)) = x (bodyWire n k j) by
      rw [hz, Bool.xor_false]
  have hClean (j : Fin k) : y (cleanWire n k j) = x (cleanWire n k j) := by
    have hz : mask (cleanWire n k j) = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨i, h⟩ => prefix_off_clean n k i j h)
    exact show xor (x (cleanWire n k j)) (mask (cleanWire n k j)) = x (cleanWire n k j) by
      rw [hz, Bool.xor_false]
  have hSelector : (y ∘ s = fun _ => false) ↔ x ∘ s = msgBits := by
    simp only [funext_iff, Function.comp_apply]
    constructor
    · intro h i
      have hi := h i
      change xor (x (s i)) (mask (s i)) = false at hi
      rw [show mask (s i) = msgBits i from Steane.replaceBits_inside _ _ _ _] at hi
      cases h₁ : x (s i) <;> cases h₂ : msgBits i <;> simp_all
    · intro h i
      change xor (x (s i)) (mask (s i)) = false
      rw [h i, show mask (s i) = msgBits i from Steane.replaceBits_inside _ _ _ _]
      cases msgBits i <;> rfl
  simp only [hData, hClean, blankLabels, ite_apply]
  exact if_congr Iff.rfl (if_congr hSelector rfl rfl) rfl

/-- A single fixed native circuit executes the branch named by the loaded
message, leaving every selector and scratch register in its prescribed state. -/
theorem circuit_load_run {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (msg : Str) (ψ : QState n) :
    let v : Qubits k := fun i => msg.getD i.val false
    runLayered (circuit k c)
      (loadX (List.ofFn (selectorWire n k)) msg (state k (blankLabels k ψ))) =
      state k (fun w => if w = v then runLayered (c v) ψ else 0) := by
  dsimp only
  rw [load_state, circuit_run]
  congr 1
  funext w
  by_cases h : w = (fun i : Fin k => msg.getD i.val false)
  · subst w
    simp
  · simp only [h, if_false]
    exact Steane.runLayered_zero _

/-- An arbitrary state supported on zero selector and scratch wires has the
exact blank-selector form required by the native dispatch theorem. -/
theorem exists_blank_state {n : ℕ} (k : ℕ) (φ : QState (width n k))
    (hSelector : ∀ x i, x (selectorWire n k i) = true → φ x = 0)
    (hClean : ∀ x i, x (cleanWire n k i) = true → φ x = 0) :
    ∃ ψ : QState n, φ = state k (blankLabels k ψ) := by
  let ψ (y : Qubits n) := φ (Steane.replaceBits (bodyWire n k) (fun _ => false) y)
  refine ⟨ψ, ?_⟩
  funext x
  rw [state_apply]
  by_cases hCleanBits : ∀ i, x (cleanWire n k i) = false
  · rw [if_pos hCleanBits]
    unfold blankLabels
    by_cases hLabel : x ∘ selectorWire n k = (fun _ => false)
    · rw [if_pos hLabel]
      change φ x = φ (Steane.replaceBits (bodyWire n k) (fun _ => false) (x ∘ bodyWire n k))
      apply congrArg φ
      funext i
      by_cases hi : ∃ j, bodyWire n k j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [Steane.replaceBits_inside]
        rfl
      · rw [Steane.replaceBits_outside _ _ _ _ hi]
        by_cases hl : i.val < k
        · let j : Fin k := ⟨i.val, hl⟩
          have he : selectorWire n k j = i := Fin.ext rfl
          exact he ▸ congrFun hLabel j
        · have hr : k + n ≤ i.val := by
            by_contra h
            let j : Fin n := ⟨i.val - k, by omega⟩
            have he : bodyWire n k j = i := by
              apply Fin.ext
              change k + (i.val - k) = i.val
              omega
            exact hi ⟨j, he⟩
          have hp : i.val < k + n + k := i.isLt.trans_le (width_count n k).le
          let j : Fin k := ⟨i.val - (k + n), by omega⟩
          have he : cleanWire n k j = i := by
            apply Fin.ext
            change k + n + (i.val - (k + n)) = i.val
            omega
          exact he ▸ hCleanBits j
    · rw [if_neg hLabel]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hLabel
      exact hSelector x i (Bool.eq_true_of_not_eq_false hi)
  · rw [if_neg hCleanBits]
    obtain ⟨i, hi⟩ := not_forall.mp hCleanBits
    exact hClean x i (Bool.eq_true_of_not_eq_false hi)

end QSampVerif.NativeFiniteChoice
