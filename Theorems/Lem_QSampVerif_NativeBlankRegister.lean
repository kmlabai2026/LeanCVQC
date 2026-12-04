import Theorems.Lem_QSampVerif_NativeFiniteInput
import Definitions.QSampVerif_SteaneEncoderCorrectness

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity NativePacket NativeRoundSerializer
open scoped Classical

theorem onRegister_zero {n m : ℕ} (e : Fin n ↪ Fin m) : onRegister e (zeroState n) = zeroState m := by
  funext x
  have h : outsideZero e x ∧ x ∘ e = (fun _ => false) ↔ x = (fun _ => false) := by
    constructor
    · rintro ⟨hOutside, hInside⟩
      funext i
      by_cases he : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := he
        exact congrFun hInside j
      · exact hOutside i he
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
  unfold onRegister zeroState
  by_cases hx : outsideZero e x
  · rw [if_pos hx]
    exact if_congr (by simpa only [hx, true_and] using h) rfl rfl
  · rw [if_neg hx, if_neg (fun he => hx (h.mpr he).1)]

/-- A state supported on its initialized register is exactly its live
input amplitude extended by the other blank coordinates. -/
theorem onRegister_eq_of_blank {n m : ℕ} (e : Fin n ↪ Fin m) (ψ : QState m)
    (hBlank : ∀ x, ψ x ≠ 0 → outsideZero e x) :
    onRegister e (fun y => ψ (replaceBits e (fun _ => false) y)) = ψ := by
  funext x
  by_cases hx : outsideZero e x
  · have hReplace : replaceBits e (fun _ => false) (x ∘ e) = x := by
      funext j
      by_cases h : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := h
        exact replaceBits_inside e _ _ i
      · exact (replaceBits_outside e _ _ j h).trans (hx j h).symm
    simp only [onRegister,if_pos hx,hReplace]
  · have hZero : ψ x = 0 := by by_contra h; exact hx (hBlank x h)
    simp only [onRegister,if_neg hx,hZero]

theorem replaceBits_nested {k n m : ℕ} (e : Fin k ↪ Fin n) (f : Fin n ↪ Fin m)
    (x : Qubits m) (y : Qubits n) (z : Qubits k) :
    replaceBits f x (replaceBits e y z) = replaceBits (e.trans f) (replaceBits f x y) z := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [replaceBits_inside]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨q,rfl⟩ := hi
      exact (replaceBits_inside e y z q).trans (replaceBits_inside (e.trans f) (replaceBits f x y) z q).symm
    · have hOff : f i ∉ Set.range (e.trans f) := fun ⟨q,hq⟩ => hi ⟨q,f.injective hq⟩
      rw [replaceBits_outside _ _ _ _ hi,replaceBits_outside _ _ _ _ hOff,replaceBits_inside]
  · have hOff : j ∉ Set.range (e.trans f) := fun ⟨q,hq⟩ => hj ⟨e q,hq⟩
    rw [replaceBits_outside _ _ _ _ hj,replaceBits_outside _ _ _ _ hOff,replaceBits_outside _ _ _ _ hj]

theorem onRegister_comp {n m p : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin p) (ψ : QState n) :
    onRegister f (onRegister e ψ) = onRegister (e.trans f) ψ := by
  funext x
  have h : outsideZero f x ∧ outsideZero e (x ∘ f) ↔ outsideZero (e.trans f) x := by
    constructor
    · rintro ⟨hOuter, hInner⟩ i hi
      by_cases he : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := he
        exact hInner j (fun ⟨k, hk⟩ => hi ⟨k, congrArg f hk⟩)
      · exact hOuter i he
    · intro he
      constructor
      · exact fun i hi => he i (fun ⟨j, h⟩ => hi ⟨e j, h⟩)
      · exact fun i hi => he (f i) (fun ⟨j, h⟩ => hi ⟨j, f.injective h⟩)
  unfold onRegister
  by_cases hx : outsideZero f x
  · rw [if_pos hx]
    exact if_congr (by simpa only [hx, true_and] using h) rfl rfl
  · rw [if_neg hx, if_neg (fun he => hx (h.mpr he).1)]

theorem onRegister_loadX {n m : ℕ} (e : Fin n ↪ Fin m) (w : List (Fin n)) (msg : Str) (ψ : QState n) :
    loadX (w.map e) msg (onRegister e ψ) = onRegister e (loadX w msg ψ) := by
  funext x
  let y (i : Fin m) := xor (x i) (xmask (w.map e) msg i)
  change onRegister e ψ y = onRegister e (loadX w msg ψ) x
  have hOutside : outsideZero e y ↔ outsideZero e x := by
    have h (j : Fin m) (hj : ¬∃ i, e i = j) : y j = x j := by
      unfold y
      rw [xmask_outside _ _ _ _ hj, Bool.xor_false]
    exact ⟨fun l j hj => h j hj ▸ l j hj, fun l j hj => (h j hj).symm ▸ l j hj⟩
  have hData : y ∘ e = fun i => xor ((x ∘ e) i) (xmask w msg i) := by
    funext i
    change xor (x (e i)) (xmask (w.map e) msg (e i)) = _
    rw [xmask_embedded]
    rfl
  simp only [onRegister, hOutside, hData, loadX]

theorem withPacket_zero_onRegister {n p : ℕ} (ψ : QState n) :
    withPacket ψ (fun _ : Fin p => false) = onRegister (coreWire n p) ψ := by
  funext x
  have h : x ∘ packetWire n p = (fun _ => false) ↔ outsideZero (coreWire n p) x := by
    constructor
    · intro hx i hi
      have hn : n ≤ i.val := by
        by_contra hh
        exact hi ⟨⟨i.val, Nat.lt_of_not_ge hh⟩, Fin.ext rfl⟩
      let j : Fin p := ⟨i.val - n, by have := i.isLt; omega⟩
      have he : packetWire n p j = i := by
        apply Fin.ext
        change n + (i.val - n) = i.val
        omega
      exact he ▸ congrFun hx j
    · intro hx
      funext i
      apply hx
      rintro ⟨j, hj⟩
      have hVals := congrArg Fin.val hj
      change j.val = n + i.val at hVals
      have := j.isLt
      omega
  simp only [withPacket, onRegister, h]

end QSampVerif.Steane

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

theorem blankLabels_onRegister {n : ℕ} (k : ℕ) (ψ : QState n) :
    state k (blankLabels k ψ) = Steane.onRegister (bodyWire n k) ψ := by
  funext x
  rw [state_apply]
  have h : (∀ i, x (cleanWire n k i) = false) ∧ x ∘ selectorWire n k = (fun _ => false) ↔
      Steane.outsideZero (bodyWire n k) x := by
    constructor
    · rintro ⟨hClean, hSel⟩ i hi
      by_cases hl : i.val < k
      · let j : Fin k := ⟨i.val, hl⟩
        have he : selectorWire n k j = i := Fin.ext rfl
        exact he ▸ congrFun hSel j
      · have hr : k + n ≤ i.val := by
          by_contra hn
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
        exact he ▸ hClean j
    · intro ho
      constructor
      · intro i
        apply ho
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        change k + j.val = k + n + i.val at hv
        have := j.isLt
        omega
      · funext i
        apply ho
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        change k + j.val = i.val at hv
        have := i.isLt
        omega
  unfold blankLabels Steane.onRegister
  by_cases hx : ∀ i, x (cleanWire n k i) = false
  · rw [if_pos hx]
    by_cases hSel : x ∘ selectorWire n k = (fun _ => false)
    · rw [if_pos hSel, if_pos (h.mp ⟨hx, hSel⟩)]
    · rw [if_neg hSel, if_neg (fun hp => hSel (h.mpr hp).2)]
      rfl
  · rw [if_neg hx, if_neg (fun hp => hx (h.mpr hp).1)]

end QSampVerif.NativeFiniteChoice
