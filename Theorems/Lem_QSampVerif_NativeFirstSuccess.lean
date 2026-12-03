import Theorems.Lem_QSampVerif_NativeControlledSwap
import Theorems.Lem_QSampVerif_NativeResponse
import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis

set_option autoImplicit false

namespace QSampVerif.NativeFirstSuccess

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

/-- Each independent trial has an acceptance bit and payload. The initial output
is the fallback, and the two sets of marker wires start at zero. -/
inductive Wire (trials width : ℕ) where
  | accept (i : Fin trials)
  | seen (i : Fin (trials + 1))
  | selected (i : Fin trials)
  | candidate (i : Fin trials) (j : Fin width)
  | output (j : Fin width)
  deriving DecidableEq

abbrev Layout (n trials width : ℕ) := Wire trials width ↪ Fin n

private theorem separate {n r k : ℕ} (L : Layout n r k) {a b : Wire r k} (h : a ≠ b) :
    L a ≠ L b := fun e => h (L.injective e)

private theorem append_run {n : ℕ} (u v : List (Instr n)) (ψ : QState n) :
    runLayer (u ++ v) ψ = runLayer v (runLayer u ψ) := List.foldl_append ..

private theorem cnot_run {n : ℕ} (a t : Fin n) (h : a ≠ t) (ψ : QState n) (x : Qubits n) :
    runLayer [.cnot a t h] ψ x = ψ (Function.update x t (xor (x t) (x a))) := rfl

private theorem x_run {n : ℕ} (a : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer [.x a] ψ x = ψ (Function.update x a (!x a)) :=
  x_apply_update a ψ x

private def xorOr {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    List (Instr n) :=
  [.cnot a t hat] ++ [.cnot b t hbt] ++ toffoli a b t hab hat hbt

private theorem xorOr_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (xorOr a b t hab hat hbt) ψ x = ψ (Function.update x t (xor (x t) (x a || x b))) := by
  simp only [xorOr, append_run, cnot_run, run_toffoli, Function.update_of_ne hat,
    Function.update_of_ne hbt, Function.update_self, Function.update_idem]
  congr 1
  cases x a <;> cases x b <;> cases x t <;> rfl

private def xorFresh {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    List (Instr n) :=
  [.x a] ++ toffoli a b t hab hat hbt ++ [.x a]

private theorem xorFresh_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (xorFresh a b t hab hat hbt) ψ x =
      ψ (Function.update x t (xor (x t) ((!x a) && x b))) := by
  simp only [xorFresh, append_run, x_run, run_toffoli, Function.update_of_ne hab.symm,
    Function.update_of_ne hat, Function.update_of_ne hat.symm, Function.update_self, Bool.not_not]
  apply congrArg ψ
  funext j
  by_cases ha : j = a
  · subst j
    simp [Function.update_of_ne hat]
  · by_cases ht : j = t
    · subst j
      simp [Function.update_of_ne hat.symm]
    · simp [Function.update_of_ne ha, Function.update_of_ne ht]

private def toggle {n : ℕ} (t : Fin n) (enable : Qubits n → Bool) (x : Qubits n) : Qubits n :=
  Function.update x t (xor (x t) (enable x))

private theorem toggle_involutive {n : ℕ} (t : Fin n) (enable : Qubits n → Bool)
    (hEnable : ∀ x b, enable (Function.update x t b) = enable x) :
    Function.Involutive (toggle t enable) := by
  intro x
  unfold toggle
  rw [Function.update_self, hEnable, Function.update_idem, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false, Function.update_eq_self]

private theorem basis_run_of_involutive {n : ℕ} (word : List (Instr n)) (act : Qubits n → Qubits n)
    (hInv : Function.Involutive act)
    (hRun : ∀ ψ x, runLayer word ψ x = ψ (act x)) (x : Qubits n) :
    runLayer word (basisAmplitudes x) = basisAmplitudes (act x) := by
  funext y
  have he : act y = x ↔ y = act x := ⟨fun h => (hInv y).symm.trans (congrArg act h),
    fun h => (congrArg act h).trans (hInv x)⟩
  simp only [hRun, basisAmplitudes, he]

/-- Whether any earlier independent attempt was accepted. -/
def seenBefore (accepted : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => seenBefore accepted i || accepted i

/-- The acceptance word has at most one first successful trial. -/
def firstAt (accepted : ℕ → Bool) (i : ℕ) : Bool := !seenBefore accepted i && accepted i

theorem seenBefore_eq_true (accepted : ℕ → Bool) (i : ℕ) :
    seenBefore accepted i = true ↔ ∃ j < i, accepted j = true := by
  induction i with
  | zero => simp [seenBefore]
  | succ i ih =>
    simp only [seenBefore, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, he⟩ | hi)
      · exact ⟨j, by omega, he⟩
      · exact ⟨i, by omega, hi⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j = i
      · exact .inr (h ▸ he)
      · exact .inl ⟨j, by omega, he⟩

theorem firstAt_eq_true (accepted : ℕ → Bool) (i : ℕ) :
    firstAt accepted i = true ↔ accepted i = true ∧ ∀ j < i, accepted j = false := by
  simp only [firstAt, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · rintro ⟨hn, hi⟩
    exact ⟨hi, fun j hj hb => hn ((seenBefore_eq_true accepted i).mpr ⟨j, hj, hb⟩)⟩
  · rintro ⟨hi, hn⟩
    exact ⟨fun hb => by
      obtain ⟨j, hj, ht⟩ := (seenBefore_eq_true accepted i).mp hb
      exact hn j hj ht, hi⟩

/-- Read valid flags from the input registers. Values beyond the last trial are zero. -/
def readAccepted {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (i : ℕ) : Bool :=
  if h : i < r then x (L (.accept ⟨i, h⟩)) else false

private def markRow {n r k : ℕ} (L : Layout n r k) (i : Fin r) : List (Instr n) :=
  xorFresh (L (.seen i.castSucc)) (L (.accept i)) (L (.selected i))
    (separate L (by simp)) (separate L (by simp)) (separate L (by simp)) ++
  xorOr (L (.seen i.castSucc)) (L (.accept i)) (L (.seen i.succ))
    (separate L (by simp)) (separate L (by
      intro h
      have hi := congrArg Fin.val (Wire.seen.inj h)
      simp at hi))
    (separate L (by simp))

private def markBasis {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) : Qubits n :=
  let y := toggle (L (.selected i)) (fun z => !z (L (.seen i.castSucc)) && z (L (.accept i))) x
  toggle (L (.seen i.succ)) (fun z => z (L (.seen i.castSucc)) || z (L (.accept i))) y

private theorem markRow_run {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) :
    runLayer (markRow L i) (basisAmplitudes x) = basisAmplitudes (markBasis L i x) := by
  have hPrevNext : L (.seen i.castSucc) ≠ L (.seen i.succ) := by
    apply separate L
    intro h
    have hi := congrArg Fin.val (Wire.seen.inj h)
    simp at hi
  have hFirst : ∀ ψ, ∀ y : Qubits n, runLayer
      (xorFresh (L (.seen i.castSucc)) (L (.accept i)) (L (.selected i))
        (separate L (by simp)) (separate L (by simp)) (separate L (by simp))) ψ y =
      ψ (toggle (L (.selected i)) (fun z => !z (L (.seen i.castSucc)) && z (L (.accept i))) y) :=
    fun ψ y => xorFresh_run _ _ _ _ _ _ ψ y
  have hRest : ∀ ψ, ∀ y : Qubits n, runLayer
      (xorOr (L (.seen i.castSucc)) (L (.accept i)) (L (.seen i.succ))
        (separate L (by simp)) hPrevNext (separate L (by simp))) ψ y =
      ψ (toggle (L (.seen i.succ)) (fun z => z (L (.seen i.castSucc)) || z (L (.accept i))) y) :=
    fun ψ y => xorOr_run _ _ _ _ _ _ ψ y
  have hInvSel : Function.Involutive (toggle (L (.selected i))
      (fun z => !z (L (.seen i.castSucc)) && z (L (.accept i)))) := by
    apply toggle_involutive
    intro y b
    rw [Function.update_of_ne (separate L (by simp : Wire.seen i.castSucc ≠ .selected i)),
      Function.update_of_ne (separate L (by simp : Wire.accept i ≠ .selected i))]
  have hInvPrev : Function.Involutive (toggle (L (.seen i.succ))
      (fun z => z (L (.seen i.castSucc)) || z (L (.accept i)))) := by
    apply toggle_involutive
    intro y b
    rw [Function.update_of_ne hPrevNext,
      Function.update_of_ne (separate L (by simp : Wire.accept i ≠ .seen i.succ))]
  rw [markRow, append_run, basis_run_of_involutive _ _ hInvSel hFirst,
    basis_run_of_involutive _ _ hInvPrev hRest]
  rfl


private theorem markBasis_off {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n)
    (j : Fin n) (hs : j ≠ L (.selected i)) (ht : j ≠ L (.seen i.succ)) :
    markBasis L i x j = x j := by
  simp only [markBasis, toggle, Function.update_of_ne hs, Function.update_of_ne ht]

private theorem markBasis_selected {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) :
    markBasis L i x (L (.selected i)) =
      xor (x (L (.selected i))) ((!x (L (.seen i.castSucc))) && x (L (.accept i))) := by
  simp only [markBasis, toggle, Function.update_of_ne (separate L (by simp :
    Wire.selected i ≠ .seen i.succ)), Function.update_self]

private theorem markBasis_seen {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) :
    markBasis L i x (L (.seen i.succ)) =
      xor (x (L (.seen i.succ))) (x (L (.seen i.castSucc)) || x (L (.accept i))) := by
  simp only [markBasis, toggle, Function.update_self,
    Function.update_of_ne (separate L (by simp : Wire.seen i.castSucc ≠ .selected i)),
    Function.update_of_ne (separate L (by simp : Wire.seen i.succ ≠ .selected i)),
    Function.update_of_ne (separate L (by simp : Wire.accept i ≠ .selected i))]

private def markerWord {n r k : ℕ} (L : Layout n r k) : (t : ℕ) → t ≤ r → List (Instr n)
  | 0, _ => []
  | t + 1, h => markerWord L t (by omega) ++ markRow L ⟨t, by omega⟩

private def markerBasis {n r k : ℕ} (L : Layout n r k) (x : Qubits n) : (t : ℕ) → t ≤ r → Qubits n
  | 0, _ => x
  | t + 1, h => markBasis L ⟨t, by omega⟩ (markerBasis L x t (by omega))

private theorem markerWord_run {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (t : ℕ) (h : t ≤ r) :
    runLayer (markerWord L t h) (basisAmplitudes x) = basisAmplitudes (markerBasis L x t h) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [markerWord, markerBasis, append_run, ih, markRow_run]

private theorem markerBasis_off {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (t : ℕ) (h : t ≤ r)
    (j : Fin n) (hs : ∀ i, j ≠ L (.selected i)) (ht : ∀ i, j ≠ L (.seen i)) :
    markerBasis L x t h j = x j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [markerBasis, markBasis_off L _ _ j (hs _) (ht _), ih]

private theorem markerBasis_accept {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (t : ℕ) (h : t ≤ r)
    (i : Fin r) : markerBasis L x t h (L (.accept i)) = x (L (.accept i)) :=
  markerBasis_off L x t h _ (fun _ => separate L (by simp)) (fun _ => separate L (by simp))

/-- Clean markers produce exactly the prefix OR and first-success bits. -/
private theorem markerBasis_values {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (t : ℕ) (h : t ≤ r) :
    (∀ j : Fin (r + 1), markerBasis L x t h (L (.seen j)) =
      if j.val ≤ t then seenBefore (readAccepted L x) j.val else false) ∧
    (∀ j : Fin r, markerBasis L x t h (L (.selected j)) =
      if j.val < t then firstAt (readAccepted L x) j.val else false) := by
  induction t with
  | zero =>
    constructor
    · intro j
      rw [markerBasis, hSeen]
      by_cases hj : j.val ≤ 0
      · have hz : j.val = 0 := by omega
        simp [hz, seenBefore]
      · simp [hj]
    · intro j
      simp [markerBasis, hSelected]
  | succ t ih =>
    let i : Fin r := ⟨t, by omega⟩
    have ht : t ≤ r := by omega
    let y := markerBasis L x t ht
    have hPrev : y (L (.seen i.castSucc)) = seenBefore (readAccepted L x) t := by
      have ht0 : i.castSucc.val ≤ t := le_rfl
      exact (ih ht).1 i.castSucc |>.trans (if_pos ht0)
    have hAccept : y (L (.accept i)) = readAccepted L x t := by
      dsimp only [y]
      rw [markerBasis_accept]
      simp [readAccepted, i, show t < r by omega]
    constructor
    · intro j
      change markBasis L i y (L (.seen j)) = _
      by_cases hj : j = i.succ
      · subst j
        have hOld : y (L (.seen i.succ)) = false :=
          ((ih ht).1 i.succ).trans (if_neg (show ¬i.succ.val ≤ t by change ¬ t + 1 ≤ t; omega))
        rw [markBasis_seen, hOld, hPrev, hAccept, Bool.false_xor]
        change (seenBefore (readAccepted L x) t || readAccepted L x t) =
          (if t + 1 ≤ t + 1 then seenBefore (readAccepted L x) (t + 1) else false)
        simp [seenBefore]
      · rw [markBasis_off L i y _ (separate L (by simp))
            (separate L (fun he => hj (Wire.seen.inj he)))]
        dsimp only [y]
        rw [(ih ht).1 j]
        have hval : j.val ≠ t + 1 := fun he => hj (Fin.ext he)
        have hiff : j.val ≤ t + 1 ↔ j.val ≤ t := by omega
        simp only [hiff]
    · intro j
      change markBasis L i y (L (.selected j)) = _
      by_cases hj : j = i
      · subst j
        have hOld : y (L (.selected i)) = false :=
          ((ih ht).2 i).trans (if_neg (show ¬i.val < t by change ¬ t < t; omega))
        rw [markBasis_selected, hOld, hPrev, hAccept, Bool.false_xor]
        change (!seenBefore (readAccepted L x) t && readAccepted L x t) =
          (if t < t + 1 then firstAt (readAccepted L x) t else false)
        simp [firstAt]
      · rw [markBasis_off L i y _ (separate L (fun he => hj (Wire.selected.inj he)))
            (separate L (by simp))]
        dsimp only [y]
        rw [(ih ht).2 j]
        have hval : j.val ≠ t := fun he => hj (Fin.ext he)
        have hiff : j.val < t + 1 ↔ j.val < t := by omega
        simp only [hiff]


private def swapPair {n r k : ℕ} (L : Layout n r k) (i : Fin r) (j : Fin k) : List (Instr n) :=
  controlledSwap (L (.selected i)) (L (.candidate i j)) (L (.output j))
    (separate L (by simp)) (separate L (by simp)) (separate L (by simp))

private def swapPairBasis {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) (j : Fin k) : Qubits n :=
  controlledSwapBasis (L (.selected i)) (L (.candidate i j)) (L (.output j)) x

private def bankWord {n r k : ℕ} (L : Layout n r k) (i : Fin r) (js : List (Fin k)) : List (Instr n) :=
  js.flatMap (swapPair L i)

private def bankBasis {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (x : Qubits n) : Qubits n :=
  js.foldl (swapPairBasis L i) x

private theorem bankWord_run {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (x : Qubits n) :
    runLayer (bankWord L i js) (basisAmplitudes x) = basisAmplitudes (bankBasis L i js x) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    have hs : runLayer (swapPair L i j) (basisAmplitudes x) =
        basisAmplitudes (swapPairBasis L i x j) := by
      apply basis_run_of_involutive
      · exact controlledSwapBasis_involutive _ _ _
          (separate L (by simp)) (separate L (by simp)) (separate L (by simp))
      · exact run_controlledSwap _ _ _ _ _ _
    rw [bankWord, List.flatMap_cons, append_run, hs]
    exact ih _

private theorem bankBasis_off {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (x : Qubits n) (z : Fin n)
    (hCandidate : ∀ j ∈ js, z ≠ L (.candidate i j)) (hOutput : ∀ j ∈ js, z ≠ L (.output j)) :
    bankBasis L i js x z = x z := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    change bankBasis L i js (swapPairBasis L i x j) z = _
    rw [ih _ (fun a ha => hCandidate a (List.mem_cons_of_mem _ ha))
      (fun a ha => hOutput a (List.mem_cons_of_mem _ ha))]
    exact controlledSwapBasis_off _ _ _ _ _ (hCandidate _ (by simp)) (hOutput _ (by simp))

private theorem bankBasis_output {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (hNodup : js.Nodup) (x : Qubits n) (j : Fin k) :
    bankBasis L i js x (L (.output j)) =
      if j ∈ js then (if x (L (.selected i)) then x (L (.candidate i j)) else x (L (.output j)))
      else x (L (.output j)) := by
  induction js generalizing x with
  | nil => simp [bankBasis]
  | cons a js ih =>
    let y := swapPairBasis L i x a
    change bankBasis L i js y (L (.output j)) = _
    rw [ih (List.nodup_cons.mp hNodup).2 y]
    have hSel : y (L (.selected i)) = x (L (.selected i)) :=
      controlledSwapBasis_off _ _ _ _ _ (separate L (by simp)) (separate L (by simp))
    by_cases hja : j = a
    · subst j
      rw [if_neg (List.nodup_cons.mp hNodup).1]
      simpa only [List.mem_cons, true_or, if_true, y, swapPairBasis] using
        controlledSwapBasis_right (L (.selected i)) (L (.candidate i a)) (L (.output a)) x
    · have hyOut : y (L (.output j)) = x (L (.output j)) :=
        controlledSwapBasis_off _ _ _ _ _ (separate L (by simp))
          (separate L (fun h => hja (Wire.output.inj h)))
      have hyCand : y (L (.candidate i j)) = x (L (.candidate i j)) :=
        controlledSwapBasis_off _ _ _ _ _ (separate L (fun h => hja (Wire.candidate.inj h).2))
          (separate L (by simp))
      simp only [hSel, hyOut, hyCand, List.mem_cons, hja, false_or]

private def swapsWord {n r k : ℕ} (L : Layout n r k) : (t : ℕ) → t ≤ r → List (Instr n)
  | 0, _ => []
  | t + 1, h => swapsWord L t (by omega) ++ bankWord L ⟨t, by omega⟩ (List.finRange k)

private def swapsBasis {n r k : ℕ} (L : Layout n r k) (x : Qubits n) : (t : ℕ) → t ≤ r → Qubits n
  | 0, _ => x
  | t + 1, h => bankBasis L ⟨t, by omega⟩ (List.finRange k) (swapsBasis L x t (by omega))

private theorem swapsWord_run {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (t : ℕ) (h : t ≤ r) :
    runLayer (swapsWord L t h) (basisAmplitudes x) = basisAmplitudes (swapsBasis L x t h) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [swapsWord, swapsBasis, append_run, ih, bankWord_run]

private theorem swapsBasis_selected {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (i : Fin r) :
    swapsBasis L x t ht (L (.selected i)) = x (L (.selected i)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [swapsBasis, bankBasis_off, ih]
    · intro j _
      exact separate L (by simp)
    · intro j _
      exact separate L (by simp)

private theorem swapsBasis_future {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (i : Fin r) (hi : t ≤ i.val) (j : Fin k) :
    swapsBasis L x t ht (L (.candidate i j)) = x (L (.candidate i j)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [swapsBasis, bankBasis_off, ih (by omega) (by omega)]
    · intro a _
      apply separate L
      intro h
      have he := congrArg Fin.val (Wire.candidate.inj h).1
      change i.val = t at he
      omega
    · intro a _
      exact separate L (by simp)

private theorem swapsBasis_output_succ {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t + 1 ≤ r) (j : Fin k) :
    let i : Fin r := ⟨t, by omega⟩
    swapsBasis L x (t + 1) ht (L (.output j)) =
      if x (L (.selected i)) then x (L (.candidate i j))
      else swapsBasis L x t (by omega) (L (.output j)) := by
  simp only [swapsBasis, bankBasis_output L _ _ (List.nodup_finRange _),
    List.mem_finRange, if_true, swapsBasis_selected]
  rw [swapsBasis_future]
  rfl

private theorem swapsBasis_no_success {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (hNone : ∀ i : Fin r, i.val < t → x (L (.selected i)) = false) (j : Fin k) :
    swapsBasis L x t ht (L (.output j)) = x (L (.output j)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [swapsBasis_output_succ]
    have hLast := hNone ⟨t, by omega⟩ (Nat.lt_succ_self t)
    simp only [hLast, Bool.false_eq_true, if_false]
    exact ih (by omega) (fun i hi => hNone i (by omega))

private theorem swapsBasis_one_success {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (i : Fin r) (hi : i.val < t)
    (hSelect : x (L (.selected i)) = true)
    (hOthers : ∀ a : Fin r, a ≠ i → x (L (.selected a)) = false) (j : Fin k) :
    swapsBasis L x t ht (L (.output j)) = x (L (.candidate i j)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [swapsBasis_output_succ]
    let last : Fin r := ⟨t, by omega⟩
    change (if x (L (.selected last)) then x (L (.candidate last j)) else _) = _
    by_cases h : last = i
    · simp only [h, hSelect, if_true]
    · rw [hOthers last h]
      simp only [Bool.false_eq_true, if_false]
      apply ih (by omega)
      have he : i.val ≠ t := fun e => h (Fin.ext e.symm)
      omega


theorem firstAt_unique (accepted : ℕ → Bool) {i j : ℕ}
    (hi : firstAt accepted i = true) (hj : firstAt accepted j = true) : i = j := by
  have hi' := (firstAt_eq_true accepted i).mp hi
  have hj' := (firstAt_eq_true accepted j).mp hj
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact Bool.false_ne_true ((hj'.2 i h).symm.trans hi'.1)
  · exact Bool.false_ne_true ((hi'.2 j h).symm.trans hj'.1)

/-- Compute the first accepted trial from read-only flags and move its
quantum payload to the output bank. The output initially holds a fallback. -/
def circuit {n r k : ℕ} (L : Layout n r k) : Layered n :=
  singletonLayers [markerWord L r le_rfl ++ swapsWord L r le_rfl]

/-- The underlying permutation on basis assignments. -/
def selectBasis {n r k : ℕ} (L : Layout n r k) (x : Qubits n) : Qubits n :=
  swapsBasis L (markerBasis L x r le_rfl) r le_rfl

theorem circuit_basis {n r k : ℕ} (L : Layout n r k) (x : Qubits n) :
    runLayered (circuit L) (basisAmplitudes x) = basisAmplitudes (selectBasis L x) := by
  rw [circuit, singletonLayers_run]
  change runLayer (markerWord L r le_rfl ++ swapsWord L r le_rfl) (basisAmplitudes x) = _
  rw [append_run, markerWord_run, swapsWord_run]
  rfl

theorem selectBasis_selected {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) :
    selectBasis L x (L (.selected i)) = firstAt (readAccepted L x) i.val := by
  unfold selectBasis
  rw [swapsBasis_selected, (markerBasis_values L x hSeen hSelected r le_rfl).2 i, if_pos i.isLt]

/-- If the acceptance flag at `i` is the first true flag, the entire original
payload at `i` is moved to the output. -/
theorem selectBasis_output_first {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (j : Fin k) :
    selectBasis L x (L (.output j)) = x (L (.candidate i j)) := by
  let y := markerBasis L x r le_rfl
  have hFlag (a : Fin r) : y (L (.selected a)) = firstAt (readAccepted L x) a.val :=
    ((markerBasis_values L x hSeen hSelected r le_rfl).2 a).trans (if_pos a.isLt)
  have hOther (a : Fin r) (ha : a ≠ i) : y (L (.selected a)) = false := by
    rw [hFlag, Bool.eq_false_iff]
    intro hTrue
    exact ha (Fin.ext (firstAt_unique (readAccepted L x) hTrue hFirst))
  change swapsBasis L y r le_rfl (L (.output j)) = _
  rw [swapsBasis_one_success L y r le_rfl i i.isLt ((hFlag i).trans hFirst) hOther]
  exact markerBasis_off L x r le_rfl _ (fun _ => separate L (by simp)) (fun _ => separate L (by simp))

/-- If all flags are false, the output retains its original fallback. -/
theorem selectBasis_output_fallback {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (j : Fin k) :
    selectBasis L x (L (.output j)) = x (L (.output j)) := by
  let y := markerBasis L x r le_rfl
  have hFlag (a : Fin r) : y (L (.selected a)) = firstAt (readAccepted L x) a.val :=
    ((markerBasis_values L x hSeen hSelected r le_rfl).2 a).trans (if_pos a.isLt)
  have hOther (a : Fin r) : y (L (.selected a)) = false := by
    rw [hFlag]
    have ha : readAccepted L x a.val = false := by simp [readAccepted, a.isLt, hNone]
    simp [firstAt, ha]
  change swapsBasis L y r le_rfl (L (.output j)) = _
  rw [swapsBasis_no_success L y r le_rfl (fun i _ => hOther i)]
  exact markerBasis_off L x r le_rfl _ (fun _ => separate L (by simp)) (fun _ => separate L (by simp))

private theorem markRow_length {n r k : ℕ} (L : Layout n r k) (i : Fin r) :
    (markRow L i).length = 78 := by
  simp [markRow, xorOr, xorFresh, toffoli_length]

private theorem markerWord_length {n r k : ℕ} (L : Layout n r k) (t : ℕ) (ht : t ≤ r) :
    (markerWord L t ht).length = t * 78 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [markerWord, List.length_append, ih, markRow_length, Nat.succ_mul]

private theorem bankWord_length {n r k : ℕ} (L : Layout n r k) (i : Fin r) (js : List (Fin k)) :
    (bankWord L i js).length = js.length * 39 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (swapPair L i j ++ bankWord L i js).length = _
    simp only [List.length_append, swapPair, controlledSwap_length, ih, List.length_cons, Nat.succ_mul]
    omega

private theorem swapsWord_length {n r k : ℕ} (L : Layout n r k) (t : ℕ) (ht : t ≤ r) :
    (swapsWord L t ht).length = t * (k * 39) := by
  induction t with
  | zero => simp [swapsWord]
  | succ t ih =>
    simp only [swapsWord, List.length_append, ih, bankWord_length, List.length_finRange, Nat.succ_mul]

theorem circuit_numInstr {n r k : ℕ} (L : Layout n r k) :
    numInstr (circuit L) = r * (78 + k * 39) := by
  rw [circuit, singletonLayers_numInstr]
  change (markerWord L r le_rfl ++ swapsWord L r le_rfl).length + 0 = _
  rw [Nat.add_zero, List.length_append, markerWord_length, swapsWord_length, Nat.mul_add]

theorem circuit_valid {n r k : ℕ} (L : Layout n r k) : ∀ l ∈ circuit L, LayerOk l :=
  singletonLayers_layerOk _


/-- Every true acceptance flag is preceded by a unique first successful trial. -/
theorem firstAt_exists_lt (accepted : ℕ → Bool) (t : ℕ) :
    (∃ i < t, firstAt accepted i = true) ↔ seenBefore accepted t = true := by
  induction t with
  | zero => simp [seenBefore]
  | succ t ih =>
    constructor
    · rintro ⟨i, hi, h⟩
      exact (seenBefore_eq_true accepted (t + 1)).mpr
        ⟨i, hi, ((firstAt_eq_true accepted i).mp h).1⟩
    · intro hs
      by_cases h : seenBefore accepted t
      · obtain ⟨i, hi, hFirst⟩ := ih.mpr h
        exact ⟨i, by omega, hFirst⟩
      · have hFlag : accepted t = true := by simpa [seenBefore, h] using hs
        exact ⟨t, Nat.lt_succ_self _, by simp [firstAt, h, hFlag]⟩

theorem selectBasis_injective {n r k : ℕ} (L : Layout n r k) :
    Function.Injective (selectBasis L) := by
  intro x y h
  have hRun : runLayered (circuit L) (basisAmplitudes x) =
      runLayered (circuit L) (basisAmplitudes y) := by rw [circuit_basis, circuit_basis, h]
  have hInv := congrArg (runLayered (inverseNativeCircuit (circuit L))) hRun
  simp only [inverseNativeCircuit_run] at hInv
  by_contra hxy
  have he := congrFun hInv x
  simp [basisAmplitudes, hxy] at he

/-- The basis-level selector also specifies the exact coherent amplitude
on every output reached from an arbitrary superposition of inputs. -/
theorem circuit_apply {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n) :
    runLayered (circuit L) ψ (selectBasis L x) = ψ x := by
  classical
  have hExpand : ψ = ∑ y : Qubits n, ψ y • basisAmplitudes y := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  let U := nativeCircuitLinear (circuit L)
  have hU (v : QState n) : U v = runLayered (circuit L) v := nativeCircuitLinear_apply _ _
  have hMap : runLayered (circuit L) ψ =
      ∑ y : Qubits n, ψ y • basisAmplitudes (selectBasis L y) := calc
    _ = U ψ := (hU ψ).symm
    _ = U (∑ y : Qubits n, ψ y • basisAmplitudes y) := congrArg U hExpand
    _ = _ := by
      rw [map_sum]
      simp only [map_smul]
      simp only [hU, circuit_basis]
  rw [hMap, Finset.sum_apply]
  rw [Finset.sum_eq_single x]
  · simp [basisAmplitudes]
  · intro y _ hy
    simp [basisAmplitudes, show selectBasis L x ≠ selectBasis L y from fun h =>
      hy ((selectBasis_injective L h).symm)]
  · simp


private theorem swapsBasis_off {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (z : Fin n)
    (hCandidate : ∀ i j, z ≠ L (.candidate i j)) (hOutput : ∀ j, z ≠ L (.output j)) :
    swapsBasis L x t ht z = x z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [swapsBasis, bankBasis_off, ih]
    · intro j _
      exact hCandidate _ j
    · intro j _
      exact hOutput j

theorem selectBasis_accept {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (i : Fin r) :
    selectBasis L x (L (.accept i)) = x (L (.accept i)) := by
  unfold selectBasis
  rw [swapsBasis_off L _ _ _ _ (fun _ _ => separate L (by simp)) (fun _ => separate L (by simp))]
  exact markerBasis_accept L x r le_rfl i

theorem selectBasis_seen {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin (r + 1)) :
    selectBasis L x (L (.seen i)) = seenBefore (readAccepted L x) i.val := by
  unfold selectBasis
  rw [swapsBasis_off L _ _ _ _ (fun _ _ => separate L (by simp)) (fun _ => separate L (by simp))]
  have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
  exact ((markerBasis_values L x hSeen hSelected r le_rfl).1 i).trans (if_pos hi)

theorem selectBasis_off_layout {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (j : Fin n)
    (h : ∀ a, j ≠ L a) : selectBasis L x j = x j := by
  unfold selectBasis
  rw [swapsBasis_off L _ _ _ _ (fun _ _ => h _) (fun _ => h _)]
  exact markerBasis_off L x r le_rfl j (fun _ => h _) (fun _ => h _)

/-- Number of wires in the standalone selector, including the trial payloads,
acceptance flags, scratch markers and fallback output. -/
def width (trials payload : ℕ) : ℕ :=
  trials + ((trials + 1) + (trials + (trials * payload + payload)))

private def wireSum (r k : ℕ) :
    Wire r k ≃ Fin r ⊕ (Fin (r + 1) ⊕ (Fin r ⊕ ((Fin r × Fin k) ⊕ Fin k))) where
  toFun
    | .accept i => .inl i
    | .seen i => .inr (.inl i)
    | .selected i => .inr (.inr (.inl i))
    | .candidate i j => .inr (.inr (.inr (.inl (i, j))))
    | .output j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl i => .accept i
    | .inr (.inl i) => .seen i
    | .inr (.inr (.inl i)) => .selected i
    | .inr (.inr (.inr (.inl (i, j)))) => .candidate i j
    | .inr (.inr (.inr (.inr j))) => .output j
  left_inv := by intro w; cases w <;> rfl
  right_inv := by rintro (i | (i | (i | (⟨i, j⟩ | j)))) <;> rfl

/-- A concrete contiguous layout; the same word can also be placed using any
injective layout inside the prefix simulator's ambient register. -/
def compactLayout (r k : ℕ) : Layout (width r k) r k :=
  let tail := (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin k))).trans finSumFinEquiv
  let votes := (Equiv.sumCongr (Equiv.refl (Fin r)) tail).trans finSumFinEquiv
  let history := (Equiv.sumCongr (Equiv.refl (Fin (r + 1))) votes).trans finSumFinEquiv
  let all := (Equiv.sumCongr (Equiv.refl (Fin r)) history).trans finSumFinEquiv
  ((wireSum r k).trans all).toEmbedding


private theorem bankBasis_idle {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (x : Qubits n) (h : x (L (.selected i)) = false) :
    bankBasis L i js x = x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change bankBasis L i js (swapPairBasis L i x j) = x
    have hx : swapPairBasis L i x j = x := by simp [swapPairBasis, controlledSwapBasis, h]
    rw [hx, ih]

private theorem swapsBasis_idle {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (hNone : ∀ i : Fin r, i.val < t → x (L (.selected i)) = false) :
    swapsBasis L x t ht = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin r := ⟨t, by omega⟩
    change bankBasis L i (List.finRange k) (swapsBasis L x t (by omega)) = x
    rw [ih (by omega) (fun a ha => hNone a (by omega))]
    exact bankBasis_idle L i _ x (hNone i (Nat.lt_succ_self t))

private theorem swapsBasis_only {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (i : Fin r) (hi : i.val < t)
    (hOthers : ∀ a : Fin r, a ≠ i → x (L (.selected a)) = false) :
    swapsBasis L x t ht = bankBasis L i (List.finRange k) x := by
  induction t with
  | zero => omega
  | succ t ih =>
    let last : Fin r := ⟨t, by omega⟩
    change bankBasis L last (List.finRange k) (swapsBasis L x t (by omega)) = _
    by_cases h : last = i
    · rw [h, swapsBasis_idle]
      intro a ha
      exact hOthers a (fun he => by
        have heq := congrArg Fin.val (he.trans h.symm)
        exact (Nat.ne_of_lt ha) heq)
    · have hFalse : swapsBasis L x t (by omega) (L (.selected last)) = false :=
        (swapsBasis_selected L x t (by omega) last).trans (hOthers last h)
      rw [bankBasis_idle L last _ _ hFalse]
      apply ih (by omega)
      have hne : i.val ≠ t := fun e => h (Fin.ext e.symm)
      omega

private theorem bankBasis_candidate {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (hNodup : js.Nodup) (x : Qubits n) (j : Fin k) :
    bankBasis L i js x (L (.candidate i j)) =
      if j ∈ js then (if x (L (.selected i)) then x (L (.output j)) else x (L (.candidate i j)))
      else x (L (.candidate i j)) := by
  induction js generalizing x with
  | nil => simp [bankBasis]
  | cons a js ih =>
    let y := swapPairBasis L i x a
    change bankBasis L i js y (L (.candidate i j)) = _
    rw [ih (List.nodup_cons.mp hNodup).2 y]
    have hSel : y (L (.selected i)) = x (L (.selected i)) :=
      controlledSwapBasis_off _ _ _ _ _ (separate L (by simp)) (separate L (by simp))
    by_cases hja : j = a
    · subst j
      rw [if_neg (List.nodup_cons.mp hNodup).1]
      simpa only [List.mem_cons, true_or, if_true, y, swapPairBasis] using
        controlledSwapBasis_left (L (.selected i)) (L (.candidate i a)) (L (.output a))
          (separate L (by simp)) x
    · have hyOut : y (L (.output j)) = x (L (.output j)) :=
        controlledSwapBasis_off _ _ _ _ _ (separate L (by simp))
          (separate L (fun h => hja (Wire.output.inj h)))
      have hyCand : y (L (.candidate i j)) = x (L (.candidate i j)) :=
        controlledSwapBasis_off _ _ _ _ _ (separate L (fun h => hja (Wire.candidate.inj h).2))
          (separate L (by simp))
      simp only [hSel, hyOut, hyCand, List.mem_cons, hja, false_or]

private theorem selected_other_false {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) :
    ∀ a : Fin r, a ≠ i → markerBasis L x r le_rfl (L (.selected a)) = false := by
  intro a ha
  rw [(markerBasis_values L x hSeen hSelected r le_rfl).2 a, if_pos a.isLt, Bool.eq_false_iff]
  intro hTrue
  exact ha (Fin.ext (firstAt_unique (readAccepted L x) hTrue hFirst))

/-- The chosen trial receives the old fallback register, while all other trial
registers remain exactly where they were. -/
theorem selectBasis_candidate_first {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (a : Fin r) (j : Fin k) :
    selectBasis L x (L (.candidate a j)) = if a = i then x (L (.output j)) else x (L (.candidate a j)) := by
  let y := markerBasis L x r le_rfl
  have hY : y (L (.selected i)) = true :=
    ((markerBasis_values L x hSeen hSelected r le_rfl).2 i).trans ((if_pos i.isLt).trans hFirst)
  change swapsBasis L y r le_rfl (L (.candidate a j)) = _
  rw [swapsBasis_only L y r le_rfl i i.isLt (selected_other_false L x hSeen hSelected i hFirst)]
  by_cases ha : a = i
  · subst a
    rw [bankBasis_candidate _ _ _ (List.nodup_finRange _), if_pos (List.mem_finRange _), if_pos hY, if_pos rfl]
    exact markerBasis_off L x r le_rfl _ (fun _ => separate L (by simp)) (fun _ => separate L (by simp))
  · rw [bankBasis_off L i _ y _ (fun b _ => separate L (fun h => ha (Wire.candidate.inj h).1))
      (fun _ _ => separate L (by simp)), if_neg ha]
    exact markerBasis_off L x r le_rfl _ (fun _ => separate L (by simp)) (fun _ => separate L (by simp))

theorem selectBasis_candidate_fallback {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (a : Fin r) (j : Fin k) :
    selectBasis L x (L (.candidate a j)) = x (L (.candidate a j)) := by
  let y := markerBasis L x r le_rfl
  have hFlag (b : Fin r) : y (L (.selected b)) = false := by
    have hr : readAccepted L x b.val = false := by simp [readAccepted, b.isLt, hNone]
    exact ((markerBasis_values L x hSeen hSelected r le_rfl).2 b).trans
      ((if_pos b.isLt).trans (by simp [firstAt, hr]))
  change swapsBasis L y r le_rfl (L (.candidate a j)) = _
  rw [swapsBasis_idle L y r le_rfl (fun i _ => hFlag i)]
  exact markerBasis_off L x r le_rfl _ (fun _ => separate L (by simp)) (fun _ => separate L (by simp))

/-- The native output bank as an embedding, for insertion of a next-attempt circuit. -/
def outputWire {n r k : ℕ} (L : Layout n r k) : Fin k ↪ Fin n :=
  ⟨fun j => L (.output j), fun _ _ h => Wire.output.inj (L.injective h)⟩

/-- The original quantum payload for one independent preparation attempt. -/
def candidateWire {n r k : ℕ} (L : Layout n r k) (i : Fin r) : Fin k ↪ Fin n :=
  ⟨fun j => L (.candidate i j), fun _ _ h => (Wire.candidate.inj (L.injective h)).2⟩


private theorem replacement_off_tags {n r k : ℕ} (L : Layout n r k)
    (tag : Fin k → Wire r k) (e : Fin k ↪ Fin n) (he : ∀ j, e j = L (tag j))
    (x : Qubits n) (v : Qubits k) (a : Wire r k) (ha : ∀ j, a ≠ tag j) :
    Steane.replaceBits e x v (L a) = x (L a) := by
  apply Steane.replaceBits_outside
  rintro ⟨j, hj⟩
  rw [he j] at hj
  exact ha j (L.injective hj.symm)

private theorem readAccepted_replace_of_separate {n r k : ℕ} (L : Layout n r k)
    (e : Fin k ↪ Fin n) (x : Qubits n) (v : Qubits k)
    (h : ∀ i j, e j ≠ L (.accept i)) :
    readAccepted L (Steane.replaceBits e x v) = readAccepted L x := by
  funext i
  simp only [readAccepted]
  split
  · apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact h _ j hj
  · rfl

/-- Replacing the successful input payload before selection is exactly
the same basis assignment as replacing the output afterward. -/
theorem selectBasis_replace_first {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (v : Qubits k) :
    selectBasis L (Steane.replaceBits (candidateWire L i) x v) =
      Steane.replaceBits (outputWire L) (selectBasis L x) v := by
  let y := Steane.replaceBits (candidateWire L i) x v
  have hY (a : Wire r k) (ha : ∀ j, a ≠ .candidate i j) : y (L a) = x (L a) :=
    replacement_off_tags L _ _ (fun _ => rfl) x v a ha
  have hOut (a : Wire r k) (ha : ∀ j, a ≠ .output j) :
      Steane.replaceBits (outputWire L) (selectBasis L x) v (L a) = selectBasis L x (L a) :=
    replacement_off_tags L _ _ (fun _ => rfl) _ v a ha
  have hRead : readAccepted L y = readAccepted L x :=
    readAccepted_replace_of_separate L _ x v (fun _ _ => separate L (by simp))
  have hYseen (j) : y (L (.seen j)) = false := (hY _ (fun _ => by simp)).trans (hSeen j)
  have hYselected (j) : y (L (.selected j)) = false := (hY _ (fun _ => by simp)).trans (hSelected j)
  have hYfirst : firstAt (readAccepted L y) i.val = true := by rw [hRead]; exact hFirst
  change selectBasis L y = _
  funext z
  by_cases hz : ∃ a, L a = z
  · obtain ⟨a, rfl⟩ := hz
    cases a with
    | accept j =>
      rw [hOut _ (fun _ => by simp), selectBasis_accept, selectBasis_accept, hY _ (fun _ => by simp)]
    | seen j =>
      rw [hOut _ (fun _ => by simp), selectBasis_seen L y hYseen hYselected,
        selectBasis_seen L x hSeen hSelected, hRead]
    | selected j =>
      rw [hOut _ (fun _ => by simp), selectBasis_selected L y hYseen hYselected,
        selectBasis_selected L x hSeen hSelected, hRead]
    | candidate a j =>
      rw [hOut _ (fun _ => by simp), selectBasis_candidate_first L y hYseen hYselected i hYfirst,
        selectBasis_candidate_first L x hSeen hSelected i hFirst]
      by_cases ha : a = i
      · rw [if_pos ha, if_pos ha, hY _ (fun _ => by simp)]
      · rw [if_neg ha, if_neg ha, hY _ (fun b h => ha (Wire.candidate.inj h).1)]
    | output j =>
      rw [selectBasis_output_first L y hYseen hYselected i hYfirst]
      exact (Steane.replaceBits_inside _ x v j).trans (Steane.replaceBits_inside _ (selectBasis L x) v j).symm
  · have hOff (a : Wire r k) : z ≠ L a := fun e => hz ⟨a, e.symm⟩
    rw [selectBasis_off_layout L y z hOff, Steane.replaceBits_outside _ _ _ _
      (fun ⟨j, hj⟩ => hOff (.output j) hj.symm), selectBasis_off_layout L x z hOff]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => hOff (.candidate i j) hj.symm)


/-- Replacing the fallback input passes directly through an all-rejected
selection, without touching the unselected trial payloads or the markers. -/
theorem selectBasis_replace_fallback {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (v : Qubits k) :
    selectBasis L (Steane.replaceBits (outputWire L) x v) =
      Steane.replaceBits (outputWire L) (selectBasis L x) v := by
  let y := Steane.replaceBits (outputWire L) x v
  have hY (a : Wire r k) (ha : ∀ j, a ≠ .output j) : y (L a) = x (L a) :=
    replacement_off_tags L _ _ (fun _ => rfl) x v a ha
  have hOut (a : Wire r k) (ha : ∀ j, a ≠ .output j) :
      Steane.replaceBits (outputWire L) (selectBasis L x) v (L a) = selectBasis L x (L a) :=
    replacement_off_tags L _ _ (fun _ => rfl) _ v a ha
  have hRead : readAccepted L y = readAccepted L x :=
    readAccepted_replace_of_separate L _ x v (fun _ _ => separate L (by simp))
  have hYseen (j) : y (L (.seen j)) = false := (hY _ (fun _ => by simp)).trans (hSeen j)
  have hYselected (j) : y (L (.selected j)) = false := (hY _ (fun _ => by simp)).trans (hSelected j)
  have hYnone (j) : y (L (.accept j)) = false := (hY _ (fun _ => by simp)).trans (hNone j)
  change selectBasis L y = _
  funext z
  by_cases hz : ∃ a, L a = z
  · obtain ⟨a, rfl⟩ := hz
    cases a with
    | accept j =>
      rw [hOut _ (fun _ => by simp), selectBasis_accept, selectBasis_accept, hY _ (fun _ => by simp)]
    | seen j =>
      rw [hOut _ (fun _ => by simp), selectBasis_seen L y hYseen hYselected,
        selectBasis_seen L x hSeen hSelected, hRead]
    | selected j =>
      rw [hOut _ (fun _ => by simp), selectBasis_selected L y hYseen hYselected,
        selectBasis_selected L x hSeen hSelected, hRead]
    | candidate a j =>
      rw [hOut _ (fun _ => by simp), selectBasis_candidate_fallback L y hYseen hYselected hYnone,
        selectBasis_candidate_fallback L x hSeen hSelected hNone, hY _ (fun _ => by simp)]
    | output j =>
      rw [selectBasis_output_fallback L y hYseen hYselected hYnone]
      exact (Steane.replaceBits_inside _ x v j).trans (Steane.replaceBits_inside _ (selectBasis L x) v j).symm
  · have hOff (a : Wire r k) : z ≠ L a := fun e => hz ⟨a, e.symm⟩
    have hNotOutput : ¬∃ j, outputWire L j = z := fun ⟨j, hj⟩ => hOff (.output j) hj.symm
    rw [selectBasis_off_layout L y z hOff, Steane.replaceBits_outside _ _ _ _ hNotOutput,
      selectBasis_off_layout L x z hOff]
    exact Steane.replaceBits_outside _ _ _ _ hNotOutput

private theorem circuit_payload_action {n r k : ℕ} (L : Layout n r k) (source : Fin k ↪ Fin n)
    (ψ : QState n) (x : Qubits n) (c : Layered k)
    (hRead : selectBasis L x ∘ outputWire L = x ∘ source)
    (hReplace : ∀ v, selectBasis L (Steane.replaceBits source x v) =
      Steane.replaceBits (outputWire L) (selectBasis L x) v) :
    runLayered (Steane.embedCircuit (outputWire L) c) (runLayered (circuit L) ψ) (selectBasis L x) =
      runLayered (Steane.embedCircuit source c) ψ x := by
  rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply, hRead]
  have hFiber : (fun v => runLayered (circuit L) ψ
      (Steane.replaceBits (outputWire L) (selectBasis L x) v)) =
      fun v => ψ (Steane.replaceBits source x v) := by
    funext v
    rw [← hReplace v, circuit_apply]
  rw [hFiber]

/-- Any next-attempt circuit acts on the selected quantum payload, including
on coherent superpositions. -/
theorem circuit_payload_action_first {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (c : Layered k) :
    runLayered (Steane.embedCircuit (outputWire L) c) (runLayered (circuit L) ψ) (selectBasis L x) =
      runLayered (Steane.embedCircuit (candidateWire L i) c) ψ x :=
  circuit_payload_action L _ ψ x c (funext (selectBasis_output_first L x hSeen hSelected i hFirst))
    (selectBasis_replace_first L x hSeen hSelected i hFirst)

theorem circuit_payload_action_fallback {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (c : Layered k) :
    runLayered (Steane.embedCircuit (outputWire L) c) (runLayered (circuit L) ψ) (selectBasis L x) =
      runLayered (Steane.embedCircuit (outputWire L) c) ψ x :=
  circuit_payload_action L _ ψ x c (funext (selectBasis_output_fallback L x hSeen hSelected hNone))
    (selectBasis_replace_fallback L x hSeen hSelected hNone)

end QSampVerif.NativeFirstSuccess
