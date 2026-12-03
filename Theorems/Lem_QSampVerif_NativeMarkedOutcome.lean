import Theorems.Lem_QSampVerif_NativeControlledGates
import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis
import Theorems.Lem_QSampVerif_ProverNormalization
import Theorems.Lem_QSampVerif_SourceMarkedCounterStep

set_option autoImplicit false

namespace QSampVerif.NativeMarkedOutcome

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

/-- Immutable input bits and the four fresh outputs of the marked-call
counter update. The missing bit denotes an active empty family. -/
inductive Wire where
  | active | good | expectedBad | missing | priorAbort | failure | wrong | abortNow | abortNext
  deriving DecidableEq

abbrev Layout (n : ℕ) := Wire ↪ Fin n

private theorem separate {n : ℕ} (L : Layout n) {a b : Wire} (h : a ≠ b) : L a ≠ L b :=
  fun e => h (L.injective e)

private theorem append_run {n : ℕ} (u v : List (Instr n)) (ψ : QState n) :
    runLayer (u ++ v) ψ = runLayer v (runLayer u ψ) := List.foldl_append ..

private def toggle {n : ℕ} (target : Fin n) (enabled : Qubits n → Bool) (x : Qubits n) : Qubits n :=
  Function.update x target (xor (x target) (enabled x))

private theorem toggle_inv {n : ℕ} (target : Fin n) (enabled : Qubits n → Bool)
    (hEnabled : ∀ x b, enabled (Function.update x target b) = enabled x) : Function.Involutive (toggle target enabled) := by
  intro x
  unfold toggle
  rw [Function.update_self, hEnabled, Function.update_idem, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false, Function.update_eq_self]

private theorem basis_of_toggle {n : ℕ} (word : List (Instr n)) (target : Fin n) (enabled : Qubits n → Bool)
    (hEnabled : ∀ x b, enabled (Function.update x target b) = enabled x)
    (hRun : ∀ ψ x, runLayer word ψ x = ψ (toggle target enabled x))
    (x : Qubits n) : runLayer word (basisAmplitudes x) = basisAmplitudes (toggle target enabled x) := by
  let T := toggle target enabled
  have hInv := toggle_inv target enabled hEnabled
  funext y
  have hEq : T y = x ↔ y = T x :=
    ⟨fun h => (hInv y).symm.trans (congrArg T h), fun h => (congrArg T h).trans (hInv x)⟩
  rw [hRun]
  change (if T y = x then (1 : ℂ) else 0) = (if y = T x then 1 else 0)
  simp only [hEq]

private def negativeAnd {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : List (Instr n) :=
  [.x b] ++ toffoli a b t hab hat hbt ++ [.x b]

private theorem negativeAnd_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (negativeAnd a b t hab hat hbt) ψ x = ψ (toggle t (fun y => y a && !(y b)) x) := by
  have xRun (φ : QState n) (y : Qubits n) :
      runLayer [.x b] φ y = φ (Function.update y b (!y b)) := by
    change (Instr.x b).apply φ y = _
    cases h : y b <;> simp [Instr.apply, apply1, xMat, h]
  simp only [negativeAnd, append_run, xRun, run_toffoli, Function.update_of_ne hab,
    Function.update_of_ne hbt.symm, Function.update_of_ne hbt, Function.update_self, Bool.not_not]
  apply congrArg ψ
  funext j
  by_cases hb : j = b
  · subst j
    simp [toggle, Function.update_of_ne hbt]
  · by_cases ht : j = t
    · subst j
      simp [toggle, Function.update_of_ne hbt.symm]
    · simp [toggle, Function.update_of_ne hb, Function.update_of_ne ht]

private def xorOr {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : List (Instr n) :=
  [.cnot a t hat] ++ [.cnot b t hbt] ++ toffoli a b t hab hat hbt

private theorem xorOr_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (xorOr a b t hab hat hbt) ψ x = ψ (toggle t (fun y => y a || y b) x) := by
  have hCnot (u : Fin n) (h : u ≠ t) (φ : QState n) (y : Qubits n) :
      runLayer [.cnot u t h] φ y = φ (Function.update y t (xor (y t) (y u))) := rfl
  simp only [xorOr, append_run, hCnot, run_toffoli, Function.update_of_ne hat,
    Function.update_of_ne hbt, Function.update_self, Function.update_idem, toggle]
  congr 1
  cases x a <;> cases x b <;> cases x t <;> rfl

private theorem negativeAnd_basis {n : ℕ} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Qubits n) :
    runLayer (negativeAnd a b t hab hat hbt) (basisAmplitudes x) =
      basisAmplitudes (toggle t (fun y => y a && !(y b)) x) := by
  apply basis_of_toggle
  · intro y d
    simp only [Function.update_of_ne hat, Function.update_of_ne hbt]
  · exact negativeAnd_run a b t hab hat hbt

private def compareAnd {n : ℕ} (a b c t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hcb : c ≠ b) : List (Instr n) :=
  [.cnot c b hcb] ++ negativeAnd a b t hab hat hbt ++ [.cnot c b hcb]

private theorem compareAnd_run {n : ℕ} (a b c t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hcb : c ≠ b) (hct : c ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (compareAnd a b c t hab hat hbt hcb) ψ x =
      ψ (toggle t (fun y => y a && (y b == y c)) x) := by
  let T := toggle b (fun y : Qubits n => y c)
  let R := toggle t (fun y : Qubits n => y a && !(y b))
  have hCnot (η : QState n) (y : Qubits n) : runLayer [.cnot c b hcb] η y = η (T y) := rfl
  rw [compareAnd, append_run, append_run, hCnot, negativeAnd_run, hCnot]
  change ψ (T (R (T x))) = ψ (toggle t (fun y => y a && (y b == y c)) x)
  apply congrArg ψ
  funext j
  by_cases hb : j = b
  · subst j
    simp only [T, R, toggle, Function.update_self, Function.update_of_ne hbt,
      Function.update_of_ne hct, Function.update_of_ne hcb]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · by_cases ht : j = t
    · subst j
      simp only [T, R, toggle, Function.update_self, Function.update_of_ne hbt.symm, Function.update_of_ne hab]
      cases x b <;> cases x c <;> rfl
    · simp only [T, R, toggle, Function.update_of_ne hb, Function.update_of_ne ht]

private theorem compareAnd_basis {n : ℕ} (a b c t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hcb : c ≠ b) (hct : c ≠ t) (x : Qubits n) :
    runLayer (compareAnd a b c t hab hat hbt hcb) (basisAmplitudes x) =
      basisAmplitudes (toggle t (fun y => y a && (y b == y c)) x) := by
  apply basis_of_toggle
  · intro y d
    simp only [Function.update_of_ne hat, Function.update_of_ne hbt, Function.update_of_ne hct]
  · exact compareAnd_run a b c t hab hat hbt hcb hct

private theorem or_basis {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Qubits n) :
    runLayer (xorOr a b t hab hat hbt) (basisAmplitudes x) =
      basisAmplitudes (toggle t (fun y => y a || y b) x) := by
  apply basis_of_toggle
  · intro y d
    simp only [Function.update_of_ne hat, Function.update_of_ne hbt]
  · exact xorOr_run a b t hab hat hbt

private def outcomeWord {n : ℕ} (L : Layout n) : List (Instr n) :=
  negativeAnd (L .active) (L .good) (L .failure)
    (separate L (by decide)) (separate L (by decide)) (separate L (by decide)) ++
  compareAnd (L .active) (L .good) (L .expectedBad) (L .wrong)
    (separate L (by decide)) (separate L (by decide)) (separate L (by decide)) (separate L (by decide)) ++
  xorOr (L .wrong) (L .missing) (L .abortNow)
    (separate L (by decide)) (separate L (by decide)) (separate L (by decide)) ++
  xorOr (L .priorAbort) (L .abortNow) (L .abortNext)
    (separate L (by decide)) (separate L (by decide)) (separate L (by decide))

/-- Record a counted failure and the next absorbing abort bit. -/
def circuit {n : ℕ} (L : Layout n) : Layered n := singletonLayers [outcomeWord L]

def resultBasis {n : ℕ} (L : Layout n) (x : Qubits n) : Qubits n :=
  let y := toggle (L .failure) (fun z => z (L .active) && !(z (L .good))) x
  let z := toggle (L .wrong) (fun q => q (L .active) && (q (L .good) == q (L .expectedBad))) y
  let w := toggle (L .abortNow) (fun q => q (L .wrong) || q (L .missing)) z
  toggle (L .abortNext) (fun q => q (L .priorAbort) || q (L .abortNow)) w

theorem circuit_basis {n : ℕ} (L : Layout n) (x : Qubits n) :
    runLayered (circuit L) (basisAmplitudes x) = basisAmplitudes (resultBasis L x) := by
  have hFlat : runLayered [outcomeWord L] (basisAmplitudes x) =
      runLayer (outcomeWord L) (basisAmplitudes x) := by simp only [runLayered, List.foldl_cons, List.foldl_nil]
  rw [circuit, singletonLayers_run, hFlat]
  simp only [outcomeWord, append_run]
  rw [negativeAnd_basis, compareAnd_basis _ _ _ _ _ _ _ _
    (separate L (show Wire.expectedBad ≠ Wire.wrong by decide)), or_basis, or_basis]
  rfl

/-- Appending the reversible report computation to an arbitrary coherent
branch records the derived bits without changing its amplitude. -/
theorem circuit_apply {n : ℕ} (L : Layout n) (ψ : QState n) (x : Qubits n) :
    runLayered (circuit L) ψ (resultBasis L x) = ψ x := by
  let f := toggle (L .failure) (fun y => y (L .active) && !(y (L .good)))
  let g := toggle (L .wrong) (fun y => y (L .active) && (y (L .good) == y (L .expectedBad)))
  let h := toggle (L .abortNow) (fun y => y (L .wrong) || y (L .missing))
  let k := toggle (L .abortNext) (fun y => y (L .priorAbort) || y (L .abortNow))
  have hNone (a b : Wire) (h : a ≠ b) (y : Qubits n) (bit : Bool) :
      Function.update y (L b) bit (L a) = y (L a) :=
    Function.update_of_ne (separate L h) bit y
  have hF : Function.Involutive f := toggle_inv _ _ (fun y b => by
    rw [hNone .active .failure (by decide), hNone .good .failure (by decide)])
  have hG : Function.Involutive g := toggle_inv _ _ (fun y b => by
    rw [hNone .active .wrong (by decide), hNone .good .wrong (by decide), hNone .expectedBad .wrong (by decide)])
  have hH : Function.Involutive h := toggle_inv _ _ (fun y b => by
    rw [hNone .wrong .abortNow (by decide), hNone .missing .abortNow (by decide)])
  have hK : Function.Involutive k := toggle_inv _ _ (fun y b => by
    rw [hNone .priorAbort .abortNext (by decide), hNone .abortNow .abortNext (by decide)])
  have hFlat : runLayered [outcomeWord L] ψ = runLayer (outcomeWord L) ψ := by
    simp only [runLayered, List.foldl_cons, List.foldl_nil]
  rw [circuit, singletonLayers_run, hFlat]
  simp only [outcomeWord, append_run]
  rw [xorOr_run, xorOr_run, compareAnd_run _ _ _ _ _ _ _ _
    (separate L (show Wire.expectedBad ≠ Wire.wrong by decide)), negativeAnd_run]
  change ψ (f (g (h (k (k (h (g (f x)))))))) = ψ x
  rw [hK, hH, hG, hF]

theorem circuit_valid {n : ℕ} (L : Layout n) : ∀ l ∈ circuit L, LayerOk l :=
  singletonLayers_layerOk _

theorem resultBasis_read {n : ℕ} (L : Layout n) (x : Qubits n)
    (hFailure : x (L .failure) = false) (hWrong : x (L .wrong) = false)
    (hNow : x (L .abortNow) = false) (hNext : x (L .abortNext) = false) :
    let z := resultBasis L x
    z (L .failure) = (x (L .active) && !(x (L .good))) ∧
      z (L .abortNext) = (x (L .priorAbort) || ((x (L .active) && (x (L .good) == x (L .expectedBad))) || x (L .missing))) := by
  have hSep (a b : Wire) (h : a ≠ b) : L a ≠ L b := separate L h
  simp only [resultBasis, toggle]
  constructor
  · rw [Function.update_of_ne (hSep .failure .abortNext (by decide)),
      Function.update_of_ne (hSep .failure .abortNow (by decide)),
      Function.update_of_ne (hSep .failure .wrong (by decide)), Function.update_self, hFailure, Bool.false_xor]
  · rw [Function.update_self]
    have hErase (a b : Wire) (h : a ≠ b) (w : Qubits n) (d : Bool) :
        Function.update w (L b) d (L a) = w (L a) := Function.update_of_ne (hSep a b h) d w
    simp only [hErase .abortNext .abortNow (by decide), hErase .abortNext .wrong (by decide),
      hErase .abortNext .failure (by decide), hErase .priorAbort .abortNow (by decide),
      hErase .priorAbort .wrong (by decide), hErase .priorAbort .failure (by decide),
      hErase .abortNow .wrong (by decide), hErase .abortNow .failure (by decide),
      hErase .wrong .failure (by decide), hErase .active .failure (by decide),
      hErase .good .failure (by decide), hErase .expectedBad .failure (by decide), hErase .missing .wrong (by decide),
      hErase .missing .failure (by decide), Function.update_self, hNext, hNow, hWrong, Bool.false_xor]


theorem circuit_numInstr {n : ℕ} (L : Layout n) : numInstr (circuit L) = 158 := by
  rw [circuit, singletonLayers_numInstr]
  simp [numInstr, outcomeWord, negativeAnd, compareAnd, xorOr, toffoli_length]

theorem resultBasis_off_record {n : ℕ} (L : Layout n) (x : Qubits n) (j : Fin n)
    (hFailure : j ≠ L .failure) (hWrong : j ≠ L .wrong)
    (hNow : j ≠ L .abortNow) (hNext : j ≠ L .abortNext) :
    resultBasis L x j = x j := by
  simp only [resultBasis, toggle, Function.update_of_ne hFailure, Function.update_of_ne hWrong,
    Function.update_of_ne hNow, Function.update_of_ne hNext]

theorem resultBasis_agree {n : ℕ} (L : Layout n) (x y : Qubits n)
    (h : ∀ w, x (L w) = y (L w)) : ∀ w, resultBasis L x (L w) = resultBasis L y (L w) := by
  have preserve {u v : Qubits n} (huv : ∀ w, u (L w) = v (L w))
      (w : Wire) (f : Qubits n → Bool) (hf : f u = f v) :
      ∀ j, toggle (L w) f u (L j) = toggle (L w) f v (L j) := by
    intro j
    by_cases hej : L j = L w
    · rw [hej]
      simp only [toggle, Function.update_self, huv w, hf]
    · simp only [toggle, Function.update_of_ne hej, huv j]
  have hFailure := preserve h .failure (fun z => z (L .active) && !(z (L .good)))
    (by rw [h .active, h .good])
  have hWrong := preserve hFailure .wrong (fun z => z (L .active) && (z (L .good) == z (L .expectedBad)))
    (by rw [hFailure .active, hFailure .good, hFailure .expectedBad])
  have hNow := preserve hWrong .abortNow (fun z => z (L .wrong) || z (L .missing))
    (by rw [hWrong .wrong, hWrong .missing])
  exact preserve hNow .abortNext (fun z => z (L .priorAbort) || z (L .abortNow))
    (by rw [hNow .priorAbort, hNow .abortNow])

theorem resultBasis_surjective {n : ℕ} (L : Layout n) : Function.Surjective (resultBasis L) := by
  have hRead (x : Qubits n) (a b : Wire) (h : a ≠ b) (z : Bool) :
      Function.update x (L b) z (L a) = x (L a) :=
    Function.update_of_ne (separate L h) z x
  exact (toggle_inv (L .abortNext) (fun x => x (L .priorAbort) || x (L .abortNow)) (by
    intro x z
    rw [hRead x .priorAbort .abortNext (by decide), hRead x .abortNow .abortNext (by decide)])).surjective.comp
    ((toggle_inv (L .abortNow) (fun x => x (L .wrong) || x (L .missing)) (by
      intro x z
      rw [hRead x .wrong .abortNow (by decide), hRead x .missing .abortNow (by decide)])).surjective.comp
      ((toggle_inv (L .wrong) (fun x => x (L .active) && (x (L .good) == x (L .expectedBad))) (by
        intro x z
        rw [hRead x .active .wrong (by decide), hRead x .good .wrong (by decide),
          hRead x .expectedBad .wrong (by decide)])).surjective.comp
        (toggle_inv (L .failure) (fun x => x (L .active) && !(x (L .good))) (by
          intro x z
          rw [hRead x .active .failure (by decide), hRead x .good .failure (by decide)])).surjective))

/-- The two relevant native output bits implement exactly the mathematical
counter update on a kept report from the stopped source instrument. -/
theorem resultBasis_counter {n K d m : ℕ} {F : Type*} (L : Layout m) (x : Qubits m)
    (old : SourceCounters n K d) (marked bad expectedBad : Bool) (family : Option F)
    (hGood : x (L .good) = !bad) (hChosen : x (L .expectedBad) = expectedBad)
    (hAbort : x (L .priorAbort) = old.aborted)
    (hActive : x (L .active) = (match sourceSubstitution old.marks.val d marked family with
      | .paired _ => true
      | _ => false))
    (hMissing : x (L .missing) = (match sourceSubstitution old.marks.val d marked family with
      | .abort => true
      | _ => false))
    (hFailure : x (L .failure) = false) (hWrong : x (L .wrong) = false)
    (hNow : x (L .abortNow) = false) (hNext : x (L .abortNext) = false) :
    let report : SourceMarkedReport F := .keep marked family bad expectedBad
    (resultBasis L x) (L .failure) = report.countedFailure old ∧
      (resultBasis L x) (L .abortNext) = (report.advance old).aborted := by
  obtain ⟨hF, hA⟩ := resultBasis_read L x hFailure hWrong hNow hNext
  rw [hGood, hActive, Bool.not_not] at hF
  rw [hGood, hChosen, hAbort, hActive, hMissing] at hA
  dsimp only
  rw [hF, hA]
  have hWrongSide : ((!bad) == expectedBad) = (bad != expectedBad) := by
    cases bad <;> cases expectedBad <;> rfl
  cases hCase : sourceSubstitution old.marks.val d marked family <;>
    simp [SourceMarkedReport.countedFailure, SourceMarkedReport.advance, SourceMarkedReport.newAbort, hCase, hWrongSide]

end QSampVerif.NativeMarkedOutcome
