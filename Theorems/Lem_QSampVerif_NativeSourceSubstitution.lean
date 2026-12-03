import Theorems.Lem_QSampVerif_NativeMarkedOutcome

set_option autoImplicit false

namespace QSampVerif.NativeSourceSubstitution

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

inductive Wire where
  | keep | belowBudget | marked | emptyFamily | eligible | chosen | active | missing
  deriving DecidableEq

abbrev Layout (n : ℕ) := Wire ↪ Fin n

private def flipWhen {n : ℕ} (a b t : Fin n) (wanted : Bool) (x : Qubits n) : Qubits n :=
  Function.update x t (xor (x t) (x a && (x b == wanted)))

private def word {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (wanted : Bool) : List (Instr n) :=
  if wanted then toffoli a b t hab hat hbt else [.x b] ++ toffoli a b t hab hat hbt ++ [.x b]

private theorem layer_append {n : ℕ} (a b : List (Instr n)) (ψ : QState n) :
    runLayer (a ++ b) ψ = runLayer b (runLayer a ψ) := List.foldl_append ..

private theorem word_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (wanted : Bool) (ψ : QState n) (x : Qubits n) :
    runLayer (word a b t hab hat hbt wanted) ψ x = ψ (flipWhen a b t wanted x) := by
  cases wanted
  · have hX (φ : QState n) (y : Qubits n) : runLayer [.x b] φ y = φ (Function.update y b (!y b)) := by
      change (Instr.x b).apply φ y = _
      cases h : y b <;> simp [Instr.apply, apply1, xMat, h]
    simp only [word, Bool.false_eq_true, if_false, layer_append, hX, run_toffoli, Function.update_of_ne hab,
      Function.update_of_ne hbt.symm, Function.update_of_ne hbt, Function.update_self, Bool.not_not]
    apply congrArg ψ
    funext j
    by_cases hb : j = b
    · subst j
      simp [flipWhen, Function.update_of_ne hbt]
    · by_cases ht : j = t
      · subst j
        simp [flipWhen, Function.update_of_ne hbt.symm]
      · simp [flipWhen, Function.update_of_ne hb, Function.update_of_ne ht]
  · cases h : x b <;> simp [word, run_toffoli, flipWhen, h]

private theorem word_basis {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (wanted : Bool) (x : Qubits n) :
    runLayer (word a b t hab hat hbt wanted) (basisAmplitudes x) = basisAmplitudes (flipWhen a b t wanted x) := by
  let f := flipWhen a b t wanted
  have hInv (y : Qubits n) : f (f y) = y := by
    simp only [f, flipWhen, Function.update_self, Function.update_of_ne hat, Function.update_of_ne hbt,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Function.update_idem, Function.update_eq_self]
  funext y
  rw [word_run]
  change (if f y = x then (1 : ℂ) else 0) = if y = f x then 1 else 0
  have hf : f y = x ↔ y = f x :=
    ⟨fun h => (hInv y).symm.trans (congrArg f h), fun h => (congrArg f h).trans (hInv x)⟩
  simp only [hf]

private theorem separate {n : ℕ} (L : Layout n) {i j : Wire} (h : i ≠ j) : L i ≠ L j :=
  fun e => h (L.injective e)

private def substitutionWord {n : ℕ} (L : Layout n) : List (Instr n) :=
  word (L .keep) (L .belowBudget) (L .eligible) (separate L (by decide)) (separate L (by decide))
    (separate L (by decide)) true ++
  word (L .eligible) (L .marked) (L .chosen) (separate L (by decide)) (separate L (by decide))
    (separate L (by decide)) true ++
  word (L .chosen) (L .emptyFamily) (L .active) (separate L (by decide)) (separate L (by decide))
    (separate L (by decide)) false ++
  word (L .chosen) (L .emptyFamily) (L .missing) (separate L (by decide)) (separate L (by decide))
    (separate L (by decide)) true

/-- Test/keep, the cutoff on marks, and family availability select the
physical G/B circuit or the empty-family abort. -/
def circuit {n : ℕ} (L : Layout n) : Layered n := singletonLayers [substitutionWord L]

def resultBasis {n : ℕ} (L : Layout n) (x : Qubits n) : Qubits n :=
  let a := flipWhen (L .keep) (L .belowBudget) (L .eligible) true x
  let b := flipWhen (L .eligible) (L .marked) (L .chosen) true a
  let c := flipWhen (L .chosen) (L .emptyFamily) (L .active) false b
  flipWhen (L .chosen) (L .emptyFamily) (L .missing) true c

theorem circuit_basis {n : ℕ} (L : Layout n) (x : Qubits n) :
    runLayered (circuit L) (basisAmplitudes x) = basisAmplitudes (resultBasis L x) := by
  have hFlat : runLayered [substitutionWord L] (basisAmplitudes x) =
      runLayer (substitutionWord L) (basisAmplitudes x) := by simp only [runLayered, List.foldl_cons, List.foldl_nil]
  rw [circuit, singletonLayers_run, hFlat]
  simp only [substitutionWord, layer_append]
  rw [word_basis, word_basis, word_basis, word_basis]
  rfl

theorem circuit_valid {n : ℕ} (L : Layout n) : ∀ l ∈ circuit L, LayerOk l := singletonLayers_layerOk _

theorem circuit_numInstr {n : ℕ} (L : Layout n) : numInstr (circuit L) = 150 := by
  rw [circuit, singletonLayers_numInstr]
  simp [numInstr, substitutionWord, word, toffoli_length]

theorem resultBasis_read {n : ℕ} (L : Layout n) (x : Qubits n)
    (hEligible : x (L .eligible) = false) (hChosen : x (L .chosen) = false)
    (hActive : x (L .active) = false) (hMissing : x (L .missing) = false) :
    let selected := (x (L .keep) && x (L .belowBudget)) && x (L .marked)
    (resultBasis L x) (L .active) = (selected && !x (L .emptyFamily)) ∧
      (resultBasis L x) (L .missing) = (selected && x (L .emptyFamily)) := by
  have off (i j : Wire) (h : i ≠ j) (y : Qubits n) (b : Bool) :
      Function.update y (L j) b (L i) = y (L i) := Function.update_of_ne (separate L h) b y
  have equalTrue (b : Bool) : (b == true) = b := by cases b <;> rfl
  have equalFalse (b : Bool) : (b == false) = !b := by cases b <;> rfl
  simp only [resultBasis, flipWhen, Function.update_self,
    off .active .missing (by decide), off .active .chosen (by decide), off .active .eligible (by decide),
    off .chosen .active (by decide), off .chosen .eligible (by decide),
    off .emptyFamily .active (by decide), off .emptyFamily .chosen (by decide), off .emptyFamily .eligible (by decide),
    off .missing .active (by decide), off .missing .chosen (by decide), off .missing .eligible (by decide),
    off .marked .eligible (by decide), hEligible, hChosen, hActive, hMissing, Bool.false_xor, equalTrue, equalFalse, and_self]

theorem resultBasis_off_output {n : ℕ} (L : Layout n) (x : Qubits n) (j : Fin n)
    (ha : j ≠ L .eligible) (hb : j ≠ L .chosen) (hc : j ≠ L .active) (hd : j ≠ L .missing) :
    resultBasis L x j = x j := by
  simp only [resultBasis, flipWhen, Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
    Function.update_of_ne hd]

theorem resultBasis_active_missing {n : ℕ} {F : Type*} (L : Layout n) (x : Qubits n)
    (prior budget : ℕ) (marked : Bool) (family : Option F)
    (testKeep : Bool)
    (hKeep : x (L .keep) = testKeep) (hBelow : x (L .belowBudget) = decide (prior < budget))
    (hMark : x (L .marked) = marked) (hEmpty : x (L .emptyFamily) = family.isNone)
    (hEligible : x (L .eligible) = false) (hChosen : x (L .chosen) = false)
    (hActive : x (L .active) = false) (hMissing : x (L .missing) = false) :
    let selected := if testKeep then sourceSubstitution prior budget marked family else .real
    (resultBasis L x) (L .active) = (match selected with | .paired _ => true | _ => false) ∧
      (resultBasis L x) (L .missing) = (match selected with | .abort => true | _ => false) := by
  obtain ⟨hA, hM⟩ := resultBasis_read L x hEligible hChosen hActive hMissing
  rw [hKeep, hBelow, hMark, hEmpty] at hA hM
  dsimp only
  rw [hA, hM]
  cases testKeep <;> cases marked <;> cases family <;>
    by_cases h : prior < budget <;> simp [sourceSubstitution, h]

end QSampVerif.NativeSourceSubstitution
