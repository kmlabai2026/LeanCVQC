import Theorems.Lem_QSampVerif_BoundedStackPaddedCircuit
import Theorems.Lem_QSampVerif_NativeResponse

set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity

abbrev Template (n : ℕ) := List (Bool ⊕ Fin n)

def literal {n : ℕ} (w : Str) : Template n := w.map Sum.inl

def tapeBits (n : ℕ) : Template n := List.ofFn Sum.inr

def instantiate {n : ℕ} (a : Qubits n) (w : Template n) : Str :=
  w.map (Sum.elim id a)

def pad {n : ℕ} (w : Template n) : Template n := w.flatMap fun b => [Sum.inl true, b]

def tuple {n : ℕ} (w : List (Template n)) : Template n :=
  w.flatMap fun f => pad f ++ [Sum.inl false]

@[simp] theorem instantiate_literal {n : ℕ} (a : Qubits n) (w : Str) :
    instantiate a (literal w) = w := by simp [instantiate, literal, List.map_map, Function.comp_def]

@[simp] theorem instantiate_tapeBits {n : ℕ} (a : Qubits n) :
    instantiate a (tapeBits n) = List.ofFn a := by
  rw [instantiate, tapeBits, List.map_ofFn]
  rfl

@[simp] theorem instantiate_pad {n : ℕ} (a : Qubits n) (w : Template n) :
    instantiate a (pad w) = padEnc (instantiate a w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [instantiate, pad, padEnc, List.flatMap_cons, List.map_cons, List.cons_append]
    exact congrArg (fun tail => true :: Sum.elim id a b :: tail) ih

@[simp] theorem instantiate_tuple {n : ℕ} (a : Qubits n) (w : List (Template n)) :
    instantiate a (tuple w) = tup (w.map (instantiate a)) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    have h : instantiate a (pad f ++ [Sum.inl false]) = selfDelim (instantiate a f) := by
      simp only [instantiate, List.map_append, List.map_cons, List.map_nil]
      exact congrArg (· ++ [false]) (instantiate_pad a f)
    have hAppend (u v : Template n) : instantiate a (u ++ v) = instantiate a u ++ instantiate a v :=
      List.map_append
    change instantiate a ((pad f ++ [Sum.inl false]) ++ tuple w) =
      selfDelim (instantiate a f) ++ tup (w.map (instantiate a))
    rw [hAppend, h, ih]

def bit {n : ℕ} (w : Template n) (i : ℕ) : Bool ⊕ Fin n :=
  (pad w).getD i (.inl false)

theorem bit_instantiate {n : ℕ} (a : Qubits n) (w : Template n) (i : ℕ) :
    Sum.elim id a (bit w i) = ((padEnc (instantiate a w)).getD i false) := by
  rw [← instantiate_pad]
  unfold bit instantiate
  generalize pad w = l
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- An arbitrary mixed template of constants and private tape coordinates. -/
structure Layout (m tape slots : ℕ) where
  source : Fin tape ↪ Fin m
  destination : Fin slots ↪ Fin m
  disjoint : ∀ i j, source i ≠ destination j

private def gatherLayout {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) :
    NativeWireGather.Layout m tape slots where
  input := L.source
  output := L.destination
  disjoint := L.disjoint
  route := fun j => match bit w j.val with
    | .inl _ => none
    | .inr i => some i

private def trueWires {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) : List (Fin m) :=
  (List.finRange slots).filterMap fun j =>
    if bit w j.val = .inl true then some (L.destination j) else none

private theorem trueWires_eq {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) :
    trueWires L w = ((List.finRange slots).filter (fun j => decide (bit w j.val = .inl true))).map L.destination := by
  unfold trueWires
  generalize List.finRange slots = all
  induction all with
  | nil => rfl
  | cons j all ih =>
    by_cases h : bit w j.val = .inl true <;> simp [h, ih]

/-- Render the runtime input by CNOT gathering and fixed literal X gates. -/
def circuit {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) : Layered m :=
  NativeWireGather.circuit (gatherLayout L w) ++ singletonLayers [(trueWires L w).map Instr.x]

private theorem xorWord_basis {m : ℕ} (w : List (Fin m)) (hw : w.Nodup) (x : Qubits m) :
    runLayer (w.map Instr.x) (basisAmplitudes x) =
      basisAmplitudes (fun j => xor (x j) (decide (j ∈ w))) := by
  rw [xWord_run w hw]
  let flip (a : Qubits m) : Qubits m := fun j => xor (a j) (decide (j ∈ w))
  have hFlip (y : Qubits m) : flip (flip y) = y := by
    funext j
    change xor (xor (y j) (decide (j ∈ w))) (decide (j ∈ w)) = y j
    cases y j <;> cases decide (j ∈ w) <;> rfl
  funext y
  have he : flip y = x ↔ y = flip x :=
    ⟨fun h => by rw [← h, hFlip], fun h => by rw [h, hFlip]⟩
  change (if flip y = x then (1 : ℂ) else 0) = (if y = flip x then 1 else 0)
  simp only [he]

/-- On clean destinations the physical word writes the actual padded string,
and acts as the identity everywhere outside those destinations. -/
theorem circuit_basis {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape)
    (x : Qubits m) (hZero : ∀ j, x (L.destination j) = false) :
    runLayered (circuit L w) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits L.destination x
        (fun j => (padEnc (instantiate (x ∘ L.source) w)).getD j.val false)) := by
  let G := gatherLayout L w
  let c := trueWires L w
  have hc : c.Nodup := by
    rw [show c = _ from trueWires_eq L w]
    exact ((List.nodup_finRange slots).filter _).map L.destination.injective
  have hRun {d : ℕ} (u v : Layered d) (ψ : QState d) :
      runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append
  rw [circuit, hRun, NativeWireGather.run_basis, singletonLayers_run]
  change runLayer (c.map Instr.x) (basisAmplitudes (NativeWireGather.gatherBasis G x)) = _
  rw [xorWord_basis c hc]
  congr 1
  funext j
  by_cases h : j ∈ Set.range L.destination
  · obtain ⟨i, rfl⟩ := h
    have hw : (L.destination i ∈ c) ↔ bit w i.val = .inl true := by
      simp only [c, trueWires_eq, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk, he⟩
        exact (L.destination.injective he) ▸ hk
      · intro hi
        exact ⟨i, hi, rfl⟩
    rw [Steane.replaceBits_inside, ← bit_instantiate]
    change xor (NativeWireGather.gatherBasis G x (G.output i)) (decide (L.destination i ∈ c)) =
      Sum.elim id (x ∘ L.source) (bit w i.val)
    simp only [NativeWireGather.gatherBasis_output, show x (G.output i) = false from hZero i, Bool.false_xor, hw]
    cases hBit : bit w i.val with
    | inl b => cases b <;> simp [G, gatherLayout, hBit, NativeWireGather.gathered]
    | inr k => simp [G, gatherLayout, hBit, NativeWireGather.gathered]
  · have hNot : j ∉ c := by
      rw [show c = _ from trueWires_eq L w]
      rintro hj
      obtain ⟨i, _, he⟩ := List.mem_map.mp hj
      exact h ⟨i, he⟩
    rw [Steane.replaceBits_outside L.destination _ _ _ h,
      NativeWireGather.gatherBasis_outside G _ j h]
    simp [hNot]

theorem circuit_numInstr_le {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) :
    numInstr (circuit L w) ≤ 2 * slots := by
  have hA := NativeWireGather.circuit_numInstr_le (gatherLayout L w)
  have hB : (trueWires L w).length ≤ slots := by
    rw [trueWires_eq, List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hAppend {d : ℕ} (c e : Layered d) : numInstr (c ++ e) = numInstr c + numInstr e := by
    simp [numInstr]
  have hX : numInstr (singletonLayers [(trueWires L w).map Instr.x]) = (trueWires L w).length := by
    rw [singletonLayers_numInstr]
    simp [numInstr]
  rw [circuit, hAppend, hX]
  omega

theorem circuit_valid {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) :
    ∀ l ∈ circuit L w, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeWireGather.circuit_valid _ _ h
  · exact singletonLayers_layerOk _ _ h

end QSampVerif.NativeTapeTemplate
