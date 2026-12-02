import Definitions.Def_QSampVerif_tup
import Definitions.Def_QAlgorithms_Defs_Complexity

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

abbrev Axis := Fin 5

def X : Axis := 0
def Y : Axis := 1
def Z : Axis := 2
def F : Axis := 3
def G : Axis := 4

/-- Uniform and mixed measurement questions have separate labels, including the
case where a mixed string happens to be constant. -/
inductive Basis (n : ℕ) where
  | pure (axis : Axis)
  | mixed (axes : Fin n → Axis)
  deriving DecidableEq

abbrev ParityLabel (n : ℕ) := Basis n × Qubits n

/-- The small observables that can enter a magic-square instance. The auxiliary
conjugation observables include the input label on which their definition depends. -/
inductive Small (n : ℕ) where
  | parity (label : ParityLabel n)
  | conjugate (a b : ParityLabel n)
  | productX (r : ParityLabel n)
  | auxiliaryX
  | auxiliaryZ
  deriving DecidableEq

inductive Observable (n : ℕ) where
  | small (q : Small n)
  | magic (a b : Small n) (row column : Fin 3)
  deriving DecidableEq

inductive Question (n : ℕ) where
  | basis (q : Basis n)
  | small (q : Observable n)
  | joint (qs : List (Observable n))
  | bell (shifted : Bool)
  deriving DecidableEq

def bellCount (n : ℕ) (shifted : Bool) : ℕ := (n - shifted.toNat) / 2

def Question.answerBits {n : ℕ} : Question n → ℕ
  | .basis _ => n
  | .small _ => 1
  | .joint qs => qs.length
  | .bell shifted => 2 * bellCount n shifted

private def basisCode {n : ℕ} : Basis n → Str
  | .pure w => tup [[false], unary w.val]
  | .mixed w => tup [[true], tup (List.ofFn fun i => unary (w i).val)]

private def parityCode {n : ℕ} (q : ParityLabel n) : Str :=
  tup [basisCode q.1, List.ofFn q.2]

private def smallCode {n : ℕ} : Small n → Str
  | .parity q => tup [unary 0, parityCode q]
  | .conjugate a b => tup [unary 1, parityCode a, parityCode b]
  | .productX r => tup [unary 2, parityCode r]
  | .auxiliaryX => tup [unary 3]
  | .auxiliaryZ => tup [unary 4]

private def observableCode {n : ℕ} : Observable n → Str
  | .small q => tup [[false], smallCode q]
  | .magic a b r c => tup [[true], smallCode a, smallCode b, unary r.val, unary c.val]

/-- The public encoding contains only the measurement question itself. -/
def Question.code {n : ℕ} : Question n → Str
  | .basis q => tup [unary 0, basisCode q]
  | .small q => tup [unary 1, observableCode q]
  | .joint qs => tup [unary 2, tup (qs.map observableCode)]
  | .bell shifted => tup [unary 3, [shifted]]

/-- A sampled game instance retains its predicate privately. The response
circuits each receive only their own encoded measurement question. -/
structure Trial (n : ℕ) where
  first : Question n
  second : Question n
  check : Str → Str → Bool

def Trial.accepts {n : ℕ} (t : Trial n) (a b : Str) : Bool :=
  decide (a.length = t.first.answerBits ∧ b.length = t.second.answerBits) && t.check a b

private def bit (a : Str) (i : ℕ) : Bool := a.getD i false

private def bits {n : ℕ} (a : Str) : Qubits n := fun i => bit a i.val

/-- Protocol 1. Sampling a base question pair and taking one marginal produces
the exact consistency wrapper when both choice coins are independently fair. -/
def wrapConsistency {n : ℕ} (t : Trial n) (consistency takeSecond : Bool) : Trial n :=
  if consistency then
    let q := if takeSecond then t.second else t.first
    ⟨q, q, fun a b => a == b⟩
  else t

theorem wrapConsistency_check {n : ℕ} (t : Trial n) (takeSecond : Bool) (a b : Str) :
    (wrapConsistency t true takeSecond).accepts a b =
      (decide (a.length = (if takeSecond then t.second else t.first).answerBits ∧
        b.length = (if takeSecond then t.second else t.first).answerBits) && (a == b)) := rfl

/-- Protocol 2. The common pair is asked on the first side, and the second
measurement checks the selected one of its two report bits. -/
def commutation {n : ℕ} (a b : Small n) (takeSecond : Bool) : Trial n :=
  ⟨.joint [.small a, .small b], .small (.small (if takeSecond then b else a)),
    fun u v => bit u takeSecond.toNat == bit v 0⟩

private def cell {n : ℕ} (a b : Small n) (r c : Fin 3) : Observable n :=
  if r = 0 ∧ c = 1 then .small a else
  if r = 1 ∧ c = 0 then .small b else .magic a b r c

/-- Protocol 3. The seven additional cell labels are specific to the pair of
input observables. Only the last column has odd total parity. -/
def anticommutation {n : ℕ} (a b : Small n) (r c : Fin 3) (useColumn : Bool) : Trial n :=
  let line := List.ofFn fun j : Fin 3 => if useColumn then cell a b j c else cell a b r j
  let inspect := if useColumn then r.val else c.val
  ⟨.joint line, .small (cell a b r c),
    fun u v =>
      (bit u inspect == bit v 0) &&
        (xor (xor (bit u 0) (bit u 1)) (bit u 2) == (useColumn && (c == 2)))⟩

private def PAR {n : ℕ} (q : Basis n) (a : Qubits n) : Small n := .parity (q, a)

/-- Protocol 5. Compare the reported bits exactly on the subset of the mixed
basis at which the two questions agree. -/
def mixedBasis {n : ℕ} (w : Axis) (ww : Fin n → Axis) : Trial n :=
  ⟨.basis (.pure w), .basis (.mixed ww),
    fun a b => decide (∀ i : Fin n, ww i = w → bit a i.val = bit b i.val)⟩

theorem mixedBasis_check {n : ℕ} (w : Axis) (ww : Fin n → Axis) (a b : Str) :
    (mixedBasis w ww).accepts a b = true ↔
      a.length = n ∧ b.length = n ∧ ∀ i : Fin n, ww i = w → bit a i.val = bit b i.val := by
  simp only [mixedBasis, Trial.accepts, Question.answerBits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hBits⟩
    have hLength : a.length = n ∧ b.length = n := of_decide_eq_true h
    exact ⟨hLength.1, hLength.2, hBits⟩
  · rintro ⟨ha, hb, hBits⟩
    exact ⟨decide_eq_true ⟨ha, hb⟩, hBits⟩

/-- Protocol 6. Compare the small answer with the parity of the full report. -/
def smallLarge {n : ℕ} (w : Basis n) (mask : Qubits n) : Trial n :=
  ⟨.small (.small (PAR w mask)), .basis w, fun a b => bit a 0 == dotBits (bits b) mask⟩

/-- Extend a uniformly sampled prefix by its parity, giving the even-weight mask
used by Protocol 8. -/
def evenMask {n : ℕ} (seed : Qubits n) : Qubits (n + 1) :=
  Fin.snoc seed (dotBits seed seed)

/-- Protocol 8. The second question either checks the product relation
including its Hamming-weight sign, or checks a single reported parity. -/
def productRelation {n : ℕ} (z x y : Axis) (mask : Qubits n) (checkSingle takeSecond : Bool) : Trial n :=
  let first := Question.joint [.small (PAR (.pure z) mask), .small (PAR (.pure x) mask)]
  if checkSingle then
    ⟨first, .basis (.pure (if takeSecond then x else z)),
      fun a b => bit a takeSecond.toNat == dotBits (bits b) mask⟩
  else
    ⟨first, .basis (.pure y), fun a b =>
      xor (dotBits (bits b) mask) ((hammingWeight mask / 2) % 2 == 1) == xor (bit a 0) (bit a 1)⟩

def bellRows (n : ℕ) (shifted : Bool) (i : Fin (bellCount n shifted)) : Fin n × Fin n := by
  have hi := i.isLt
  simp only [bellCount] at hi
  have hb : shifted.toNat ≤ 1 := by cases shifted <;> decide
  exact (⟨shifted.toNat + 2 * i.val, by omega⟩, ⟨shifted.toNat + 2 * i.val + 1, by omega⟩)

private def pairReport {n : ℕ} (shifted component : Bool) (i : Fin (bellCount n shifted)) (a : Str) : Bool :=
  bit a (component.toNat * bellCount n shifted + i.val)

private def pairParity {n : ℕ} (shifted : Bool) (i : Fin (bellCount n shifted)) (b : Str) : Bool :=
  let p := bellRows n shifted i
  xor (bit b p.1.val) (bit b p.2.val)

/-- Protocol 11 Item 2, with both brick-wall matchings in the original row order. -/
def bellBasis (n : ℕ) (shifted component : Bool) : Trial n :=
  ⟨.bell shifted, .basis (.pure (if component then Z else X)), fun a b =>
    decide (∀ i : Fin (bellCount n shifted), pairParity shifted i b = pairReport shifted component i a)⟩

def alternatingGF (n : ℕ) (i : Fin n) : Axis := if i.val % 2 = 0 then G else F

/-- Protocol 11 Item 3, including the conditional parity rejection. -/
def signConsistency (n : ℕ) (shifted mixed : Bool) : Trial n :=
  ⟨.bell shifted, .basis (if mixed then .mixed (alternatingGF n) else .pure G), fun a b =>
    decide (∀ i : Fin (bellCount n shifted), pairReport shifted true i a ≠ mixed →
      pairParity shifted i b ≠ xor (pairReport shifted false i a) (pairReport shifted true i a))⟩

/-- Protocol 11 Item 5. The unique imperfect-completeness item receives
the original questions without the consistency wrapper. -/
def chsh (n : ℕ) (x y : Bool) : Trial n :=
  ⟨.basis (.pure (if x then X else Y)), .basis (.pure (if y then G else F)), fun a b =>
    xor (bit a 0) (bit b 0) == (x && !y)⟩

def preparationQuestion (n : ℕ) (w : Fin n → Axis) : Question n := .basis (.mixed w)

theorem preparationQuestion_answerBits (n : ℕ) (w : Fin n → Axis) :
    (preparationQuestion n w).answerBits = n := rfl

end QSampVerif.HNTest
