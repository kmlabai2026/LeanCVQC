import Definitions.Def_QSampVerif_tup
import Definitions.Def_QAlgorithms_Defs_Complexity
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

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

def Question.jointSize {n : ℕ} : Question n → ℕ
  | .joint qs => qs.length
  | _ => 0

def basisCode {n : ℕ} : Basis n → Str
  | .pure w => tup [[false], unary w.val]
  | .mixed w => tup [[true], tup (List.ofFn fun i => unary (w i).val)]

def parityCode {n : ℕ} (q : ParityLabel n) : Str :=
  tup [basisCode q.1, List.ofFn q.2]

def smallCode {n : ℕ} : Small n → Str
  | .parity q => tup [unary 0, parityCode q]
  | .conjugate a b => tup [unary 1, parityCode a, parityCode b]
  | .productX r => tup [unary 2, parityCode r]
  | .auxiliaryX => tup [unary 3]
  | .auxiliaryZ => tup [unary 4]

def observableCode {n : ℕ} : Observable n → Str
  | .small q => tup [[false], smallCode q]
  | .magic a b r c => tup [[true], smallCode a, smallCode b, unary r.val, unary c.val]

/-- The public encoding contains only the measurement question itself. -/
def Question.code {n : ℕ} : Question n → Str
  | .basis q => tup [unary 0, basisCode q]
  | .small q => tup [unary 1, observableCode q]
  | .joint qs => tup [unary 2, tup (qs.map observableCode)]
  | .bell shifted => tup [unary 3, [shifted]]

private theorem tuple_length (fields : List Str) :
    (tup fields).length = 2 * (fields.map List.length).sum + fields.length := by
  induction fields with
  | nil => rfl
  | cons h t ih =>
    change (selfDelim h ++ tup t).length = _
    simp only [List.length_append, selfDelim_length, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem tuple_length_le (fields : List Str) (size : ℕ)
    (h : ∀ field ∈ fields, List.length field ≤ size) :
    (tup fields).length ≤ (2 * size + 1) * fields.length := by
  induction fields with
  | nil => simp [tup]
  | cons a fields ih =>
    have ha := h a (by simp)
    have ht := ih fun f hm => h f (List.mem_cons_of_mem a hm)
    change (selfDelim a ++ tup fields).length ≤ _
    simp only [List.length_append, selfDelim_length, List.length_cons, Nat.mul_succ]
    omega

private theorem basisCode_length_le {n : ℕ} (q : Basis n) :
    (basisCode q).length ≤ 18 * n + 12 := by
  cases q with
  | pure w =>
    have hw := w.isLt
    simp only [basisCode, tuple_length, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, unary, List.length_replicate]
    omega
  | mixed w =>
    let axes := List.ofFn fun i => unary (w i).val
    have hAxes : (tup axes).length ≤ 9 * n := by
      have h := tuple_length_le axes 4 (by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        simpa [unary] using Nat.le_of_lt_succ (w i).isLt)
      simpa [axes] using h
    change (tup [[true], tup axes]).length ≤ _
    simp only [tuple_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil] at *
    omega

private theorem parityCode_length_le {n : ℕ} (q : ParityLabel n) :
    (parityCode q).length ≤ 38 * n + 26 := by
  have h := basisCode_length_le q.1
  simp only [parityCode, tuple_length, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_ofFn]
  omega

private def smallCodeBound (n : ℕ) : ℕ := 4 * (38 * n + 26) + 11

private theorem smallCode_length_le {n : ℕ} (q : Small n) :
    (smallCode q).length ≤ smallCodeBound n := by
  cases q <;>
    simp only [smallCode, smallCodeBound, tuple_length, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, List.length_replicate]
  all_goals try omega
  case parity p =>
    have h := parityCode_length_le p
    omega
  case conjugate a b =>
    have ha := parityCode_length_le a
    have hb := parityCode_length_le b
    omega
  case productX r =>
    have h := parityCode_length_le r
    omega

private def observableCodeBound (n : ℕ) : ℕ := 4 * smallCodeBound n + 15

private theorem observableCode_length_le {n : ℕ} (q : Observable n) :
    (observableCode q).length ≤ observableCodeBound n := by
  cases q <;>
    simp only [observableCode, observableCodeBound, tuple_length, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, List.length_replicate]
  case small q =>
    have h := smallCode_length_le q
    omega
  case magic a b r c =>
    have ha := smallCode_length_le a
    have hb := smallCode_length_le b
    have hr := r.isLt
    have hc := c.isLt
    omega

/-- One framing width for all questions in the public test. An outer
self-delimiting header makes the serialization independent of zero padding. -/
def Question.frameWidth (n : ℕ) : ℕ := 2 * (12 * observableCodeBound n + 12) + 1

theorem Question.code_fits {n : ℕ} (q : Question n)
    (h : ∀ qs, q = .joint qs → qs.length ≤ 3) :
    2 * q.code.length + 1 ≤ Question.frameWidth n := by
  cases q with
  | basis q =>
    have hq := basisCode_length_le q
    simp only [Question.code, Question.frameWidth, observableCodeBound, smallCodeBound, tuple_length,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      unary, List.length_replicate]
    omega

  | small q =>
    have hq := observableCode_length_le q
    simp only [Question.code, Question.frameWidth, tuple_length, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, List.length_replicate]
    omega
  | joint qs =>
    have hCount := h qs rfl
    have hIn := tuple_length_le (qs.map observableCode) (observableCodeBound n) (by
      intro s hs
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
      exact observableCode_length_le q)
    rw [List.length_map] at hIn
    have hInner := hIn.trans (Nat.mul_le_mul_left _ hCount)
    change 2 * (tup [unary 2, tup (qs.map observableCode)]).length + 1 ≤ _
    rw [tuple_length]
    simp only [Question.frameWidth, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, unary, List.length_replicate]
    omega
  | bell shifted =>
    simp only [Question.code, Question.frameWidth, observableCodeBound, smallCodeBound, tuple_length,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      unary, List.length_replicate]
    omega

theorem Question.code_fits_of_jointSize {n : ℕ} (q : Question n) (h : q.jointSize ≤ 3) :
    2 * q.code.length + 1 ≤ Question.frameWidth n :=
  q.code_fits (by
    intro qs he
    subst q
    exact h)

/-- A sampled game instance retains its predicate privately. The response
circuits each receive only their own encoded measurement question. -/
structure Trial (n : ℕ) where
  first : Question n
  second : Question n
  check : Str → Str → Bool

def Trial.WithinFrame {n : ℕ} (t : Trial n) : Prop :=
  t.first.jointSize ≤ 3 ∧ t.second.jointSize ≤ 3

def Trial.accepts {n : ℕ} (t : Trial n) (a b : Str) : Bool :=
  decide (a.length = t.first.answerBits ∧ b.length = t.second.answerBits) && t.check a b

/-- The native prover uses fixed output registers. Each public question
specifies the prefix that constitutes its corresponding game answer. -/
def Trial.acceptsReport {n : ℕ} (t : Trial n) (first second : Str) : Bool :=
  t.accepts (first.take t.first.answerBits) (second.take t.second.answerBits)

theorem Trial.acceptsReport_append {n : ℕ} (t : Trial n) (a b pa pb : Str)
    (ha : a.length = t.first.answerBits) (hb : b.length = t.second.answerBits) :
    t.acceptsReport (a ++ pa) (b ++ pb) = t.accepts a b := by
  simp only [Trial.acceptsReport, ← ha, ← hb, List.take_append_of_le_length le_rfl, List.take_length]

theorem reportPrefix_getD (raw : Str) (i width : ℕ) (h : i < width) :
    (raw.take width).getD i false = raw.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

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

theorem wrapConsistency_withinFrame {n : ℕ} (t : Trial n) (c b : Bool) (h : t.WithinFrame) :
    (wrapConsistency t c b).WithinFrame := by
  cases c
  · exact h
  · cases b
    · exact ⟨h.1, h.1⟩
    · exact ⟨h.2, h.2⟩

/-- Protocol 2. The common pair is asked on the first side, and the second
measurement checks the selected one of its two report bits. -/
def commutation {n : ℕ} (a b : Small n) (takeSecond : Bool) : Trial n :=
  ⟨.joint [.small a, .small b], .small (.small (if takeSecond then b else a)),
    fun u v => bit u takeSecond.toNat == bit v 0⟩

theorem commutation_check {n : ℕ} (a b : Small n) (takeSecond : Bool) (u v : Str)
    (h : (commutation a b takeSecond).accepts u v = true) :
    v.getD 0 false = u.getD takeSecond.toNat false := by
  rw [Trial.accepts, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp h.2).symm

theorem commutation_report_check {n : ℕ} (a b : Small n) (takeSecond : Bool) (u raw : Str)
    (h : (commutation a b takeSecond).acceptsReport u raw = true) :
    raw.getD 0 false = u.getD takeSecond.toNat false := by
  have he := commutation_check a b takeSecond (u.take 2) (raw.take 1) h
  rwa [reportPrefix_getD raw 0 1 (by decide), reportPrefix_getD u takeSecond.toNat 2 (by cases takeSecond <;> decide)] at he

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

/-- Index the same six Magic Square lines by their orientation and line number.
The last coordinate specifies which of that line's three cells Bob receives. -/
def magicLineTrial {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) : Trial n :=
  if column then anticommutation a b slot line true else anticommutation a b line slot false

theorem magicLineTrial_first {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) :
    (magicLineTrial a b column line slot).first = (magicLineTrial a b column line 0).first := by
  cases column <;> rfl

theorem magicLineTrial_second_row_col {n : ℕ} (a b : Small n) (i j : Fin 3) :
    (magicLineTrial a b false i j).second = (magicLineTrial a b true j i).second := rfl

theorem magicLineTrial_first_jointSize {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) :
    (magicLineTrial a b column line slot).first.jointSize = 3 := by
  cases column <;> rfl

theorem magicLineTrial_checks {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) (u v : Str)
    (h : (magicLineTrial a b column line slot).accepts u v = true) :
    v.getD 0 false = u.getD slot.val false ∧
      xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) = (column && (line == 2)) := by
  rw [Trial.accepts, Bool.and_eq_true] at h
  have he : ((u.getD slot.val false == v.getD 0 false) &&
      (xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) == (column && (line == 2)))) = true := by
    cases column <;> exact h.2
  rw [Bool.and_eq_true] at he
  exact ⟨(beq_iff_eq.mp he.1).symm, beq_iff_eq.mp he.2⟩

theorem magicLineTrial_reportChecks {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) (u raw : Str)
    (h : (magicLineTrial a b column line slot).acceptsReport u raw = true) :
    raw.getD 0 false = u.getD slot.val false ∧
      xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) = (column && (line == 2)) := by
  have hWidth : (magicLineTrial a b column line slot).second.answerBits = 1 := by
    cases column <;> rfl
  have hFirst : (magicLineTrial a b column line slot).first.answerBits = 3 := by
    cases column <;> rfl
  have he := magicLineTrial_checks a b column line slot (u.take 3) (raw.take 1) (by
    simpa only [Trial.acceptsReport, hFirst, hWidth] using h)
  simpa only [reportPrefix_getD raw 0 1 (by decide), reportPrefix_getD u slot.val 3 slot.isLt,
    reportPrefix_getD u 0 3 (by decide), reportPrefix_getD u 1 3 (by decide),
    reportPrefix_getD u 2 3 (by decide)] using he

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
