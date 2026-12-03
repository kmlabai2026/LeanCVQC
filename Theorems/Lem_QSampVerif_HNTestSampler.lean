import Theorems.Lem_QSampVerif_HNTestLeaves

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private def parity {n : ℕ} (w : Axis) (m : Qubits n) : Small n := .parity (.pure w, m)

private def answer (a : Str) (i : ℕ) : Bool := a.getD i false

/-- Independent randomness for the named commutation leaves. -/
structure CommutationCoins where
  takeSecond : Bool
  row : Fin 3
  column : Fin 3
  useColumn : Bool
  consistent : Bool
  secondMarginal : Bool
  deriving DecidableEq, Fintype

private def CommutationCoins.wrap {n : ℕ} (c : CommutationCoins) (t : Trial n) : Trial n :=
  wrapConsistency t c.consistent c.secondMarginal

private def CommutationCoins.comm {n : ℕ} (c : CommutationCoins) (a b : Small n) : Trial n :=
  c.wrap (commutation a b c.takeSecond)

private def CommutationCoins.anti {n : ℕ} (c : CommutationCoins) (a b : Small n) : Trial n :=
  c.wrap (anticommutation a b c.row c.column c.useColumn)

/-- Independent randomness for all of Protocol 4. Unused coordinates of the
randomness do not alter its question distribution. -/
structure ConjugationCoins where
  part : Fin 3
  relation : Fin 5
  commutation : CommutationCoins
  conjugateQuestion : Fin 4
  takeB : Bool
  productQuestion : Fin 3
  consistent : Bool
  secondMarginal : Bool
  deriving DecidableEq

abbrev ConjugationShape :=
  (Fin 3 × Fin 5 × CommutationCoins × Fin 4) × (Bool × Fin 3 × Bool × Bool)

def conjugationProduct : ConjugationCoins ≃ ConjugationShape where
  toFun c := ((c.part, c.relation, c.commutation, c.conjugateQuestion),
    (c.takeB, c.productQuestion, c.consistent, c.secondMarginal))
  invFun
    | ((i, r, c, q), (b, p, s, m)) => ⟨i, r, c, q, b, p, s, m⟩
  left_inv := by rintro ⟨i, r, c, q, b, p, s, m⟩; rfl
  right_inv := by rintro ⟨⟨i, r, c, q⟩, ⟨b, p, s, m⟩⟩; rfl

instance : Fintype ConjugationCoins := Fintype.ofEquiv ConjugationShape conjugationProduct.symm

def conjugateCharacterization {n : ℕ} (a b : ParityLabel n)
    (alice : Fin 4) (takeB : Bool) : Trial n :=
  let questions : Fin 4 → Small n := ![.parity a, .parity b, .conjugate a b, .auxiliaryZ]
  let first := Question.small (.small (questions alice))
  let second := Question.joint [.small (.parity (if takeB then b else a)), .small .auxiliaryZ]
  let check (u v : Str) : Bool :=
    let compared := answer u 0 == answer v 0
    if alice = 0 then takeB || compared
    else if alice = 1 then !takeB || compared
    else if alice = 2 then (takeB != answer v 1) || compared
    else answer u 0 == answer v 1
  ⟨first, second, check⟩

def productXCharacterization {n : ℕ} (r : ParityLabel n) (alice : Fin 3) : Trial n :=
  let questions : Fin 3 → Small n := ![.parity r, .auxiliaryX, .productX r]
  ⟨.small (.small (questions alice)), .joint [.small (.parity r), .small .auxiliaryX],
    fun u v => answer u 0 ==
      if alice = 0 then answer v 0 else if alice = 1 then answer v 1 else xor (answer v 0) (answer v 1)⟩

/-- Protocol 4, with its own consistency wrapper and the wrapped named
commutation and anticommutation subtests. -/
def conjugation {n : ℕ} (a b r : ParityLabel n) (c : ConjugationCoins) : Trial n :=
  let t := if c.part = 0 then
      let k := c.relation
      if k = 0 then c.commutation.comm (.productX r) (.conjugate a b)
      else if k = 1 then c.commutation.anti .auxiliaryX .auxiliaryZ
      else if k = 2 then c.commutation.comm (.parity a) .auxiliaryX
      else if k = 3 then c.commutation.comm (.parity b) .auxiliaryX
      else c.commutation.comm (.parity r) .auxiliaryZ
    else if c.part = 1 then conjugateCharacterization a b c.conjugateQuestion c.takeB
    else productXCharacterization r c.productQuestion
  wrapConsistency t c.consistent c.secondMarginal

private def distinctIndex (i : Fin 3) (j : Fin 2) : Fin 3 :=
  if j.val < i.val then ⟨j.val, by have := j.isLt; omega⟩
  else ⟨j.val + 1, by have := j.isLt; omega⟩

theorem distinctIndex_ne (i : Fin 3) (j : Fin 2) : distinctIndex i j ≠ i := by
  intro h
  have hEq := congrArg Fin.val h
  unfold distinctIndex at hEq
  split at hEq <;> simp only at hEq <;> omega

private theorem distinctIndex_onto (i j : Fin 3) (h : j ≠ i) : ∃ p, distinctIndex i p = j := by
  decide +revert

/-- All random choices required by Protocol 11 and its named subtests.
Uniform independent coordinates give the ideal test distribution. -/
structure CliffordCoins (n : ℕ) where
  item : Fin 6
  groupItem : Fin 5
  conjugationItem : Fin 3
  conjugationRelation : Fin 3
  ax₁ : Fin 3
  ax₂ : Fin 2
  pureAxis : Fin 5
  relationBit : Bool
  selectBit : Bool
  pairing : Bool
  component : Bool
  consistent : Bool
  secondMarginal : Bool
  mask : Qubits (n + 1)
  otherMask : Qubits (n + 1)
  evenSeed : Qubits n
  mixed : Fin (n + 1) → Axis
  mixedXY : Qubits (n + 1)
  commutation : CommutationCoins
  conjugation : ConjugationCoins
  deriving DecidableEq

abbrev CliffordShape (n : ℕ) :=
  (Fin 6 × Fin 5 × Fin 3 × Fin 3 × Fin 3 × Fin 2 × Fin 5) ×
  (Bool × Bool × Bool × Bool × Bool × Bool) ×
  (Qubits (n + 1) × Qubits (n + 1) × Qubits n × (Fin (n + 1) → Axis) × Qubits (n + 1)) ×
  (CommutationCoins × ConjugationCoins)

def cliffordProduct (n : ℕ) : CliffordCoins n ≃ CliffordShape n where
  toFun c := ((c.item, c.groupItem, c.conjugationItem, c.conjugationRelation, c.ax₁, c.ax₂, c.pureAxis),
    (c.relationBit, c.selectBit, c.pairing, c.component, c.consistent, c.secondMarginal),
    (c.mask, c.otherMask, c.evenSeed, c.mixed, c.mixedXY), (c.commutation, c.conjugation))
  invFun
    | ((i, g, j, r, a, b, p), (d, s, x, y, v, w), (f, h, u, m, t), (cc, cj)) =>
      ⟨i, g, j, r, a, b, p, d, s, x, y, v, w, f, h, u, m, t, cc, cj⟩
  left_inv := by rintro ⟨i, g, j, r, a, b, p, d, s, x, y, v, w, f, h, u, m, t, cc, cj⟩; rfl
  right_inv := by
    rintro ⟨⟨i, g, j, r, a, b, p⟩, ⟨d, s, x, y, v, w⟩, ⟨f, h, u, m, t⟩, ⟨cc, cj⟩⟩
    rfl

instance (n : ℕ) : Fintype (CliffordCoins n) := Fintype.ofEquiv (CliffordShape n) (cliffordProduct n).symm

private def CliffordCoins.wrap {n : ℕ} (c : CliffordCoins n) (t : Trial (n + 1)) : Trial (n + 1) :=
  wrapConsistency t c.consistent c.secondMarginal

/-- Protocol 7 draws two distinct basis labels for the (anti)commutation part. -/
def commutationRelation {n : ℕ} (axes : Fin 3 → Axis) (c : CliffordCoins n) : Trial (n + 1) :=
  let a := axes c.ax₁
  let b := axes (distinctIndex c.ax₁ c.ax₂)
  if c.relationBit then
    if dotBits c.mask c.otherMask then c.commutation.anti (parity a c.mask) (parity b c.otherMask)
    else c.commutation.comm (parity a c.mask) (parity b c.otherMask)
  else c.wrap (smallLarge (.pure a) c.mask)

def mixedFromBits {n : ℕ} (x y : Axis) (word : Qubits n) : Fin n → Axis :=
  fun i => if word i then y else x

/-- Protocol 9 is a dispatcher. The selected named leaf is consistency wrapped. -/
def cliffordConjugation {n : ℕ} (c : CliffordCoins n) : Trial (n + 1) :=
  let A := Basis.mixed (mixedFromBits X Y c.mask)
  if c.conjugationItem = 0 then
    if c.conjugationRelation = 0 then
      conjugation (.pure G, c.mask) (.pure F, c.mask) (.pure Y, c.mask) c.conjugation
    else if c.conjugationRelation = 1 then
      conjugation (.pure X, c.mask) (.pure Y, c.mask) (.pure G, c.mask) c.conjugation
    else conjugation (.pure X, c.otherMask) (A, c.otherMask) (.pure G, c.mask) c.conjugation
  else if c.conjugationItem = 1 then
    let axes : Fin 5 → Basis (n + 1) := ![A, .pure X, .pure Y, .pure G, .pure F]
    c.wrap (smallLarge (axes c.pureAxis) c.otherMask)
  else
    c.wrap (mixedBasis (if c.selectBit then Y else X) (mixedFromBits X Y c.mixedXY))

/-- Protocol 10 dispatches to exactly the five named group relations. -/
def cliffordGroup {n : ℕ} (c : CliffordCoins n) : Trial (n + 1) :=
  if c.groupItem = 0 then commutationRelation ![X, Y, Z] c
  else if c.groupItem = 1 then commutationRelation ![Z, F, G] c
  else if c.groupItem = 2 then c.wrap (productRelation X Z Y (evenMask c.evenSeed) c.relationBit c.selectBit)
  else if c.groupItem = 3 then c.wrap (productRelation G Z F (evenMask c.evenSeed) c.relationBit c.selectBit)
  else cliffordConjugation c

/-- Protocol 11. The Bell, sign and CHSH items are the unwrapped inline tests. -/
def cliffordTrial {n : ℕ} (c : CliffordCoins n) : Trial (n + 1) :=
  if c.item = 0 then cliffordGroup c
  else if c.item = 1 then bellBasis (n + 1) c.pairing c.component
  else if c.item = 2 then signConsistency (n + 1) c.pairing c.component
  else if c.item = 3 then
    c.wrap (mixedBasis (if c.selectBit then F else G) (alternatingGF (n + 1)))
  else if c.item = 4 then chsh (n + 1) c.pairing c.component
  else c.wrap (mixedBasis c.pureAxis c.mixed)

abbrev SourceTestCoins := CliffordCoins 8

def sourceTrial (c : SourceTestCoins) : Trial 9 := cliffordTrial c

def sourceAxes (group : Bool) : Fin 3 → Axis :=
  if group then ![Z, F, G] else ![X, Y, Z]

/-- Every ordered pair of distinct bases and both parity masks occur with
the literal selected (anti)commutation leaf and its consistency branches. -/
theorem sourceTrial_relation (c₀ : SourceTestCoins) (group : Bool) (i j : Fin 3) (h : j ≠ i)
    (a b : Qubits 9) (cc : CommutationCoins) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c =
        let A := Small.parity (.pure (sourceAxes group i), a)
        let B := Small.parity (.pure (sourceAxes group j), b)
        wrapConsistency (if dotBits a b then anticommutation A B cc.row cc.column cc.useColumn
          else commutation A B cc.takeSecond) cc.consistent cc.secondMarginal := by
  obtain ⟨p, hp⟩ := distinctIndex_onto i j h
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := if group then 1 else 0
    relationBit := true
    ax₁ := i
    ax₂ := p
    mask := a
    otherMask := b
    commutation := cc }
  refine ⟨c, rfl, ?_⟩
  cases group <;> cases hDot : dotBits a b <;>
    simp [c, sourceTrial, cliffordTrial, cliffordGroup, commutationRelation, sourceAxes, hp, hDot,
      CommutationCoins.anti, CommutationCoins.comm, CommutationCoins.wrap, parity]

/-- The small/large consistency comparison for every pure mask and axis in
either of the two source triples has positive sampler probability. -/
theorem sourceTrial_smallLarge (c₀ : SourceTestCoins) (group : Bool) (i : Fin 3) (a : Qubits 9)
    (consistent secondMarginal : Bool) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c = wrapConsistency (smallLarge (.pure (sourceAxes group i)) a) consistent secondMarginal := by
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := if group then 1 else 0
    relationBit := false
    ax₁ := i
    mask := a
    consistent := consistent
    secondMarginal := secondMarginal }
  refine ⟨c, rfl, ?_⟩
  cases group <;>
    simp [c, sourceTrial, cliffordTrial, cliffordGroup, commutationRelation, CliffordCoins.wrap, sourceAxes]

/-- All three even-product checks occur for each seed of either product family. -/
theorem sourceTrial_evenProduct (c₀ : SourceTestCoins) (group : Bool) (a : Qubits 8)
    (checkSingle takeSecond consistent secondMarginal : Bool) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c = wrapConsistency
        (productRelation (if group then G else X) Z (if group then F else Y) (evenMask a) checkSingle takeSecond)
        consistent secondMarginal := by
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := if group then 3 else 2
    evenSeed := a
    relationBit := checkSingle
    selectBit := takeSecond
    consistent := consistent
    secondMarginal := secondMarginal }
  refine ⟨c, rfl, ?_⟩
  cases group <;> simp [c, sourceTrial, cliffordTrial, cliffordGroup, CliffordCoins.wrap]

def sourceConjugationLabels (relation : Fin 3) (a b : Qubits 9) :
    ParityLabel 9 × ParityLabel 9 × ParityLabel 9 :=
  if relation = 0 then ((.pure G, a), (.pure F, a), (.pure Y, a))
  else if relation = 1 then ((.pure X, a), (.pure Y, a), (.pure G, a))
  else ((.pure X, b), (.mixed (mixedFromBits X Y a), b), (.pure G, a))

/-- Arbitrary finite choices in the three literal conjugation instances
occur in the actual source sampler. -/
theorem sourceTrial_conjugationLeaf (c₀ : SourceTestCoins) (relation : Fin 3)
    (a b : Qubits 9) (choice : ConjugationCoins) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c =
        let p := sourceConjugationLabels relation a b
        conjugation p.1 p.2.1 p.2.2 choice := by
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := 4
    conjugationItem := 0
    conjugationRelation := relation
    mask := a
    otherMask := b
    conjugation := choice }
  refine ⟨c, rfl, ?_⟩
  by_cases h₀ : relation = 0
  · simp [c, h₀, sourceTrial, cliffordTrial, cliffordGroup, cliffordConjugation, sourceConjugationLabels]
  · by_cases h₁ : relation = 1
    · simp [c, h₀, h₁, sourceTrial, cliffordTrial, cliffordGroup, cliffordConjugation, sourceConjugationLabels]
    · simp [c, h₀, h₁, sourceTrial, cliffordTrial, cliffordGroup, cliffordConjugation, sourceConjugationLabels]

theorem sourceTrial_conjugation_smallLarge_mixed (c₀ : SourceTestCoins) (a b : Qubits 9) (mode : Bool) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c = wrapConsistency (smallLarge (.mixed (mixedFromBits X Y a)) b) mode false := by
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := 4
    conjugationItem := 1
    pureAxis := 0
    mask := a
    otherMask := b
    consistent := mode
    secondMarginal := false }
  exact ⟨c, rfl, rfl⟩

/-- The preparation question for every requested bank occurs in the first
question set via the Bob-marginal branch of the final mixed-basis test. -/
theorem sourceTrial_preparation_question (c : SourceTestCoins) (w : Fin 9 → Axis) :
    (sourceTrial { c with item := 5, consistent := true, secondMarginal := true, mixed := w }).first =
      preparationQuestion 9 w := by
  simp [sourceTrial, cliffordTrial, CliffordCoins.wrap, wrapConsistency, mixedBasis, preparationQuestion]

private theorem comm_withinFrame {n : ℕ} (c : CommutationCoins) (a b : Small n) :
    (c.comm a b).WithinFrame :=
  wrapConsistency_withinFrame _ _ _ (by simp [commutation, Trial.WithinFrame, Question.jointSize])

private theorem anti_withinFrame {n : ℕ} (c : CommutationCoins) (a b : Small n) :
    (c.anti a b).WithinFrame :=
  wrapConsistency_withinFrame _ _ _ (by simp [anticommutation, Trial.WithinFrame, Question.jointSize])

private theorem conjugation_withinFrame {n : ℕ} (a b r : ParityLabel n) (c : ConjugationCoins) :
    (conjugation a b r c).WithinFrame := by
  apply wrapConsistency_withinFrame
  dsimp only
  split_ifs <;> first
    | exact comm_withinFrame _ _ _
    | exact anti_withinFrame _ _ _
    | simp [conjugateCharacterization, productXCharacterization, Trial.WithinFrame, Question.jointSize]

private theorem mixedBasis_withinFrame {n : ℕ} (w : Axis) (ww : Fin n → Axis) :
    (mixedBasis w ww).WithinFrame := by simp [mixedBasis, Trial.WithinFrame, Question.jointSize]

private theorem smallLarge_withinFrame {n : ℕ} (w : Basis n) (m : Qubits n) :
    (smallLarge w m).WithinFrame := by simp [smallLarge, Trial.WithinFrame, Question.jointSize]

private theorem productRelation_withinFrame {n : ℕ} (z x y : Axis) (m : Qubits n) (c b : Bool) :
    (productRelation z x y m c b).WithinFrame := by
  cases c <;> simp [productRelation, Trial.WithinFrame, Question.jointSize]

private theorem commutationRelation_withinFrame {n : ℕ} (axes : Fin 3 → Axis) (c : CliffordCoins n) :
    (commutationRelation axes c).WithinFrame := by
  unfold commutationRelation
  split_ifs
  · exact anti_withinFrame _ _ _
  · exact comm_withinFrame _ _ _
  · exact wrapConsistency_withinFrame _ _ _ (smallLarge_withinFrame _ _)

private theorem cliffordConjugation_withinFrame {n : ℕ} (c : CliffordCoins n) :
    (cliffordConjugation c).WithinFrame := by
  unfold cliffordConjugation
  split_ifs <;> first
    | exact conjugation_withinFrame _ _ _ _
    | exact wrapConsistency_withinFrame _ _ _ (smallLarge_withinFrame _ _)
    | exact wrapConsistency_withinFrame _ _ _ (mixedBasis_withinFrame _ _)

private theorem cliffordGroup_withinFrame {n : ℕ} (c : CliffordCoins n) :
    (cliffordGroup c).WithinFrame := by
  unfold cliffordGroup
  split_ifs
  · exact commutationRelation_withinFrame _ _
  · exact commutationRelation_withinFrame _ _
  · exact wrapConsistency_withinFrame _ _ _ (productRelation_withinFrame _ _ _ _ _ _)
  · exact wrapConsistency_withinFrame _ _ _ (productRelation_withinFrame _ _ _ _ _ _)
  · exact cliffordConjugation_withinFrame _

/-- One shared frame contains every first and second question of the test,
including all named wrappers. -/
theorem cliffordTrial_withinFrame {n : ℕ} (c : CliffordCoins n) :
    (cliffordTrial c).WithinFrame := by
  unfold cliffordTrial
  split_ifs <;> first
    | exact cliffordGroup_withinFrame _
    | exact wrapConsistency_withinFrame _ _ _ (mixedBasis_withinFrame _ _)
    | simp [bellBasis, signConsistency, chsh, Trial.WithinFrame, Question.jointSize]

end QSampVerif.HNTest
