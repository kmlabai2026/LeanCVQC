import Theorems.Lem_QSampVerif_DistillationBranchMass
import Theorems.Lem_QSampVerif_DistillationCounting

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Measured (n : ℕ) := Fin 3 → Word n
private abbrev Vector (n : ℕ) := Word n → ℂ

/-- A node fixed by the outer ciphertext Pauli history. The surviving copy is untouched
by the measured-copy Pauli. -/
structure MeasuredPaulis (n : ℕ) where
  x : Copies n
  z : Copies n
  x_survivor : x 0 = 0
  z_survivor : z 0 = 0

/-- A parent stays marked plaintext-bad exactly when two or more children are bad. -/
def parentBad (bad : Fin 4 → Bool) : Bool :=
  decide (2 ≤ (Finset.univ.filter fun j => bad j).card)

/-- When at most one child is bad, choose that child. With none, choose the fourth
child, whose replacement Pauli is the identity. -/
def selectedBadChild (bad : Fin 4 → Bool) : Fin 4 :=
  if bad 0 then 0 else if bad 1 then 1 else if bad 2 then 2 else 3

theorem selectedBadChild_others_clean (bad : Fin 4 → Bool) (h : parentBad bad = false)
    (j : Fin 4) (hj : j ≠ selectedBadChild bad) : bad j = false := by
  exact (by decide : ∀ (b : Fin 4 → Bool) (k : Fin 4),
    parentBad b = false → k ≠ selectedBadChild b → b k = false) bad j h hj

/-- The actual node performs the CNOT pullback, fixed measured Pauli and accepted
Z/X/Z readout on the tensor product of its four child amplitudes. -/
noncomputable def acceptedNode {n : ℕ} (V : AddSubgroup (Word n)) (P : MeasuredPaulis n)
    (children : Fin 4 → Vector n) (v : Measured n) : Vector n :=
  fun u => acceptedPhysicalCSS V
    (pauliCopies P.x P.z ((fun x => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward)) u v

private theorem cssWithPauli_anchor {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (a z : Word n) :
    cssWithPauli V s a z a = s := by
  have he : a + a = 0 := by
    funext j
    exact (by decide : ∀ b : ZMod 2, b + b = 0) (a j)
  simp [cssWithPauli, cssAmplitudes, he]

/-- The coefficient of a cleaned node is read at the anchor of its specified Pauli
translate, where the ideal state's amplitude is the nonzero common coefficient. -/
noncomputable def acceptedNodeScalar {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (P : MeasuredPaulis n) (bad : Fin 4 → Bool) (children : Fin 4 → Vector n) (v : Measured n) : ℂ :=
  acceptedNode V P children v (replacementLabels (selectedBadChild bad) P.x P.z).1 / s

private theorem acceptedNode_singleFault_factor {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (hs : s ≠ 0) (P : MeasuredPaulis n) (i : Fin 4) (children : Fin 4 → Vector n)
    (h : ∀ j ≠ i, ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c) :
    let r := replacementLabels i P.x P.z
    ∃ m : Measured n → ℂ, ∀ v u, acceptedNode V P children v u = cssWithPauli V s r.1 r.2 u * m v := by
  classical
  dsimp only
  let coeff : Fin 4 → ℂ := fun j => if hj : j ≠ i then Classical.choose (h j hj) else 1
  let scale := ∏ j : Fin 4, coeff j
  have hTensor : (fun x : Copies n => ∏ j : Fin 4, children j (x j)) =
      fun x => scale * oneFaultInput V s i (children i) x := by
    funext x
    unfold oneFaultInput
    dsimp only [scale]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hej : j = i
    · subst j
      simp [coeff]
    · have hC := Classical.choose_spec (h j hej)
      have hApply := congrFun hC (x j)
      simpa only [coeff, dif_pos hej, if_neg hej, mul_comm] using hApply
  unfold acceptedNode
  rw [hTensor]
  have hScale : pauliCopies P.x P.z
      ((fun x => scale * oneFaultInput V s i (children i) x) ∘ transversalBackward) =
      fun x => scale * pauliCopies P.x P.z (oneFaultInput V s i (children i) ∘ transversalBackward) x := by
    funext x
    simp only [pauliCopies, Function.comp_apply]
    ring
  rw [hScale]
  obtain ⟨m, hm⟩ := physicalCSS_oneBad V s hs i (children i) P.x P.z P.x_survivor P.z_survivor
  refine ⟨fun v => scale * m v, ?_⟩
  intro v u
  rw [acceptedPhysicalCSS_mul_const, hm u v]
  ring

/-- At a physically cleaned node every accepted outcome has the same paper byproduct,
independently of the faulty amplitudes or the observed outcomes. -/
theorem acceptedNode_clean_factor {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (P : MeasuredPaulis n) (bad : Fin 4 → Bool) (children : Fin 4 → Vector n)
    (hBad : parentBad bad = false)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (v : Measured n) (u : Word n) :
    let r := replacementLabels (selectedBadChild bad) P.x P.z
    acceptedNode V P children v u = cssWithPauli V s r.1 r.2 u * acceptedNodeScalar V s P bad children v := by
  dsimp only
  let i := selectedBadChild bad
  let r := replacementLabels i P.x P.z
  obtain ⟨m, hm⟩ := acceptedNode_singleFault_factor V s hs P i children
    (fun j hj => hClean j (selectedBadChild_others_clean bad hBad j hj))
  have hScalar : acceptedNodeScalar V s P bad children v = m v := by
    change acceptedNode V P children v r.1 / s = m v
    rw [hm, cssWithPauli_anchor]
    rw [mul_comm, mul_div_cancel_right₀ _ hs]
  exact (hm v u).trans (by rw [hScalar])

/-- The corrected branch in the plaintext frame. The recorded Pauli is carried into the
ciphertext operation, and the scalar is kept in the plaintext branch. -/
noncomputable def framedNode {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (P : MeasuredPaulis n)
    (bad : Fin 4 → Bool) (children : Fin 4 → Vector n) (v : Measured n) : Vector n :=
  if parentBad bad then acceptedNode V P children v
  else fun u => cssAmplitudes V s u * acceptedNodeScalar V s P bad children v

/-- Four-to-one accepted distillation at a fixed outer history. Leaves store only the
plaintext fault amplitudes, and internal nodes store the fixed measured Paulis. -/
inductive AcceptedCSSTree (n : ℕ) : ℕ → Type
  | leaf (fault : Option (Vector n)) : AcceptedCSSTree n 0
  | node {h : ℕ} (paulis : MeasuredPaulis n) (children : Fin 4 → AcceptedCSSTree n h) :
      AcceptedCSSTree n (h + 1)

/-- Full plaintext measurement records on an accepted tree. -/
def TreeReports (n : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => (Fin 4 → TreeReports n h) × Measured n

noncomputable instance (n h : ℕ) : Fintype (TreeReports n h) := by
  induction h with
  | zero =>
    change Fintype Unit
    infer_instance
  | succ h ih =>
    letI := ih
    change Fintype ((Fin 4 → TreeReports n h) × Measured n)
    infer_instance

/-- Record the paper's common bad support at every node, independently of all plaintext
refinements. -/
def AcceptedCSSTree.supportTree {n : ℕ} : {h : ℕ} → AcceptedCSSTree n h → DistillationTree 4 h
  | _, .leaf fault => .leaf fault.isSome
  | _, .node _ children =>
    .node (parentBad fun j => (children j).supportTree.rootBad) (fun j => (children j).supportTree)

theorem AcceptedCSSTree.supportTree_obeys {n h : ℕ} (T : AcceptedCSSTree n h) :
    T.supportTree.obeysFaultRule := by
  induction T with
  | leaf fault => trivial
  | @node h P children ih =>
    change (parentBad (fun j => (children j).supportTree.rootBad) = true →
      2 ≤ (Finset.univ.filter fun j => (children j).supportTree.rootBad).card) ∧ _
    exact ⟨fun hb => of_decide_eq_true hb, ih⟩

/-- Replay the accepted amplitudes in the framed plaintext representation. The selected
node corrections are carried by the outer Pauli history between calls. -/
noncomputable def framedTree {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) :
    {h : ℕ} → AcceptedCSSTree n h → TreeReports n h → Vector n
  | _, .leaf fault, _ => fault.getD (cssAmplitudes V s)
  | _, .node P children, report =>
    framedNode V s P (fun j => (children j).supportTree.rootBad)
      (fun j => framedTree V s (children j) (report.1 j)) report.2

theorem framedTree_clean {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (T : AcceptedCSSTree n h)
    (hGood : T.supportTree.rootBad = false) (report : TreeReports n h) :
    ∃ c : ℂ, framedTree V s T report = fun x => cssAmplitudes V s x * c := by
  cases T with
  | leaf fault =>
    cases fault with
    | none => exact ⟨1, by simp [framedTree]⟩
    | some q => simp [AcceptedCSSTree.supportTree, DistillationTree.rootBad] at hGood
  | node P children =>
    change parentBad (fun j => (children j).supportTree.rootBad) = false at hGood
    refine ⟨acceptedNodeScalar V s P (fun j => (children j).supportTree.rootBad)
      (fun j => framedTree V s (children j) (report.1 j)) report.2, ?_⟩
    simp [framedTree, framedNode, hGood]

/-- Restore the raw final node before carrying its output Pauli outside the plaintext
frame. Every preceding node still follows the fixed outer history. -/
noncomputable def rawTreeRoot {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) :
    {h : ℕ} → AcceptedCSSTree n h → TreeReports n h → Vector n
  | _, .leaf fault, _ => fault.getD (cssAmplitudes V s)
  | _, .node P children, report =>
    acceptedNode V P (fun j => framedTree V s (children j) (report.1 j)) report.2

/-- The final replacement Pauli depends only on the fault support and on the fixed
outer Pauli at the root. -/
def rootReplacement {n : ℕ} : {h : ℕ} → AcceptedCSSTree n h → Word n × Word n
  | _, .leaf _ => (0, 0)
  | _, .node P children =>
    replacementLabels (selectedBadChild fun j => (children j).supportTree.rootBad) P.x P.z

theorem rawTreeRoot_clean {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (T : AcceptedCSSTree n h) (hGood : T.supportTree.rootBad = false) (report : TreeReports n h) :
    ∃ c : ℂ, ∀ u, rawTreeRoot V s T report u =
      cssWithPauli V s (rootReplacement T).1 (rootReplacement T).2 u * c := by
  cases T with
  | leaf fault =>
    cases fault with
    | none => exact ⟨1, by simp [rawTreeRoot, rootReplacement, cssWithPauli]⟩
    | some q => simp [AcceptedCSSTree.supportTree, DistillationTree.rootBad] at hGood
  | node P children =>
    change parentBad (fun j => (children j).supportTree.rootBad) = false at hGood
    let bad := fun j => (children j).supportTree.rootBad
    let states := fun j => framedTree V s (children j) (report.1 j)
    refine ⟨acceptedNodeScalar V s P bad states report.2, fun u => ?_⟩
    exact acceptedNode_clean_factor V s hs P bad states hGood
      (fun j hj => framedTree_clean V s (children j) hj (report.1 j)) report.2 u

/-- At the exact counting threshold, every accepted plaintext refinement yields the
same root state up to its scalar, with the root's fixed ciphertext byproduct. -/
theorem rawTreeRoot_below_threshold {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (T : AcceptedCSSTree n h) (hLeaves : T.supportTree.badLeafCount < 2 ^ h) (report : TreeReports n h) :
    ∃ c : ℂ, ∀ u, rawTreeRoot V s T report u =
      cssWithPauli V s (rootReplacement T).1 (rootReplacement T).2 u * c := by
  have hGood : T.supportTree.rootBad = false := by
    cases h : T.supportTree.rootBad
    · rfl
    · exact False.elim ((Nat.not_le_of_gt hLeaves)
        (DistillationTree.pow_le_badLeafCount T.supportTree T.supportTree_obeys h))
  exact rawTreeRoot_clean V s hs T hGood report

/-- The squared norm of a single-copy amplitude. -/
noncomputable def vectorWeight {n : ℕ} (ψ : Vector n) : ℝ :=
  ∑ u, ‖ψ u‖ ^ 2

theorem vectorWeight_nonneg {n : ℕ} (ψ : Vector n) : 0 ≤ vectorWeight ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Removing a recorded Pauli from a cleaned accepted output preserves its mass. -/
theorem framedNode_weight_eq {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (P : MeasuredPaulis n) (bad : Fin 4 → Bool) (children : Fin 4 → Vector n)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (v : Measured n) :
    vectorWeight (framedNode V s P bad children v) = vectorWeight (acceptedNode V P children v) := by
  cases h : parentBad bad with
  | true => simp [framedNode, h]
  | false =>
    simp only [framedNode, h, Bool.false_eq_true, ↓reduceIte, vectorWeight,
      acceptedNode_clean_factor V s hs P bad children h hClean v, norm_mul, mul_pow,
      ← Finset.sum_mul, cssWithPauli_weight]

/-- Summing over all accepted raw node reports is contractive. -/
theorem framedNode_weight_le {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (P : MeasuredPaulis n) (bad : Fin 4 → Bool) (children : Fin 4 → Vector n)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c) :
    (∑ v : Measured n, vectorWeight (framedNode V s P bad children v)) ≤
      ∏ j : Fin 4, vectorWeight (children j) := by
  have hReports : (∑ v : Measured n, vectorWeight (framedNode V s P bad children v)) =
      ∑ v : Measured n, vectorWeight (acceptedNode V P children v) :=
    Finset.sum_congr rfl fun v _ => framedNode_weight_eq V s hs P bad children hClean v
  rw [hReports]
  simp only [vectorWeight, acceptedNode]
  rw [Finset.sum_comm]
  exact (physicalCSS_node_weight_le V (fun x => ∏ j : Fin 4, children j (x j)) P.x P.z).trans_eq
    (by
      simp only [norm_prod, ← Finset.prod_pow]
      exact (Fintype.prod_sum (fun j x => ‖children j x‖ ^ 2)).symm)

/-- Input mass of the tensor product specified by the leaves. -/
noncomputable def leafMass {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) :
    {h : ℕ} → AcceptedCSSTree n h → ℝ
  | _, .leaf fault => vectorWeight (fault.getD (cssAmplitudes V s))
  | _, .node _ children => ∏ j, leafMass V s (children j)

/-- Sum the accepted mass over every plaintext refinement. -/
noncomputable def treeMass {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (T : AcceptedCSSTree n h) : ℝ :=
  ∑ r : TreeReports n h, vectorWeight (framedTree V s T r)

theorem treeMass_nonneg {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (T : AcceptedCSSTree n h) :
    0 ≤ treeMass V s T :=
  Finset.sum_nonneg fun _ _ => vectorWeight_nonneg _

set_option maxHeartbeats 600000 in
/-- No fixed-outer-history accepted tree increases total mass. -/
theorem treeMass_le_leafMass {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (T : AcceptedCSSTree n h) : treeMass V s T ≤ leafMass V s T := by
  classical
  induction T with
  | leaf fault =>
    change (∑ _ : Unit, vectorWeight (fault.getD (cssAmplitudes V s))) ≤ _
    simp [leafMass]
  | @node h P children ih =>
    let childWeight : Fin 4 → TreeReports n h → ℝ :=
      fun j r => vectorWeight (framedTree V s (children j) r)
    change (∑ r : (Fin 4 → TreeReports n h) × Measured n,
      vectorWeight (framedNode V s P (fun j => (children j).supportTree.rootBad)
        (fun j => framedTree V s (children j) (r.1 j)) r.2)) ≤
      ∏ j : Fin 4, leafMass V s (children j)
    rw [Fintype.sum_prod_type]
    have hReports (r : Fin 4 → TreeReports n h) :
        (∑ v : Measured n, vectorWeight (framedNode V s P (fun j => (children j).supportTree.rootBad)
          (fun j => framedTree V s (children j) (r j)) v)) ≤ ∏ j, childWeight j (r j) :=
      framedNode_weight_le V s hs P _ _ (fun j hj => framedTree_clean V s (children j) hj (r j))
    refine (Finset.sum_le_sum (fun r _ => hReports r)).trans ?_
    rw [← Fintype.prod_sum childWeight]
    change (∏ j : Fin 4, treeMass V s (children j)) ≤ _
    exact Finset.prod_le_prod (fun j _ => treeMass_nonneg V s (children j)) (fun j _ => ih j)

/-- At the last node the ciphertext Pauli may be retained without changing the aggregate
accepted mass. -/
theorem rawTreeRoot_mass_eq {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (T : AcceptedCSSTree n h) :
    (∑ r : TreeReports n h, vectorWeight (rawTreeRoot V s T r)) = treeMass V s T := by
  unfold treeMass
  apply Finset.sum_congr rfl
  intro r _
  cases T with
  | leaf fault => rfl
  | node P children =>
    exact (framedNode_weight_eq V s hs P _ _
      (fun j hj => framedTree_clean V s (children j) hj (r.1 j)) r.2).symm

/-- Under the fault threshold, summing the plaintext reports gives the same fixed
root dyad times the total acceptance mass. -/
theorem rawTreeRoot_density_below_threshold {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (T : AcceptedCSSTree n h) (hLeaves : T.supportTree.badLeafCount < 2 ^ h) :
    let kept := cssWithPauli V s (rootReplacement T).1 (rootReplacement T).2
    (∀ u u', (∑ r : TreeReports n h, rawTreeRoot V s T r u * star (rawTreeRoot V s T r u')) =
      (kept u * star (kept u')) * (treeMass V s T : ℂ)) ∧
        0 ≤ treeMass V s T ∧ treeMass V s T ≤ leafMass V s T := by
  classical
  dsimp only
  let kept := cssWithPauli V s (rootReplacement T).1 (rootReplacement T).2
  choose coeff hCoeff using rawTreeRoot_below_threshold V s hs T hLeaves
  have hKept : vectorWeight kept = 1 :=
    (cssWithPauli_weight V s (rootReplacement T).1 (rootReplacement T).2).trans hNorm
  have hWeight : (∑ r : TreeReports n h, ‖coeff r‖ ^ 2) = treeMass V s T := by
    rw [← rawTreeRoot_mass_eq V s hs T]
    apply Finset.sum_congr rfl
    intro r _
    symm
    change (∑ u, ‖rawTreeRoot V s T r u‖ ^ 2) = ‖coeff r‖ ^ 2
    simp only [hCoeff, norm_mul, mul_pow, ← Finset.sum_mul]
    change vectorWeight kept * ‖coeff r‖ ^ 2 = _
    rw [hKept, one_mul]
  refine ⟨fun u u' => ?_, treeMass_nonneg V s T, treeMass_le_leafMass V s hs T⟩
  rw [← hWeight, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [hCoeff r u, hCoeff r u', star_mul]
  have hSquare : coeff r * star (coeff r) = (‖coeff r‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hSquare]
  ring

end QSampVerif.Distillation
