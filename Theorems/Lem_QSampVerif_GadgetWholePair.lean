import Theorems.Lem_QSampVerif_DistillationTrapTree
import Theorems.Lem_QSampVerif_DistillationTrapPairs

set_option autoImplicit false

namespace QSampVerif.Distillation

open CSS

private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Member, input-layer flag, lower-track flag, and the slot's position. -/
abbrev GadgetSlot (m : ℕ) := Bool × Bool × Bool × Fin m

/-- Physical endpoint coordinates. Endpoint zero denotes the first endpoint. -/
abbrev GadgetEndpoint (m : ℕ) := GadgetSlot m × Fin 2

private def switchFirstEndpoint {m : ℕ} (secret : Bool) (e : GadgetEndpoint m) : GadgetEndpoint m :=
  let (b, input, lower, i) := e.1
  if e.2 = 0 then ((b, input, lower ^^ (b ^^ secret), i), e.2) else e

/-- The private slot identification swaps just the first-endpoint tracks. -/
def gadgetEndpointLayout {m : ℕ} (secret : Bool) : Equiv.Perm (GadgetEndpoint m) where
  toFun := switchFirstEndpoint secret
  invFun := switchFirstEndpoint secret
  left_inv e := by
    rcases e with ⟨⟨b, input, lower, i⟩, j⟩
    fin_cases j <;> cases b <;> cases lower <;> cases secret <;> rfl
  right_inv e := by
    rcases e with ⟨⟨b, input, lower, i⟩, j⟩
    fin_cases j <;> cases b <;> cases lower <;> cases secret <;> rfl

/-- Exactly the lower input-track slots receive a Hadamard second endpoint. -/
def gadgetSlotIsH {m : ℕ} (targetH : Bool) (slot : GadgetSlot m) : Bool :=
  targetH && slot.2.1 && slot.2.2.1

/-- The physical pattern that selects reverse CNOT controls and exchanges X/Z. -/
def gadgetEndpointUsesX {m : ℕ} (targetH : Bool) (e : GadgetEndpoint m) : Bool :=
  decide (e.2 = 1) && gadgetSlotIsH targetH e.1

/-- Both first tracks have identical instructions, so changing the private order
leaves the public physical basis and circuit pattern unchanged. -/
theorem gadgetEndpointUsesX_layout {m : ℕ} (targetH secret : Bool) (e : GadgetEndpoint m) :
    gadgetEndpointUsesX targetH (gadgetEndpointLayout secret e) = gadgetEndpointUsesX targetH e := by
  rcases e with ⟨⟨b, input, lower, i⟩, j⟩
  fin_cases j <;> rfl

private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- A physical bundle contains sixteen endpoints per gadget position. -/
noncomputable def gadgetEndpointCoordinates (m v : ℕ) :
    GadgetEndpoint m × Fin (Block v) ≃ Fin (16 * m * Block v) :=
  (Fintype.equivFin _).trans (finCongr (by
    simp only [GadgetEndpoint, GadgetSlot, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring))

/-- Index slot-pair coordinates within the fixed bundle of physical endpoint registers. -/
def gadgetSlotCoordinates {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret : Bool) : GadgetSlot m × Fin (2 * Block v) ≃ Fin w where
  toFun a :=
    let j := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v)).symm a.2
    layout (gadgetEndpointLayout secret (a.1, j.1), j.2)
  invFun k :=
    let t := layout.symm k
    let e := (gadgetEndpointLayout secret).symm t.1
    (e.1, finProdFinEquiv (e.2, t.2))
  left_inv a := by
    obtain ⟨slot, j⟩ := a
    obtain ⟨⟨side, k⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ _).surjective j
    simp
  right_inv k := by
    obtain ⟨⟨⟨slot, side⟩, q⟩, rfl⟩ := layout.surjective k
    simp

def gadgetSlotRead {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret : Bool) (slot : GadgetSlot m) : Word w →+ Word (2 * Block v) where
  toFun x k := x (gadgetSlotCoordinates layout secret (slot, k))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Whole-pair support in the public common CSS frame. Only the private endpoint
reindexing and the known slot type enter the plaintext support. -/
def gadgetWholePairSpace {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) : AddSubgroup (Word w) :=
  ⨅ slot : GadgetSlot m, (trapPairSpace v (gadgetSlotIsH targetH slot)).comap
    (gadgetSlotRead layout secret slot)

theorem mem_gadgetWholePairSpace {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (x : Word w) :
    x ∈ gadgetWholePairSpace layout secret targetH ↔
      ∀ slot : GadgetSlot m, gadgetSlotRead layout secret slot x ∈ trapPairSpace v (gadgetSlotIsH targetH slot) := by
  simp [gadgetWholePairSpace]

noncomputable def gadgetSlotFrameScale (v : ℕ) (isH : Bool) : ℂ :=
  if isH then trapHadamardCommonScale v else trapPairScale v

noncomputable def gadgetSlotFrameAmplitudes (v : ℕ) (isH : Bool) : Word (2 * Block v) → ℂ :=
  if isH then trapHadamardCommonFrame v else trapPairAmplitudes v false

private theorem gadgetSlotFrameAmplitudes_css (v : ℕ) (isH : Bool) :
    gadgetSlotFrameAmplitudes v isH = cssAmplitudes (trapPairSpace v isH) (gadgetSlotFrameScale v isH) := by
  cases isH
  · exact trapPairAmplitudes_css v false
  · exact trapHadamardCommonFrame_css v

/-- Product over all Bell/Hadamard slots, after applying the fixed public common frame. -/
noncomputable def gadgetWholePairAmplitudes {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (x : Word w) : ℂ :=
  ∏ slot : GadgetSlot m,
    gadgetSlotFrameAmplitudes v (gadgetSlotIsH targetH slot) (gadgetSlotRead layout secret slot x)

theorem gadgetWholePairAmplitudes_css {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) :
    gadgetWholePairAmplitudes layout secret targetH =
      cssAmplitudes (gadgetWholePairSpace layout secret targetH)
        (∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)) := by
  classical
  funext x
  rw [gadgetWholePairAmplitudes]
  simp only [gadgetSlotFrameAmplitudes_css, cssAmplitudes]
  rw [if_congr (mem_gadgetWholePairSpace layout secret targetH x) rfl rfl]
  split
  · rename_i h
    exact Finset.prod_congr rfl fun a _ => if_pos (h a)
  · rename_i h
    obtain ⟨a, ha⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    exact if_neg ha

private theorem gadgetDotProduct {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret : Bool) (x z : Word w) :
    x ⬝ᵥ z = ∑ slot : GadgetSlot m,
      gadgetSlotRead layout secret slot x ⬝ᵥ gadgetSlotRead layout secret slot z := by
  unfold dotProduct
  rw [← Equiv.sum_comp (gadgetSlotCoordinates layout secret), Fintype.sum_prod_type]
  rfl

private def isolatedSlot {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret : Bool) (slot : GadgetSlot m) (x : Word (2 * Block v)) : Word w :=
  fun b => let a := (gadgetSlotCoordinates layout secret).symm b; if a.1 = slot then x a.2 else 0

private theorem slotRead_isolatedSlot {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret : Bool) (slot a : GadgetSlot m) (x : Word (2 * Block v)) :
    gadgetSlotRead layout secret a (isolatedSlot layout secret slot x) = if a = slot then x else 0 := by
  funext j
  change (let t := (gadgetSlotCoordinates layout secret).symm (gadgetSlotCoordinates layout secret (a, j))
    ; if t.1 = slot then x t.2 else 0) = _
  simp only [Equiv.symm_apply_apply]
  split <;> rfl

/-- The whole-pair phase checks are exactly the collection of local slot phase checks.
The equivalence holds for arbitrary words on the entire gadget width. -/
theorem gadgetWholePairPhaseStabilizers_iff {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) (z : Word w) :
    z ∈ cssPhaseStabilizers (gadgetWholePairSpace layout secret targetH) ↔
      ∀ slot : GadgetSlot m, gadgetSlotRead layout secret slot z ∈
        cssPhaseStabilizers (trapPairSpace v (gadgetSlotIsH targetH slot)) := by
  constructor
  · intro hz slot x hx
    let y := isolatedSlot layout secret slot x
    have hy : y ∈ gadgetWholePairSpace layout secret targetH := by
      rw [mem_gadgetWholePairSpace]
      intro a
      rw [slotRead_isolatedSlot]
      by_cases ha : a = slot
      · subst a
        simpa using hx
      · simp [ha]
    have hd : z ⬝ᵥ y = 0 := hz y hy
    rw [gadgetDotProduct layout secret] at hd
    convert hd using 1
    rw [Finset.sum_eq_single slot]
    · rw [slotRead_isolatedSlot, if_pos rfl]
    · intro a _ ha
      rw [slotRead_isolatedSlot, if_neg ha, dotProduct_zero]
    · simp
  · intro hz x hx
    rw [mem_gadgetWholePairSpace] at hx
    rw [gadgetDotProduct layout secret]
    exact Finset.sum_eq_zero fun a _ => hz a _ (hx a)

/-- The verifier checks all slots in the common frame. Either basis is the exact
whole-pair CSS support test even when the prover entangles the slots. -/
theorem gadgetWholePairChecks_iff {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH inX : Bool) (x : Word w) :
    (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) inX (gadgetSlotRead layout secret slot x)) ↔
      x ∈ if inX then cssPhaseStabilizers (gadgetWholePairSpace layout secret targetH)
        else gadgetWholePairSpace layout secret targetH := by
  cases inX
  · simpa only [Bool.false_eq_true, ↓reduceIte, trapPairAcceptZ_iff] using
      (mem_gadgetWholePairSpace layout secret targetH x).symm
  · simpa only [↓reduceIte, trapPairAcceptX_iff] using
      (gadgetWholePairPhaseStabilizers_iff layout secret targetH x).symm

private theorem gadgetSlotFrameScale_ne (v : ℕ) (isH : Bool) : gadgetSlotFrameScale v isH ≠ 0 := by
  have hNorm := trapZeroPlaintext_normalized v (Equiv.refl _)
  rw [trapZeroPlaintextAmplitudes_css] at hNorm
  have hScale : logicalNormalization v * plusTrapAmplitude (7 ^ v) ≠ 0 := by
    intro h
    simp [h, cssAmplitudes, vectorWeight] at hNorm
  cases isH
  · change trapPairScale v ≠ 0
    unfold trapPairScale
    exact mul_ne_zero
      (by exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)))
      (pow_ne_zero _ hScale)
  · exact trapHadamardCommonScale_ne v hScale

/-- The parallel decoded slot tests, expressed in their public common frame, retain
one whole pair and perform the three raw measurements on the rest. -/
noncomputable def acceptedGadgetCommonFrame {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (ψ : (Fin 4 → Word w) → ℂ) (u : Word w) (r : Fin 3 → Word w) : ℂ :=
  open Classical in
  if (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) false (gadgetSlotRead layout secret slot (r 0))) ∧
      (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) true (gadgetSlotRead layout secret slot (r 1))) ∧
      (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) false (gadgetSlotRead layout secret slot (r 2))) then
    binaryWalsh (fun y => ψ (Fin.cons u (Function.update r 1 y))) (r 1)
  else 0

theorem acceptedGadgetCommonFrame_eq {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (ψ : (Fin 4 → Word w) → ℂ) (u : Word w) (r : Fin 3 → Word w) :
    acceptedGadgetCommonFrame layout secret targetH ψ u r =
      acceptedPhysicalCSS (gadgetWholePairSpace layout secret targetH) ψ u r := by
  classical
  unfold acceptedGadgetCommonFrame acceptedPhysicalCSS
  simp only [gadgetWholePairChecks_iff, Bool.false_eq_true, ↓reduceIte]

/-- In the common public frame a single bad whole leaf may carry an arbitrary
coherent faulty vector across every slot. Each accepted report has the same
whole-pair output Pauli, depending only on the bad-leaf position and fixed
measured-copy Pauli masks. -/
theorem gadgetWholePair_oneFault {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (P : MeasuredPaulis w) (i : Fin 4) (fault : Word w → ℂ) :
    let V := gadgetWholePairSpace layout secret targetH
    let s := ∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)
    let q := replacementLabels i P.x P.z
    let input := fun x : Fin 4 → Word w =>
      ∏ j : Fin 4, if j = i then fault (x j) else gadgetWholePairAmplitudes layout secret targetH (x j)
    ∃ coeff : (Fin 3 → Word w) → ℂ, ∀ u r,
      acceptedGadgetCommonFrame layout secret targetH
        (pauliCopies P.x P.z (input ∘ transversalBackward)) u r =
          cssWithPauli V s q.1 q.2 u * coeff r := by
  dsimp only
  have hs : (∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => gadgetSlotFrameScale_ne _ _)
  simp only [acceptedGadgetCommonFrame_eq, gadgetWholePairAmplitudes_css]
  exact physicalCSS_oneBad _ _ hs i fault P.x P.z P.x_survivor P.z_survivor

/-- The public mixed-control gate pullback, split into ordinary and reverse-control
coordinate blocks. -/
def mixedControlBackward {w a b : ℕ} (split : Word w ≃+ Word a × Word b)
    (x : Fin 4 → Word w) (j : Fin 4) : Word w :=
  split.symm (transversalBackward (fun k => (split (x k)).1) j,
    transversalBackwardReverse (fun k => (split (x k)).2) j)

/-- Apply Hadamard to just the public reverse-control coordinates on all four copies.
The rest of the physical basis is left fixed. -/
noncomputable def mixedFourWalsh {w a b : ℕ} (split : Word w ≃+ Word a × Word b)
    (ψ : (Fin 4 → Word w) → ℂ) (x : Fin 4 → Word w) : ℂ :=
  fourWalsh (fun y => ψ (fun j => split.symm ((split (x j)).1, y j))) (fun j => (split (x j)).2)

/-- The whole mixed-control circuit becomes the ordinary transversal circuit in
the public common frame. The vector may correlate every coordinate and copy. -/
theorem mixedFourWalsh_control_covariance {w a b : ℕ} (split : Word w ≃+ Word a × Word b)
    (ψ : (Fin 4 → Word w) → ℂ) (x : Fin 4 → Word w) :
    mixedFourWalsh split (ψ ∘ mixedControlBackward split) x =
      mixedFourWalsh split ψ (transversalBackward x) := by
  let z := fun j => (split (x j)).1
  let p := fun j => (split (x j)).2
  let χ := fun y : Fin 4 → Word b => ψ (fun j => split.symm (transversalBackward z j, y j))
  have hLeft :
      (fun y : Fin 4 → Word b =>
        (ψ ∘ mixedControlBackward split) (fun j => split.symm ((split (x j)).1, y j))) =
        χ ∘ transversalBackwardReverse := by
    funext y
    apply congrArg ψ
    funext j
    simp [mixedControlBackward, z]
  have hZ (j : Fin 4) : (split (transversalBackward x j)).1 = transversalBackward z j := by
    fin_cases j <;> simp [transversalBackward, z]
  have hP (j : Fin 4) : (split (transversalBackward x j)).2 = transversalBackward p j := by
    fin_cases j <;> simp [transversalBackward, p]
  unfold mixedFourWalsh
  rw [hLeft]
  change fourWalsh (χ ∘ transversalBackwardReverse) p =
    fourWalsh (fun y => ψ (fun j => split.symm ((split (transversalBackward x j)).1, y j)))
      (fun j => (split (transversalBackward x j)).2)
  rw [fourWalsh_reverseControl_covariance]
  simp only [hZ, hP, χ]

private theorem bool_true_of_not_false {x : Bool} (h : ¬ x = false) : x = true := by
  cases x <;> simp_all

/-- Split a physical computational basis according to a public bit pattern. -/
noncomputable def publicFrameSplit {w : ℕ} (pattern : Fin w → Bool) :
    Word w ≃+ Word (Fintype.card {j // pattern j = false}) × Word (Fintype.card {j // pattern j = true}) where
  toFun x :=
    (fun j => x ((Fintype.equivFin {k // pattern k = false}).symm j).1,
     fun j => x ((Fintype.equivFin {k // pattern k = true}).symm j).1)
  invFun x j :=
    if hj : pattern j = false then
      x.1 (Fintype.equivFin {k // pattern k = false} ⟨j, hj⟩)
    else x.2 (Fintype.equivFin {k // pattern k = true} ⟨j, bool_true_of_not_false hj⟩)
  left_inv x := by
    funext j
    by_cases hj : pattern j = false <;> simp [hj]
  right_inv x := by
    apply Prod.ext <;> funext j
    · have h := ((Fintype.equivFin {k // pattern k = false}).symm j).property
      simp [h]
    · have h := ((Fintype.equivFin {k // pattern k = true}).symm j).property
      simp [h]
  map_add' _ _ := rfl

/-- The physically indexed CNOT pullback selects the reverse controls exactly on
coordinates marked by the public basis pattern. -/
theorem mixedControlBackward_publicFrame_coordinate {w : ℕ} (pattern : Fin w → Bool)
    (x : Fin 4 → Word w) (copy : Fin 4) (j : Fin w) :
    mixedControlBackward (publicFrameSplit pattern) x copy j =
      if pattern j then transversalBackwardReverse x copy j else transversalBackward x copy j := by
  by_cases hj : pattern j = false
  · fin_cases copy <;> simp [mixedControlBackward, publicFrameSplit, hj, transversalBackward]
  · have ht := bool_true_of_not_false hj
    fin_cases copy <;> simp [mixedControlBackward, publicFrameSplit, ht, transversalBackwardReverse]

private theorem publicFrameSplit_dot {w : ℕ} (pattern : Fin w → Bool) (x y : Word w) :
    x ⬝ᵥ y = (publicFrameSplit pattern x).1 ⬝ᵥ (publicFrameSplit pattern y).1 +
      (publicFrameSplit pattern x).2 ⬝ᵥ (publicFrameSplit pattern y).2 := by
  let q := Equiv.subtypeEquivRight (fun j : Fin w => show pattern j = true ↔ ¬ pattern j = false from
    ⟨fun h => by simp [h], bool_true_of_not_false⟩)
  let l := (Fintype.equivFin {j // pattern j = false}).symm
  let r := (Fintype.equivFin {j // pattern j = true}).symm.trans q
  let e := (l.sumCongr r).trans (Equiv.sumCompl (fun j => pattern j = false))
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun j => x j * y j), Fintype.sum_sum_type]
  rfl

/-- Split-frame conjugation exchanges the phase and shift masks on the marked
coordinates, leaving all other coordinates in their original basis. -/
noncomputable def publicFrameMaskSwap {w : ℕ} (pattern : Fin w → Bool) (a z : Word w) : Word w × Word w :=
  let e := publicFrameSplit pattern
  (e.symm ((e a).1, (e z).2), e.symm ((e z).1, (e a).2))

/-- Partial Hadamard on a single live whole pair. -/
noncomputable def mixedSingleWalsh {w a b : ℕ} (split : Word w ≃+ Word a × Word b)
    (ψ : Word w → ℂ) (x : Word w) : ℂ :=
  binaryWalsh (fun y => ψ (split.symm ((split x).1, y))) (split x).2

/-- A product of four whole-copy inputs transforms one copy at a time. Each
factor may already be entangled across the entire gadget pair. -/
theorem mixedFourWalsh_product {w a b : ℕ} (split : Word w ≃+ Word a × Word b)
    (ψ : Fin 4 → Word w → ℂ) (x : Fin 4 → Word w) :
    mixedFourWalsh split (fun y => ∏ j : Fin 4, ψ j (y j)) x =
      ∏ j : Fin 4, mixedSingleWalsh split (ψ j) (x j) := by
  unfold mixedFourWalsh mixedSingleWalsh fourWalsh binaryWalsh
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, PauliBinary.sign_add]
  ring

private theorem walsh_const_smul {n : ℕ} (ψ : Word n → ℂ) (s : ℂ) (y : Word n) :
    binaryWalsh (fun x => s * ψ x) y = s * binaryWalsh ψ y := by
  unfold binaryWalsh
  have h (x : Word n) : PauliBinary.sign (y ⬝ᵥ x) * (s * ψ x) =
      s * (PauliBinary.sign (y ⬝ᵥ x) * ψ x) := by ring
  simp only [h, ← Finset.mul_sum]
  ring

/-- Arbitrary Pauli labels in the public mixed frame transform by the announced
coordinatewise swap, up to a scalar of unit modulus. -/
theorem mixedSingleWalsh_publicFrame_pauli {w : ℕ} (pattern : Fin w → Bool)
    (a z : Word w) (ψ : Word w → ℂ) (x : Word w) :
    let e := publicFrameSplit pattern
    let q := publicFrameMaskSwap pattern a z
    mixedSingleWalsh e (fun y => PauliBinary.sign (z ⬝ᵥ (y + a)) * ψ (y + a)) x =
      PauliBinary.sign ((e z).2 ⬝ᵥ (e a).2) *
        (PauliBinary.sign (q.2 ⬝ᵥ (x + q.1)) * mixedSingleWalsh e ψ (x + q.1)) := by
  dsimp only
  let e := publicFrameSplit pattern
  let q := publicFrameMaskSwap pattern a z
  let c := PauliBinary.sign ((e z).1 ⬝ᵥ ((e x).1 + (e a).1))
  let f := fun u => ψ (e.symm ((e x).1 + (e a).1, u))
  have he (u : Word (Fintype.card {j // pattern j = true})) :
      e.symm ((e x).1, u) + a = e.symm ((e x).1 + (e a).1, u + (e a).2) := by
    apply e.injective
    simp only [map_add, AddEquiv.apply_symm_apply]
    rfl
  have hArg (u : Word (Fintype.card {j // pattern j = true})) :
      PauliBinary.sign (z ⬝ᵥ (e.symm ((e x).1, u) + a)) * ψ (e.symm ((e x).1, u) + a) =
        c * (PauliBinary.sign ((e z).2 ⬝ᵥ (u + (e a).2)) * f (u + (e a).2)) := by
    rw [he, publicFrameSplit_dot pattern]
    change PauliBinary.sign ((e z).1 ⬝ᵥ (e (e.symm _)).1 + (e z).2 ⬝ᵥ (e (e.symm _)).2) * _ = _
    rw [e.apply_symm_apply, PauliBinary.sign_add, mul_assoc]
  have hX : e (x + q.1) = ((e x).1 + (e a).1, (e x).2 + (e z).2) := by
    simp only [map_add, q, publicFrameMaskSwap, e, AddEquiv.apply_symm_apply]
    rfl
  have hZ : e q.2 = ((e z).1, (e a).2) := e.apply_symm_apply _
  unfold mixedSingleWalsh
  change binaryWalsh (fun u => PauliBinary.sign (z ⬝ᵥ (e.symm ((e x).1, u) + a)) *
    ψ (e.symm ((e x).1, u) + a)) (e x).2 =
      PauliBinary.sign ((e z).2 ⬝ᵥ (e a).2) *
        (PauliBinary.sign (q.2 ⬝ᵥ (x + q.1)) *
          binaryWalsh (fun u => ψ (e.symm ((e (x + q.1)).1, u))) (e (x + q.1)).2)
  simp only [hArg, walsh_const_smul, binaryWalsh_xz]
  rw [publicFrameSplit_dot pattern]
  change _ = PauliBinary.sign ((e z).2 ⬝ᵥ (e a).2) *
    (PauliBinary.sign ((e q.2).1 ⬝ᵥ (e (x + q.1)).1 + (e q.2).2 ⬝ᵥ (e (x + q.1)).2) * _)
  rw [hX, hZ]
  simp only [c, f, ← mul_assoc, ← PauliBinary.sign_add]
  congr 2
  simp only [dotProduct_add]
  rw [dotProduct_comm (e z).2 (e a).2, dotProduct_comm (e x).2 (e a).2]
  let c₀ := (e z).1 ⬝ᵥ (e x).1 + (e z).1 ⬝ᵥ (e a).1
  let t := (e a).2 ⬝ᵥ (e z).2
  let r := (e a).2 ⬝ᵥ (e x).2
  have ht : t + t = 0 := (by decide : ∀ b : ZMod 2, b + b = 0) t
  have hc : t + (r + t) = r := by
    calc
      _ = r + (t + t) := by abel
      _ = r := by rw [ht, add_zero]
  change c₀ + r = t + (c₀ + (r + t))
  calc
    _ = c₀ + (t + (r + t)) := by rw [hc]
    _ = _ := by abel

/-- The schedule of reverse controls and complementary measurements refers only
to the physical endpoint and public target. -/
def gadgetPublicPattern {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (targetH : Bool) (j : Fin w) : Bool :=
  gadgetEndpointUsesX targetH (layout.symm j).1

/-- The common trap permutation only reindexes the wires within each endpoint. -/
def gadgetPermuteEndpoints {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (π : Equiv.Perm (Fin (Block v))) : GadgetEndpoint m × Fin (Block v) ≃ Fin w :=
  ((Equiv.refl (GadgetEndpoint m)).prodCongr π).trans layout

theorem gadgetPublicPattern_permuteEndpoints {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (π : Equiv.Perm (Fin (Block v))) (targetH : Bool) :
    gadgetPublicPattern (gadgetPermuteEndpoints layout π) targetH = gadgetPublicPattern layout targetH := by
  funext j
  rfl

theorem gadgetPublicPattern_slot_coordinate {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (slot : GadgetSlot m) (side : Fin 2) (j : Fin (Block v)) :
    gadgetPublicPattern layout targetH (gadgetSlotCoordinates layout secret
      (slot, finProdFinEquiv (side, j))) = gadgetEndpointUsesX targetH (slot, side) := by
  let e : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v) := finProdFinEquiv
  let p := e.symm (e (side, j))
  change gadgetEndpointUsesX targetH
    (layout.symm (layout (gadgetEndpointLayout secret (slot, p.1), p.2))).1 = _
  rw [Equiv.symm_apply_apply, gadgetEndpointUsesX_layout]
  exact congrArg (fun q : Fin 2 × Fin (Block v) => gadgetEndpointUsesX targetH (slot, q.1))
    (e.symm_apply_apply (side, j))

/-- Return the common-frame byproduct to the physical coordinate basis. Its
definition uses only the public pattern and the fixed ciphertext masks. -/
noncomputable def gadgetPhysicalByproduct {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (targetH : Bool) (i : Fin 4)
    (P : MeasuredPaulis w) : Word w × Word w :=
  let q := replacementLabels i P.x P.z
  publicFrameMaskSwap (gadgetPublicPattern layout targetH) q.1 q.2

theorem gadgetPhysicalByproduct_permuteEndpoints {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (π : Equiv.Perm (Fin (Block v)))
    (targetH : Bool) (i : Fin 4) (P : MeasuredPaulis w) :
    gadgetPhysicalByproduct (gadgetPermuteEndpoints layout π) targetH i P =
      gadgetPhysicalByproduct layout targetH i P := by
  simp only [gadgetPhysicalByproduct, gadgetPublicPattern_permuteEndpoints]

end QSampVerif.Distillation
