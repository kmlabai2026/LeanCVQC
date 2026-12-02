import Theorems.Lem_QSampVerif_GadgetPhysicalOneFault

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (w : ℕ) := Fin w → ZMod 2
private abbrev Key (w : ℕ) := Word w × Word w
private abbrev Copies (w : ℕ) := Fin 4 → Word w
private abbrev Reports (w : ℕ) := Fin 3 → Word w
private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- Put the fixed outer Pauli history and arbitrary leaf faults in the public
common frame. The latent fault support is unchanged. -/
noncomputable def gadgetTreeCommon {w : ℕ} (pattern : Fin w → Bool) :
    {h : ℕ} → AcceptedCSSTree w h → AcceptedCSSTree w h
  | _, .leaf fault => .leaf (fault.map (mixedSingleWalsh (publicFrameSplit pattern)))
  | _, .node Q children => .node (commonFramePaulis pattern Q) (fun j => gadgetTreeCommon pattern (children j))

theorem gadgetTreeCommon_support {w h : ℕ} (pattern : Fin w → Bool) (T : AcceptedCSSTree w h) :
    (gadgetTreeCommon pattern T).supportTree = T.supportTree := by
  induction T with
  | leaf fault => cases fault <;> rfl
  | node Q children ih => simp only [gadgetTreeCommon, AcceptedCSSTree.supportTree, ih]

/-- The constant amplitude of the full common CSS gadget pair. -/
noncomputable def gadgetTreeScale (v m : ℕ) (targetH : Bool) : ℂ :=
  ∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)

private theorem gadgetTreeScale_normalized {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) :
    vectorWeight (cssAmplitudes (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH)) = 1 := by
  unfold gadgetTreeScale
  rw [← gadgetWholePairAmplitudes_css layout secret targetH]
  exact gadgetWholePair_normalized layout secret targetH

private theorem gadgetTreeScale_ne {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) :
    gadgetTreeScale v m targetH ≠ 0 := by
  have h := gadgetTreeScale_normalized layout secret targetH
  intro he
  simp [he, vectorWeight, cssAmplitudes] at h

/-- Each child output is represented on the physical wires, with cleaned
byproducts moved into the outer operation before its use by the next block. -/
noncomputable def framedGadgetTree {v m w h : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (T : AcceptedCSSTree w h) (r : TreeReports w h) : Word w → ℂ :=
  let pattern := gadgetPublicPattern layout targetH
  mixedSingleWalsh (publicFrameSplit pattern)
    (framedTree (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH)
      (gadgetTreeCommon pattern T) r)

/-- At the final node, execute the actual mixed-control and measured basis
circuit on the physical child vectors before recording its outer correction. -/
noncomputable def rawGadgetTreeRoot {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) : {h : ℕ} → AcceptedCSSTree w h → TreeReports w h → Word w → ℂ
  | _, .leaf fault, _ => fault.getD (gadgetWholePairPhysicalAmplitudes layout secret targetH)
  | _, .node Q children, r =>
    let e := publicFrameSplit (gadgetPublicPattern layout targetH)
    let seed := fun x : Copies w => ∏ j : Fin 4,
      framedGadgetTree layout secret targetH (children j) (r.1 j) (x j)
    acceptedGadgetPhysical layout secret targetH (pauliCopies Q.x Q.z (seed ∘ mixedControlBackward e)) r.2

/-- Rephasing from the public Pauli frame. It is fixed by the outer history
before any plaintext outcome is known. -/
noncomputable def gadgetTreeFrameSign {w : ℕ} (pattern : Fin w → Bool) :
    {h : ℕ} → AcceptedCSSTree w h → ℂ
  | _, .leaf _ => 1
  | _, .node Q _ => ∏ j : Fin 4, framePadSign pattern (Q.x j, Q.z j)

private theorem gadgetTreeFrameSign_norm {w h : ℕ} (pattern : Fin w → Bool) (T : AcceptedCSSTree w h) :
    ‖gadgetTreeFrameSign pattern T‖ = 1 := by
  cases T with
  | leaf _ => simp [gadgetTreeFrameSign]
  | node Q _ => simp only [gadgetTreeFrameSign, norm_prod, framePadSign_norm, Finset.prod_const_one]

/-- The locally correct physical replay and the CSS replay coincide at every
accepted report and for all physical leaf faults, up to the public fixed sign. -/
theorem rawGadgetTreeRoot_common {v m w h : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (T : AcceptedCSSTree w h) (r : TreeReports w h) :
    let pattern := gadgetPublicPattern layout targetH
    let e := publicFrameSplit pattern
    let c := gadgetTreeFrameSign pattern T
    mixedSingleWalsh e (rawGadgetTreeRoot layout secret targetH T r) =
      c • rawTreeRoot (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH)
        (gadgetTreeCommon pattern T) r := by
  dsimp only
  let pattern := gadgetPublicPattern layout targetH
  let e := publicFrameSplit pattern
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  cases T with
  | leaf fault =>
    cases fault with
    | none =>
      simp only [rawGadgetTreeRoot, gadgetTreeCommon, gadgetTreeFrameSign, rawTreeRoot,
        Option.map_none, Option.getD_none, one_smul]
      exact (funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x).trans
        (gadgetWholePairAmplitudes_css layout secret targetH)
    | some f => simp [rawGadgetTreeRoot, gadgetTreeCommon, gadgetTreeFrameSign, rawTreeRoot]
  | node Q children =>
    let seed := fun x : Copies w => ∏ j : Fin 4,
      framedGadgetTree layout secret targetH (children j) (r.1 j) (x j)
    let framed := fun j => framedTree V s (gadgetTreeCommon pattern (children j)) (r.1 j)
    let c := ∏ j : Fin 4, framePadSign pattern (Q.x j,Q.z j)
    let ψ := pauliCopies Q.x Q.z (seed ∘ mixedControlBackward e)
    let P := commonFramePaulis pattern Q
    have h1 : mixedFourWalsh e seed = fun y => ∏ j : Fin 4, framed j (y j) := by
      funext x
      rw [show seed = (fun y : Copies w => ∏ j : Fin 4,
        framedGadgetTree layout secret targetH (children j) (r.1 j) (y j)) from rfl, mixedFourWalsh_product]
      exact Finset.prod_congr rfl fun j _ =>
        congrFun (mixedSingleWalsh_involutive e (framed j)) (x j)
    have h2 : mixedFourWalsh e (seed ∘ mixedControlBackward e) =
        (mixedFourWalsh e seed) ∘ transversalBackward :=
      funext fun x => mixedFourWalsh_control_covariance e seed x
    have h3 : mixedFourWalsh e ψ =
        c • pauliCopies P.x P.z ((fun y => ∏ j : Fin 4, framed j (y j)) ∘ transversalBackward) := by
      have h := mixedFourWalsh_wordPad pattern Q.x Q.z (seed ∘ mixedControlBackward e)
      change mixedFourWalsh e ψ =
        c • pauliCopies P.x P.z (mixedFourWalsh e (seed ∘ mixedControlBackward e)) at h
      rw [h2,h1] at h
      exact h
    funext x
    have hr := acceptedGadgetPhysical_frame layout secret targetH ψ r.2 x
    change mixedSingleWalsh e (acceptedGadgetPhysical layout secret targetH ψ r.2) x =
      (c • acceptedNode V P framed r.2) x
    rw [show mixedSingleWalsh e (acceptedGadgetPhysical layout secret targetH ψ r.2) x =
      acceptedGadgetCommonFrame layout secret targetH (mixedFourWalsh e ψ) x r.2 from hr,
      h3, acceptedCommonFrame_smul, acceptedGadgetCommonFrame_eq]
    rfl

/-- At every intermediate node, the actual physical accepted output and its
framed recursive representation differ only by the recorded fixed Pauli
when the parent is cleaned, and by a unit phase. -/
theorem rawGadgetTreeRoot_node_frame {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (Q : MeasuredPaulis w) (children : Fin 4 → AcceptedCSSTree w h)
    (r : TreeReports w (h + 1)) :
    let T := AcceptedCSSTree.node Q children
    let p := gadgetPublicPattern layout targetH
    let H := gadgetTreeCommon p T
    let q := rootReplacement H
    let c := gadgetTreeFrameSign p T
    let framed := framedGadgetTree layout secret targetH T r
    rawGadgetTreeRoot layout secret targetH T r =
      if H.supportTree.rootBad then c • framed else
        (c * framePadSign p q) • (wordPadMatrix (publicFrameMaskSwap p q.1 q.2) *ᵥ framed) := by
  dsimp only
  let T := AcceptedCSSTree.node Q children
  let p := gadgetPublicPattern layout targetH
  let e := publicFrameSplit p
  let H := gadgetTreeCommon p T
  let G := fun j => gadgetTreeCommon p (children j)
  let P := commonFramePaulis p Q
  let bad := fun j => (G j).supportTree.rootBad
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  let states := fun j => framedTree V s (G j) (r.1 j)
  let q := replacementLabels (selectedBadChild bad) P.x P.z
  let c := gadgetTreeFrameSign p T
  let framed := framedNode V s P bad states r.2
  let out := rawGadgetTreeRoot layout secret targetH T r
  change out = if parentBad bad then c • mixedSingleWalsh e framed else
    (c * framePadSign p q) • (wordPadMatrix (publicFrameMaskSwap p q.1 q.2) *ᵥ mixedSingleWalsh e framed)
  have he : mixedSingleWalsh e out = c • acceptedNode V P states r.2 :=
    rawGadgetTreeRoot_common layout secret targetH T r
  by_cases hBad : parentBad bad = true
  · rw [if_pos hBad]
    have hEq : framed = acceptedNode V P states r.2 := by simp [framed, framedNode, hBad]
    rw [← hEq] at he
    have ht := congrArg (mixedSingleWalsh e) he
    rwa [mixedSingleWalsh_involutive, mixedSingleWalsh_smul] at ht
  · rw [if_neg hBad]
    have hFalse : parentBad bad = false := by
      cases he : parentBad bad <;> simp_all
    have hStates (j : Fin 4) (hj : bad j = false) :
        ∃ a : ℂ, states j = fun x => cssAmplitudes V s x * a :=
      framedTree_clean V s (G j) hj (r.1 j)
    have hPauli : acceptedNode V P states r.2 = wordPadMatrix q *ᵥ framed := by
      funext u
      rw [acceptedNode_clean_factor V s (gadgetTreeScale_ne layout secret targetH) P bad states hFalse
        hStates r.2 u, wordPadMatrix_apply]
      simp only [framed, framedNode, hFalse, Bool.false_eq_true, ↓reduceIte, cssWithPauli, q]
      ring
    rw [hPauli] at he
    have ht := congrArg (mixedSingleWalsh e) he
    rwa [mixedSingleWalsh_involutive, mixedSingleWalsh_smul, mixedSingleWalsh_wordPad, smul_smul] at ht

/-- Acceptance mass in the physical measurement basis equals the common
replay's mass and is bounded by the original leaf tensor weight. -/
theorem rawGadgetTreeRoot_physical_mass {v m w h : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (T : AcceptedCSSTree w h) :
    let H := gadgetTreeCommon (gadgetPublicPattern layout targetH) T
    let V := gadgetWholePairSpace layout secret targetH
    let s := gadgetTreeScale v m targetH
    (∑ r : TreeReports w h, vectorWeight (rawGadgetTreeRoot layout secret targetH T r)) =
      treeMass V s H ∧ treeMass V s H ≤ leafMass V s H := by
  dsimp only
  let pattern := gadgetPublicPattern layout targetH
  let H := gadgetTreeCommon pattern T
  let e := publicFrameSplit pattern
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  have hs : s ≠ 0 := gadgetTreeScale_ne layout secret targetH
  refine ⟨?_, treeMass_le_leafMass V s hs H⟩
  rw [← rawTreeRoot_mass_eq V s hs H]
  apply Finset.sum_congr rfl
  intro r _
  have he := rawGadgetTreeRoot_common layout secret targetH T r
  change mixedSingleWalsh e (rawGadgetTreeRoot layout secret targetH T r) =
    gadgetTreeFrameSign pattern T • rawTreeRoot V s H r at he
  rw [← mixedSingleWalsh_weight e (rawGadgetTreeRoot layout secret targetH T r), he]
  simp only [vectorWeight, Pi.smul_apply, smul_eq_mul, norm_mul, gadgetTreeFrameSign_norm, one_mul]

/-- Fewer than (2^h) faulty whole gadget pairs leave a fixed physical Pauli
translate of the ideal root on every accepted plaintext report. The byproduct
uses the public pattern and shared outer history. -/
theorem rawGadgetTreeRoot_below_threshold {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (T : AcceptedCSSTree w h) (hCount : T.supportTree.badLeafCount < 2 ^ h) (r : TreeReports w h) :
    let pattern := gadgetPublicPattern layout targetH
    let q := rootReplacement (gadgetTreeCommon pattern T)
    let physicalQ := publicFrameMaskSwap pattern q.1 q.2
    ∃ c : ℂ, ∀ u, rawGadgetTreeRoot layout secret targetH T r u =
      (wordPadMatrix physicalQ *ᵥ gadgetWholePairPhysicalAmplitudes layout secret targetH) u * c := by
  dsimp only
  let pattern := gadgetPublicPattern layout targetH
  let H := gadgetTreeCommon pattern T
  let e := publicFrameSplit pattern
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  let q := rootReplacement H
  let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let common := gadgetWholePairAmplitudes layout secret targetH
  have hFrame : mixedSingleWalsh e physical = common :=
    funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x
  have hReturn : mixedSingleWalsh e common = physical := by
    rw [← hFrame, mixedSingleWalsh_involutive]
  have hd : H.supportTree.badLeafCount < 2 ^ h := by
    change (gadgetTreeCommon pattern T).supportTree.badLeafCount < 2 ^ h
    rw [gadgetTreeCommon_support]
    exact hCount
  obtain ⟨d, hd⟩ := rawTreeRoot_below_threshold V s (gadgetTreeScale_ne layout secret targetH) H hd r
  have hRaw : rawTreeRoot V s H r = d • (wordPadMatrix q *ᵥ common) := by
    funext u
    rw [hd u, Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply,
      show common = cssAmplitudes V s from gadgetWholePairAmplitudes_css layout secret targetH]
    change _ = d * cssWithPauli V s q.1 q.2 u
    rw [mul_comm]
  have he := rawGadgetTreeRoot_common layout secret targetH T r
  change mixedSingleWalsh e (rawGadgetTreeRoot layout secret targetH T r) =
    gadgetTreeFrameSign pattern T • rawTreeRoot V s H r at he
  rw [hRaw, smul_smul] at he
  have hBack := congrArg (mixedSingleWalsh e) he
  rw [mixedSingleWalsh_involutive, mixedSingleWalsh_smul, mixedSingleWalsh_wordPad, hReturn, smul_smul] at hBack
  refine ⟨gadgetTreeFrameSign pattern T * d * framePadSign pattern q, fun u => ?_⟩
  exact (congrFun hBack u).trans (mul_comm _ _)

private theorem wordPadMatrix_weight {w : ℕ} (q : Key w) (ψ : Word w → ℂ) :
    vectorWeight (wordPadMatrix q *ᵥ ψ) = vectorWeight ψ := by
  have hn (z : ZMod 2) : ‖PauliBinary.sign z‖ = 1 := by
    obtain h | h := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z
    all_goals simp [h]
  simp only [vectorWeight, wordPadMatrix_apply, norm_mul, hn, one_mul]
  exact Equiv.sum_comp (Equiv.addRight q.1) (fun x => ‖ψ x‖ ^ 2)

/-- Norm of the physical product of the original whole-gadget leaf amplitudes. -/
noncomputable def gadgetTreeLeafWeight {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) : {h : ℕ} → AcceptedCSSTree w h → ℝ
  | _, .leaf fault => vectorWeight (fault.getD (gadgetWholePairPhysicalAmplitudes layout secret targetH))
  | _, .node _ children => ∏ j, gadgetTreeLeafWeight layout secret targetH (children j)

private theorem gadgetTreeLeafWeight_common {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) (T : AcceptedCSSTree w h) :
    let p := gadgetPublicPattern layout targetH
    leafMass (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH)
      (gadgetTreeCommon p T) = gadgetTreeLeafWeight layout secret targetH T := by
  dsimp only
  induction T with
  | leaf fault =>
    cases fault with
    | some f =>
      exact mixedSingleWalsh_weight (publicFrameSplit (gadgetPublicPattern layout targetH)) f
    | none =>
      let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
      let e := publicFrameSplit (gadgetPublicPattern layout targetH)
      have he : mixedSingleWalsh e physical =
          cssAmplitudes (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH) :=
        (funext fun u => gadgetWholePairPhysical_to_common layout secret targetH u).trans
          (gadgetWholePairAmplitudes_css layout secret targetH)
      change vectorWeight (cssAmplitudes _ _) = vectorWeight physical
      rw [← he]
      exact mixedSingleWalsh_weight e physical
  | node Q children ih => simp only [gadgetTreeCommon, leafMass, gadgetTreeLeafWeight, ih]

/-- The sum over physical plaintext reports is exactly a single ideal root
dyad with fixed Pauli. Its scalar is the accepted mass, bounded by the product
of the original leaf weights. -/
theorem rawGadgetTreeRoot_density_below_threshold {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (T : AcceptedCSSTree w h) (hCount : T.supportTree.badLeafCount < 2 ^ h) :
    let p := gadgetPublicPattern layout targetH
    let q := rootReplacement (gadgetTreeCommon p T)
    let physicalQ := publicFrameMaskSwap p q.1 q.2
    let kept := wordPadMatrix physicalQ *ᵥ gadgetWholePairPhysicalAmplitudes layout secret targetH
    let mass := ∑ r : TreeReports w h, vectorWeight (rawGadgetTreeRoot layout secret targetH T r)
    (∀ x y, (∑ r : TreeReports w h,
      rawGadgetTreeRoot layout secret targetH T r x * star (rawGadgetTreeRoot layout secret targetH T r y)) =
      (kept x * star (kept y)) * (mass : ℂ)) ∧
      0 ≤ mass ∧ mass ≤ gadgetTreeLeafWeight layout secret targetH T := by
  dsimp only
  let p := gadgetPublicPattern layout targetH
  let q := rootReplacement (gadgetTreeCommon p T)
  let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let kept := wordPadMatrix (publicFrameMaskSwap p q.1 q.2) *ᵥ physical
  let out := rawGadgetTreeRoot layout secret targetH T
  let mass := ∑ r : TreeReports w h, vectorWeight (out r)
  have hPhysical : vectorWeight physical = 1 := by
    rw [← mixedSingleWalsh_weight (publicFrameSplit p) physical]
    have he : mixedSingleWalsh (publicFrameSplit p) physical = gadgetWholePairAmplitudes layout secret targetH :=
      funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x
    rw [he, gadgetWholePair_normalized]
  have hKept : vectorWeight kept = 1 := (wordPadMatrix_weight _ _).trans hPhysical
  choose coeff hCoeff using rawGadgetTreeRoot_below_threshold layout secret targetH T hCount
  have hOut (r : TreeReports w h) (x : Word w) : out r x = kept x * coeff r := hCoeff r x
  have hB : mass = ∑ r, ‖coeff r‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [vectorWeight, hOut, norm_mul, mul_pow, ← Finset.sum_mul]
    change vectorWeight kept * ‖coeff r‖ ^ 2 = _
    rw [hKept, one_mul]
  have hCap : mass ≤ gadgetTreeLeafWeight layout secret targetH T := by
    obtain ⟨he, hLe⟩ := rawGadgetTreeRoot_physical_mass layout secret targetH T
    rw [← gadgetTreeLeafWeight_common]
    exact he.le.trans hLe
  refine ⟨fun x y => ?_, Finset.sum_nonneg (fun _ _ => vectorWeight_nonneg _), hCap⟩
  change (∑ r : TreeReports w h, out r x * star (out r y)) = (kept x * star (kept y)) * (mass : ℂ)
  rw [hB, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [hOut r x, hOut r y, star_mul]
  have hs : coeff r * star (coeff r) = (‖coeff r‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hs]
  ring

end QSampVerif.Distillation
