import Theorems.Lem_QSampVerif_GadgetPhysicalTree

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev Word (w : ℕ) := Fin w → ZMod 2
private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- The common-frame outer history preserves the shared whole-leaf support. -/
noncomputable def gadgetOuterCommon {w : ℕ} (pattern : Fin w → Bool) :
    {h : ℕ} → CSSOuterTree w h → CSSOuterTree w h
  | _, .leaf bad => .leaf bad
  | _, .node Q children => .node (commonFramePaulis pattern Q) (fun j => gadgetOuterCommon pattern (children j))

private theorem gadgetOuterCommon_support {w h : ℕ} (pattern : Fin w → Bool) (H : CSSOuterTree w h) :
    (gadgetOuterCommon pattern H).supportTree = H.supportTree := by
  induction H with
  | leaf _ => rfl
  | node Q children ih => simp only [gadgetOuterCommon, CSSOuterTree.supportTree, ih]

private theorem gadgetOuterCommon_root {w h : ℕ} (pattern : Fin w → Bool) (H : CSSOuterTree w h)
    (ideal : Word w → ℂ) (K : LeafOperators w h) :
    rootReplacement (gadgetTreeCommon pattern (H.instantiate ideal K)) = (gadgetOuterCommon pattern H).rootReplacement := by
  cases H with
  | leaf _ => rfl
  | node Q children =>
    simp only [CSSOuterTree.instantiate, gadgetTreeCommon, rootReplacement, CSSOuterTree.rootReplacement,
      gadgetTreeCommon_support, CSSOuterTree.instantiate_support, gadgetOuterCommon, gadgetOuterCommon_support]

/-- The single physical byproduct on the whole gadget. It uses neither the
secret endpoint order nor the trap permutation. -/
noncomputable def gadgetOuterByproduct {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (targetH : Bool) (H : CSSOuterTree w h) :
    Word w × Word w :=
  let pattern := gadgetPublicPattern layout targetH
  let q := (gadgetOuterCommon pattern H).rootReplacement
  publicFrameMaskSwap pattern q.1 q.2

theorem gadgetOuterByproduct_permuteEndpoints {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (π : Equiv.Perm (Fin (Block v)))
    (targetH : Bool) (H : CSSOuterTree w h) :
    gadgetOuterByproduct (gadgetPermuteEndpoints layout π) targetH H = gadgetOuterByproduct layout targetH H := by
  simp only [gadgetOuterByproduct, gadgetPublicPattern_permuteEndpoints]

theorem gadgetWholePairPhysical_normalized {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) :
    vectorWeight (gadgetWholePairPhysicalAmplitudes layout secret targetH) = 1 := by
  let e := publicFrameSplit (gadgetPublicPattern layout targetH)
  let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
  change vectorWeight physical = 1
  rw [← mixedSingleWalsh_weight e physical]
  have he : mixedSingleWalsh e physical = gadgetWholePairAmplitudes layout secret targetH :=
    funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x
  rw [he, gadgetWholePair_normalized]

private theorem physicalLeafWeight_joint {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (H : CSSOuterTree w h) (K : LeafOperators w h) :
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
    gadgetTreeLeafWeight layout secret targetH (H.instantiate ideal K) =
      ∑ x : LeafBasis w h, ‖(H.jointOperator K *ᵥ idealLeafTensor ideal h) x‖ ^ 2 := by
  dsimp only
  let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
  induction H with
  | leaf bad =>
    cases bad
    · change vectorWeight ideal = (∑ x : Word w, ‖((1 : Matrix (Word w) (Word w) ℂ) *ᵥ ideal) x‖ ^ 2)
      rw [Matrix.one_mulVec]
      rfl
    · rfl
  | @node h Q children ih =>
    change (∏ j : Fin 4, gadgetTreeLeafWeight layout secret targetH
      ((children j).instantiate ideal (K j))) = _
    simp only [CSSOuterTree.jointOperator_apply_node, norm_prod, ← Finset.prod_pow]
    calc
      _ = ∏ j : Fin 4, ∑ x : LeafBasis w h,
          ‖((children j).jointOperator (K j) *ᵥ idealLeafTensor ideal h) x‖ ^ 2 :=
        Finset.prod_congr rfl fun j _ => ih j (K j)
      _ = _ := Fintype.prod_sum fun j x =>
        ‖((children j).jointOperator (K j) *ᵥ idealLeafTensor ideal h) x‖ ^ 2

open Classical in
/-- The physical output of an accepted whole-gadget tree below the fault
threshold is one fixed joint Pauli translate of its ideal root. The single
joint Kraus hypothesis permits arbitrary correlations among the plaintext
refinements and all bad leaves. Its total accepted mass is at most one. -/
theorem physicalGadgetTree_correlated_density {v m w h : ℕ} {J : Type*} [Fintype J]
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (H : CSSOuterTree w h) (hCount : H.supportTree.badLeafCount < 2 ^ h)
    (K : J → LeafOperators w h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) :
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
    let T := fun a => H.instantiate ideal (K a)
    let out := fun a r => rawGadgetTreeRoot layout secret targetH (T a) r
    let kept := wordPadMatrix (gadgetOuterByproduct layout targetH H) *ᵥ ideal
    let mass := ∑ a, ∑ r : TreeReports w h, vectorWeight (out a r)
    (∀ x y, (∑ a, ∑ r : TreeReports w h, out a r x * star (out a r y)) =
      (kept x * star (kept y)) * (mass : ℂ)) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let T := fun a => H.instantiate ideal (K a)
  let out := fun a r => rawGadgetTreeRoot layout secret targetH (T a) r
  let mass := fun a => ∑ r : TreeReports w h, vectorWeight (out a r)
  have hIdeal : vectorWeight ideal = 1 := gadgetWholePairPhysical_normalized layout secret targetH
  have hSmall (a : J) : (T a).supportTree.badLeafCount < 2 ^ h := by
    change (H.instantiate ideal (K a)).supportTree.badLeafCount < 2 ^ h
    rw [CSSOuterTree.instantiate_support]
    exact hCount
  have hDyad (a : J) := (rawGadgetTreeRoot_density_below_threshold layout secret targetH (T a) (hSmall a)).1
  have hNorm := kraus_Born_contract (fun a => H.jointOperator (K a)) hKraus (idealLeafTensor ideal h)
  rw [idealLeafTensor_normalized ideal hIdeal h] at hNorm
  have hLeaf : (∑ a, gadgetTreeLeafWeight layout secret targetH (T a)) ≤ 1 :=
    (le_of_eq (Finset.sum_congr rfl fun a _ => physicalLeafWeight_joint layout secret targetH H (K a))).trans hNorm
  refine ⟨fun x y => ?_, Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun r _ => vectorWeight_nonneg _)), ?_⟩
  · rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have he := hDyad a x y
    simpa only [T, gadgetOuterCommon_root, gadgetOuterByproduct] using he
  · exact (Finset.sum_le_sum fun a _ =>
      (rawGadgetTreeRoot_density_below_threshold layout secret targetH (T a) (hSmall a)).2.2).trans hLeaf

open Classical in
/-- The fixed outer history acts by one joint ciphertext operator on the
ideal physical gadget and its auxiliary state, for every retained pad key.
The shared operator is independent of the hidden order and trap permutation
whenever the incoming outer history and residual are. -/
theorem physicalGadgetTree_correlated_ciphertext {v m w h : ℕ} {J S B : Type*}
    [Fintype J] [Fintype S] [Fintype B]
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (H : CSSOuterTree w h) (hCount : H.supportTree.badLeafCount < 2 ^ h)
    (K : J → LeafOperators w h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1)
    (A : Matrix B (Word w × S) ℂ)
    (hA : ∀ ψ, (∑ b, ‖(A *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) (aux : S → ℂ) :
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
    let T := fun a => H.instantiate ideal (K a)
    let out := fun a r => rawGadgetTreeRoot layout secret targetH (T a) r
    let q := gadgetOuterByproduct layout targetH H
    let Aout := residualWithRootPauli A q
    let mass := ∑ a, ∑ r : TreeReports w h, vectorWeight (out a r)
    (∀ ψ, (∑ b, ‖(Aout *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) ∧ 0 ≤ mass ∧ mass ≤ 1 ∧
      ∀ p : Word w × Word w,
        let branch := fun a r => A *ᵥ rootPad p (fun x => out a r x.1 * aux x.2)
        let target := Aout *ᵥ rootPad p (fun x => ideal x.1 * aux x.2)
        (∑ a, ∑ r : TreeReports w h, amplitudeDensity (branch a r)) =
          (mass : ℂ) • amplitudeDensity target := by
  dsimp only
  let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let T := fun a => H.instantiate ideal (K a)
  let out := fun a r => rawGadgetTreeRoot layout secret targetH (T a) r
  let q := gadgetOuterByproduct layout targetH H
  let kept := wordPadMatrix q *ᵥ ideal
  let Aout := residualWithRootPauli A q
  let mass := ∑ a, ∑ r : TreeReports w h, vectorWeight (out a r)
  obtain ⟨hD, hLow, hHigh⟩ := physicalGadgetTree_correlated_density layout secret targetH H hCount K hKraus
  refine ⟨residualWithRootPauli_contract A q hA, hLow, hHigh, fun p => ?_⟩
  let μ := fun r : J × TreeReports w h => out r.1 r.2
  have hDensity (x y : Word w) :
      (∑ r, μ r x * star (μ r y)) = (kept x * star (kept y)) * (mass : ℂ) := by
    rw [Fintype.sum_prod_type]
    exact hD x y
  have hMap := rootPad_density_map A p aux μ kept (mass : ℂ) hDensity
  dsimp only [μ] at hMap
  rw [Fintype.sum_prod_type] at hMap
  have hFrame : (fun x : Word w × S => kept x.1 * aux x.2) =
      rootPad q (fun x : Word w × S => ideal x.1 * aux x.2) := by
    funext x
    simp only [kept, rootPad, wordPadMatrix_apply]
    ring
  rw [hFrame, rootPad_commute, Matrix.mulVec_smul, ← residualWithRootPauli_apply] at hMap
  let target := Aout *ᵥ rootPad p (fun x : Word w × S => ideal x.1 * aux x.2)
  change (∑ a, ∑ r : TreeReports w h, amplitudeDensity (A *ᵥ rootPad p (fun x => out a r x.1 * aux x.2))) =
      (mass : ℂ) • amplitudeDensity (padCharacter q p • target) at hMap
  rw [padCharacter, amplitudeDensity_sign] at hMap
  exact hMap

end QSampVerif.Distillation
