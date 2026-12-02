import Theorems.Lem_QSampVerif_TriorthogonalSyndromeExtraction

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary
open scoped Matrix Classical

abbrev OuterBlockLabels := Fin 3 → Physical
abbrev AccusedLabels := Fin 3 → ZMod 2
abbrev OtherLabels (i : Fin 14) := Fin 3 → {j : Fin 14 // j ≠ i} → ZMod 2

/-- Split the selected coordinate from the remainder of all three outer blocks. -/
def accusedSplit (i : Fin 14) : OuterBlockLabels ≃ AccusedLabels × OtherLabels i :=
  (Equiv.piCongrRight (fun _ : Fin 3 => Equiv.funSplitAt i (ZMod 2))).trans
    (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ZMod 2) (fun _ => {j : Fin 14 // j ≠ i} → ZMod 2))

private theorem accusedSplit_fst (i : Fin 14) (p : OuterBlockLabels) (r : Fin 3) :
    (accusedSplit i p).1 r = p r i := rfl

private theorem accusedSplit_snd (i : Fin 14) (p : OuterBlockLabels) (r : Fin 3)
    (j : {j : Fin 14 // j ≠ i}) : (accusedSplit i p).2 r j = p r j := rfl

private theorem accusedSplit_symm_selected (i : Fin 14) (u : AccusedLabels)
    (w : OtherLabels i) (r : Fin 3) : (accusedSplit i).symm (u, w) r i = u r := by
  exact congrFun (congrArg Prod.fst ((accusedSplit i).apply_symm_apply (u, w))) r

private theorem accusedSplit_symm_other (i : Fin 14) (u : AccusedLabels)
    (w : OtherLabels i) (r : Fin 3) (j : {j : Fin 14 // j ≠ i}) :
    (accusedSplit i).symm (u, w) r j = w r j := by
  exact congrFun (congrFun (congrArg Prod.snd ((accusedSplit i).apply_symm_apply (u, w))) r) j

/-- Reduced density on the three selected physical bits and an arbitrary reference. -/
noncomputable def accusedDensity {Ref : Type*} (i : Fin 14) (φ : OuterBlockLabels → Ref → ℂ)
    (u v : AccusedLabels) (r s : Ref) : ℂ :=
  ∑ w : OtherLabels i, φ ((accusedSplit i).symm (u, w)) r *
    star (φ ((accusedSplit i).symm (v, w)) s)

/-- Reduced density on the reference, without any selected physical bits. -/
noncomputable def referenceDensity {Ref : Type*} (φ : OuterBlockLabels → Ref → ℂ) (r s : Ref) : ℂ :=
  ∑ p, φ p r * star (φ p s)

private theorem orthogonalFixedRest {Ref : Type*} (i : Fin 14) (φ : OuterBlockLabels → Ref → ℂ)
    (hZ : ∀ p (s : Ref), (∃ b, zCheckSyndrome (p b) ≠ 0) → φ p s = 0)
    (u v : AccusedLabels) (h : u ≠ v) (r s : Ref) :
    accusedDensity i φ u v r s = 0 := by
  unfold accusedDensity
  apply Finset.sum_eq_zero
  intro w _
  let a := (accusedSplit i).symm (u, w)
  let b := (accusedSplit i).symm (v, w)
  have hb0 : ∃ k, u k ≠ v k := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨k, hk⟩ := hb0
  let c := selectedZ i
  have hd : a k + b k = Pi.single i (u k + v k) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply, Pi.single_eq_same]
      change (accusedSplit i).symm (u, w) k i + (accusedSplit i).symm (v, w) k i = _
      rw [accusedSplit_symm_selected, accusedSplit_symm_selected]
    · have hjj : j ≠ i := hj
      simp only [Pi.add_apply, Pi.single_eq_of_ne hj]
      change (accusedSplit i).symm (u, w) k j +
        (accusedSplit i).symm (v, w) k j = 0
      rw [accusedSplit_symm_other i u w k ⟨j, hjj⟩, accusedSplit_symm_other i v w k ⟨j, hjj⟩]
      have h2 (x : ZMod 2) : x + x = 0 := by decide +revert
      exact h2 _
  have hrecon : zCheckSyndrome (a k) c + zCheckSyndrome (b k) c = u k + v k := by
    change (zCheck c ⬝ᵥ a k) + (zCheck c ⬝ᵥ b k) = _
    rw [← dotProduct_add, hd]
    exact (singleCoordinateSyndrome i (u k + v k) 0).1 c |>.trans (by
      rw [(selectedZ_correct i).1, one_mul])
  by_cases ha : zCheckSyndrome (a k) = 0
  · by_cases hb : zCheckSyndrome (b k) = 0
    · have ha0 := congrFun ha c
      have hb0 := congrFun hb c
      change zCheckSyndrome (a k) c = 0 at ha0
      change zCheckSyndrome (b k) c = 0 at hb0
      rw [ha0, hb0, add_zero] at hrecon
      have hz (p q : ZMod 2) : p + q = 0 → p = q := by decide +revert
      exact (hk (hz _ _ hrecon.symm)).elim
    · have hs := hZ b s ⟨k, hb⟩
      change φ a r * star (φ b s) = 0
      simp [hs]
  · have hr := hZ a r ⟨k, ha⟩
    change φ a r * star (φ b s) = 0
    simp [hr]

private theorem xCheckShift_single (i : Fin 14) (z : ZMod 2) :
    xCheckShift (Pi.single (selectedX i) z) i = z := by
  simp [xCheckShift, Pi.single_apply, ite_mul, (selectedX_correct i).1]

/-- The diagonal of the selected-coordinate marginal is uniform. Shifting each block
by an appropriate visible X check gives a bijection on the discarded rest labels. -/
theorem accusedDensity_diag_eq {Ref : Type*} (i : Fin 14) (φ : OuterBlockLabels → Ref → ℂ)
    (hX : ∀ p (x : Fin 3 → Check) r, φ (fun k => p k + xCheckShift (x k)) r = φ p r)
    (u v : AccusedLabels) (r s : Ref) :
    accusedDensity i φ u u r s = accusedDensity i φ v v r s := by
  let x (k : Fin 3) : Check := Pi.single (selectedX i) (u k + v k)
  let shift (k : Fin 3) (j : {j : Fin 14 // j ≠ i}) := xCheckShift (x k) j
  let e := Equiv.addRight shift
  unfold accusedDensity
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro w _
  have he : (accusedSplit i).symm (v, e w) =
      (fun k => ((accusedSplit i).symm (u, w) k) + xCheckShift (x k)) := by
    funext k j
    by_cases hj : j = i
    · subst j
      change (accusedSplit i).symm (v, e w) k i =
        (accusedSplit i).symm (u, w) k i + xCheckShift (Pi.single (selectedX i) (u k + v k)) i
      rw [accusedSplit_symm_selected, accusedSplit_symm_selected, xCheckShift_single]
      have h (a b : ZMod 2) : b = a + (a + b) := by decide +revert
      exact h _ _
    · change (accusedSplit i).symm (v, e w) k j =
        (accusedSplit i).symm (u, w) k j + xCheckShift (x k) j
      rw [accusedSplit_symm_other i v (e w) k ⟨j, hj⟩, accusedSplit_symm_other i u w k ⟨j, hj⟩]
      rfl
  change _ = φ ((accusedSplit i).symm (v, e w)) r * star (φ ((accusedSplit i).symm (v, e w)) s)
  rw [he, hX, hX]

/-- Every selected coordinate triple is maximally mixed and uncorrelated with the
reference, even for encoded inputs entangled among the three outer blocks. -/
theorem accusedDensity_maximallyMixed {Ref : Type*} (i : Fin 14) (φ : OuterBlockLabels → Ref → ℂ)
    (hX : ∀ p (x : Fin 3 → Check) r, φ (fun k => p k + xCheckShift (x k)) r = φ p r)
    (hZ : ∀ p (s : Ref), (∃ b, zCheckSyndrome (p b) ≠ 0) → φ p s = 0)
    (u v : AccusedLabels) (r s : Ref) :
    accusedDensity i φ u v r s =
      if u = v then (8 : ℂ)⁻¹ * referenceDensity φ r s else 0 := by
  by_cases hu : u = v
  · subst v
    rw [if_pos rfl]
    have hm : referenceDensity φ r s = (8 : ℂ) * accusedDensity i φ u u r s := by
      unfold referenceDensity
      rw [← Equiv.sum_comp (accusedSplit i).symm, Fintype.sum_prod_type]
      change (∑ v : AccusedLabels, accusedDensity i φ v v r s) = _
      simp_rw [accusedDensity_diag_eq i φ hX _ u r s]
      simp [AccusedLabels, ZMod.card]
    rw [hm]
    ring
  · rw [if_neg hu]
    exact orthogonalFixedRest i φ hZ u v hu r s

private def asBlocks {A : Type*} (p : Fin 3 → A) : Blocks A := (p 0, p 1, p 2)

/-- The actual three-block encoding from the transversal proof, using coordinate notation. -/
noncomputable def nativeOuterEncoding {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : OuterBlockLabels) (r : Ref) : ℂ :=
  encodeThree ψ (asBlocks p) r

/-- Each joint outer-code word has zero Z syndrome in all three blocks. -/
theorem nativeOuterEncoding_badZ {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : OuterBlockLabels) (r : Ref) (h : ∃ b, zCheckSyndrome (p b) ≠ 0) :
    nativeOuterEncoding ψ p r = 0 := by
  obtain ⟨j, h⟩ := h
  unfold nativeOuterEncoding encodeThree
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro g _
  apply if_neg
  intro he
  have hh : p j = codeword (![l.1, l.2.1, l.2.2] j) (![g.1, g.2.1, g.2.2] j) := by
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg (fun t => t.2.1) he
    · exact congrArg (fun t => t.2.2) he
  apply h
  funext c
  rw [hh]
  exact zCheck_encodeRows c _

/-- The exact joint outer-code amplitudes are invariant under the three
independent rows of X-check translations. -/
theorem nativeOuterEncoding_shiftX {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : OuterBlockLabels) (x : Fin 3 → Check) (r : Ref) :
    nativeOuterEncoding ψ (fun k => p k + xCheckShift (x k)) r =
      nativeOuterEncoding ψ p r := by
  unfold nativeOuterEncoding encodeThree
  apply Finset.sum_congr rfl
  intro l _
  let e := Equiv.addRight (asBlocks x)
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro g _
  let s := asBlocks (fun j => xCheckShift (x j))
  change
      (if asBlocks p + s = (codeword l.1 (g.1 + x 0), codeword l.2.1 (g.2.1 + x 1),
        codeword l.2.2 (g.2.2 + x 2)) then _ else 0) =
      (if asBlocks p = (codeword l.1 g.1, codeword l.2.1 g.2.1, codeword l.2.2 g.2.2) then _ else 0)
  have h : (codeword l.1 (g.1 + x 0), codeword l.2.1 (g.2.1 + x 1), codeword l.2.2 (g.2.2 + x 2)) =
      (codeword l.1 g.1, codeword l.2.1 g.2.1, codeword l.2.2 g.2.2) + s := by
    rw [codeword_add_xCheckShift, codeword_add_xCheckShift, codeword_add_xCheckShift]
    rfl
  simp only [h, add_right_cancel_iff]

/-- The exact native 14-to-2 outer encoding has the maximally mixed three-qubit marginal
needed in the paper's refinement budget, for any selected coordinate and any reference. -/
theorem nativeOuterEncoding_accusedDensity {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (i : Fin 14) (u v : AccusedLabels) (r s : Ref) :
    accusedDensity i (nativeOuterEncoding ψ) u v r s =
      if u = v then (8 : ℂ)⁻¹ * referenceDensity (nativeOuterEncoding ψ) r s else 0 :=
  accusedDensity_maximallyMixed i (nativeOuterEncoding ψ)
    (nativeOuterEncoding_shiftX ψ) (nativeOuterEncoding_badZ ψ) u v r s

end QSampVerif.TriorthogonalCCZ
