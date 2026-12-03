import Theorems.Lem_QSampVerif_CCZPacketBankLayout

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open scoped Matrix Kronecker Classical

/-- A rerouting between two partitioned packet banks keeps the exact
independent pad on each original packet in its new address. -/
theorem packetBankPadMatrix_route {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] {v : ℕ} (π : Equiv.Perm (Positions v))
    (e : I ⊕ J ≃ K ⊕ L)
    (p : I → Pad (Positions v)) (q : J → Pad (Positions v)) :
    let old := Sum.elim p q
    let new := old ∘ e.symm
    let move := fun a : (K → Report v) × (L → Report v) =>
      ((Sum.elim a.1 a.2 ∘ e) ∘ Sum.inl,(Sum.elim a.1 a.2 ∘ e) ∘ Sum.inr)
    (packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q).submatrix move move =
      packetBankPadMatrix π (new ∘ Sum.inl) ⊗ₖ packetBankPadMatrix π (new ∘ Sum.inr) := by
  dsimp only
  let old := Sum.elim p q
  let new := old ∘ e.symm
  let E₁ := Equiv.sumArrowEquivProdArrow I J (Report v)
  let E₂ := Equiv.sumArrowEquivProdArrow K L (Report v)
  let move := fun a : (K → Report v) × (L → Report v) =>
    ((Sum.elim a.1 a.2 ∘ e) ∘ Sum.inl,(Sum.elim a.1 a.2 ∘ e) ∘ Sum.inr)
  have hm (a : (K → Report v) × (L → Report v)) : E₁.symm (move a) = (E₂.symm a) ∘ e := by
    funext k
    cases k <;> rfl
  have h₁ : (packetBankPadMatrix π old).submatrix E₁.symm E₁.symm =
      packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q :=
    packetBankPadMatrix_tensor π old
  have h₂ : (packetBankPadMatrix π new).submatrix E₂.symm E₂.symm =
      packetBankPadMatrix π (new ∘ Sum.inl) ⊗ₖ packetBankPadMatrix π (new ∘ Sum.inr) :=
    packetBankPadMatrix_tensor π new
  rw [← h₁, ← h₂]
  rw [← packetBankPadMatrix_relabel e.symm π old]
  ext a b
  change packetBankPadMatrix π old (E₁.symm (move a)) (E₁.symm (move b)) =
    packetBankPadMatrix π old ((E₂.symm a) ∘ e) ((E₂.symm b) ∘ e)
  rw [hm,hm]

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode GardenHose
open scoped Matrix Kronecker Classical

private abbrev Remaining {n : ℕ} (select : Fin 2 ↪ Fin n) := {i : Fin n // i ∉ Set.range select}

/-- The two lower outputs keep their track order. The upper outputs occupy the
same two working addresses formerly held by the consumed inputs. -/
noncomputable def nativeControlledOutputSites {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) : Fin 4 ⊕ Remaining select ≃ Fin 2 ⊕ Fin n :=
  (((tr.trans ((Equiv.boolProdEquivSum (Fin 2)).trans (Equiv.sumComm (Fin 2) (Fin 2)))).sumCongr
    (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
    ((Equiv.refl _).sumCongr (selectedBankSplit select))

theorem nativeControlledOutputSites_lower {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 2) :
    nativeControlledOutputSites select tr (.inl (tr.symm (true,i))) = .inl i := by
  unfold nativeControlledOutputSites
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
  rfl

theorem nativeControlledOutputSites_upper {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 2) :
    nativeControlledOutputSites select tr (.inl (tr.symm (false,i))) = .inr (select i) := by
  unfold nativeControlledOutputSites
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
  rfl

theorem nativeControlledOutputSites_remaining {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (j : Remaining select) :
    nativeControlledOutputSites select tr (.inr j) = .inr j.1 := rfl

/-- The physical controlled output placement routes exactly the uncorrected
pad on its lower and selected upper endpoint packets. -/
theorem nativeControlledOutputPadMatrix_relabel {n : ℕ} {Ref : Type*}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Fin 4 → Pad (Positions v))
    (q : Remaining select → Pad (Positions v)) (T : Matrix Ref Ref ℂ) :
    let E := (loadedControlledOutputEquiv v select tr Ref).symm
    let a := trackKeys tr p true
    let b := (selectedRegister select (Pad (Positions v))).symm (trackKeys tr p false,q)
    (packetBankPadMatrix π p ⊗ₖ (packetBankPadMatrix π q ⊗ₖ T)).submatrix E E =
      packetBankPadMatrix π a ⊗ₖ (packetBankPadMatrix π b ⊗ₖ T) := by
  dsimp only
  let site := nativeControlledOutputSites select tr
  let new := Sum.elim p q ∘ site.symm
  let move := fun a : RegisterBasis v 2 × RegisterBasis v n =>
    ((Sum.elim a.1 a.2 ∘ site) ∘ Sum.inl,(Sum.elim a.1 a.2 ∘ site) ∘ Sum.inr)
  have hl : new ∘ Sum.inl = trackKeys tr p true := by
    funext j
    have h := nativeControlledOutputSites_lower select tr j
    change site (.inl (tr.symm (true,j))) = .inl j at h
    simp only [new, Function.comp_apply]
    rw [← h, Equiv.symm_apply_apply]
    rfl
  have hw : new ∘ Sum.inr =
      (selectedRegister select (Pad (Positions v))).symm (trackKeys tr p false,q) := by
    apply (selectedRegister select (Pad (Positions v))).injective
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext j
      simp only [selectedRegister_apply_used, Function.comp_apply, new]
      have h := nativeControlledOutputSites_upper select tr j
      change site (.inl (tr.symm (false,j))) = .inr (select j) at h
      rw [← h, Equiv.symm_apply_apply]
      rfl
    · funext j
      simp only [selectedRegister_apply_unused, Function.comp_apply, new]
      have h := nativeControlledOutputSites_remaining select tr j
      change site (.inr j) = .inr j.1 at h
      rw [← h, Equiv.symm_apply_apply]
      rfl
  have hp := packetBankPadMatrix_route π site p q
  dsimp only at hp
  change (packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q).submatrix move move =
    packetBankPadMatrix π (new ∘ Sum.inl) ⊗ₖ packetBankPadMatrix π (new ∘ Sum.inr) at hp
  rw [hl,hw] at hp
  ext a b
  have h (z : RegisterBasis v 2 × RegisterBasis v n × Ref) :
      let r := (loadedControlledOutputEquiv v select tr Ref).symm z
      (r.1,r.2.1) = move (z.1,z.2.1) := by
    change (fun j => if (tr j).1 then z.1 (tr j).2 else z.2.1 (select (tr j).2),
      fun j : Remaining select => z.2.1 j.1) = move (z.1,z.2.1)
    refine Prod.ext ?_ ?_
    · funext j
      rcases hj : tr j with ⟨bit,i⟩
      have htr : tr.symm (bit,i) = j := tr.symm_apply_eq.mpr hj.symm
      cases bit
      · change _ = Sum.elim z.1 z.2.1 (site (.inl j))
        rw [← htr, nativeControlledOutputSites_upper]
        simp [hj, htr]
      · change _ = Sum.elim z.1 z.2.1 (site (.inl j))
        rw [← htr, nativeControlledOutputSites_lower]
        simp [hj, htr]
    · rfl
  have ha := h a
  have hb := h b
  let E := (loadedControlledOutputEquiv v select tr Ref).symm
  change (packetBankPadMatrix π p (E a).1 (E b).1 *
    (packetBankPadMatrix π q (E a).2.1 (E b).2.1 * T a.2.2 b.2.2)) = _
  rw [← mul_assoc]
  have hh := congrFun (congrFun hp (a.1,a.2.1)) (b.1,b.2.1)
  change let a' := move (a.1,a.2.1); let b' := move (b.1,b.2.1);
    packetBankPadMatrix π p a'.1 b'.1 * packetBankPadMatrix π q a'.2 b'.2 =
      (packetBankPadMatrix π (trackKeys tr p true) ⊗ₖ
        packetBankPadMatrix π ((selectedRegister select (Pad (Positions v))).symm (trackKeys tr p false,q)))
          (a.1,a.2.1) (b.1,b.2.1) at hh
  dsimp only at ha hb hh
  rw [← ha, ← hb] at hh
  rw [hh]
  simp only [Matrix.kroneckerMap_apply, mul_assoc]

/-- Appending the newly retired bank preserves all previous lower packet
addresses and places the new pair in the final two addresses. -/
theorem packetBankPadMatrix_append {m n v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : RegisterKeys v m) (q : RegisterKeys v n) :
    let E := ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Report v)).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Report v)))).symm
    (packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q).submatrix E E =
      packetBankPadMatrix π (Fin.append p q) := by
  dsimp only
  let f : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  let old := Sum.elim p q
  have h : old ∘ f.symm = Fin.append p q := by
    apply (Equiv.arrowCongr f.symm (Equiv.refl _)).injective
    funext j
    cases j with
    | inl j =>
      change old (f.symm (f (.inl j))) = Fin.append p q (f (.inl j))
      simp only [old, f, finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd, Fin.append_left, Sum.elim_inl]
    | inr j =>
      change old (f.symm (f (.inr j))) = Fin.append p q (f (.inr j))
      simp only [old, f, finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_natAdd, Fin.append_right, Sum.elim_inr]
  have ht : (packetBankPadMatrix π old).submatrix
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Report v)).symm
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Report v)).symm =
        packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q :=
    packetBankPadMatrix_tensor π old
  rw [← ht, ← h, ← packetBankPadMatrix_relabel f.symm π old]
  let A := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Report v)).symm
  let B := Equiv.arrowCongr f (Equiv.refl (Report v))
  ext x y
  change packetBankPadMatrix π old (A (A.symm (B.symm x))) (A (A.symm (B.symm y))) =
    packetBankPadMatrix π old (x ∘ f) (y ∘ f)
  simp only [Equiv.apply_symm_apply]
  rfl

end QSampVerif.CCZInjection
