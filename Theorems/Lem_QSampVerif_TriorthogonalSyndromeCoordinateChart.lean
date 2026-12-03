import Theorems.Lem_QSampVerif_TriorthogonalSyndromeLiteralFault

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary GardenHose
open scoped Matrix Classical

abbrev SyndromeOffData (v : ℕ) (i : Fin 14) := Fin 3 → {j : Fin 14 // j ≠ i} → Report v
abbrev SyndromeOffBits (i : Fin 14) := Fin 3 → {j : Fin 14 // j ≠ i} → Bool

private def coordinateChart (α : Type*) (i : Fin 14) :
    (Fin 42 → α) ≃ (Fin 3 → α) × (Fin 3 → {j : Fin 14 // j ≠ i} → α) :=
  (Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans ((Equiv.piCongrRight fun _ : Fin 3 => TrapCode.splitAt i α).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)))

/-- Separate the flagged triple from the actual 42 live physical
packet addresses, preserving the ordered reference on the other 39. -/
def syndromeCoordinateChart (v : ℕ) (i : Fin 14) :
    RegisterBasis v 42 ≃ CoordinateTriple v × SyndromeOffData v i :=
  coordinateChart (Report v) i

theorem syndromeCoordinateChart_apply (v : ℕ) (i : Fin 14) (a : RegisterBasis v 42) :
    syndromeCoordinateChart v i a = (fun r => a (transversalAddress i r),
      fun r j => a (transversalAddress j.1 r)) := rfl

/-- The same distinguished-coordinate ordering on the source's 42
logical data wires. -/
def syndromeLogicalCoordinateChart (i : Fin 14) : Qubits 42 ≃ Qubits 3 × SyndromeOffBits i :=
  coordinateChart Bool i

theorem syndromeLogicalCoordinateChart_apply (i : Fin 14) (a : Qubits 42) :
    syndromeLogicalCoordinateChart i a = (fun r => a (transversalAddress i r),
      fun r j => a (transversalAddress j.1 r)) := rfl

/-- The actual syndrome live Pauli is the exact local coordinate Pauli
in the physical chart retaining the other packets and reference. -/
theorem syndromeLivePauli_chart {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    let E := syndromeCoordinateChart v i
    syndromeLivePauli i P D a r =
      coordinatePauli P (fun b (s : SyndromeOffData v i × Ref) => D (E.symm (b,s.1)) s.2)
        (E a).1 ((E a).2,r) := by
  dsimp only
  let E := syndromeCoordinateChart v i
  let shifted : RegisterBasis v 42 := fun j =>
    let p := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    a (transversalAddress p.2 p.1) + if p.2 = i then P.1 p.1 else 0
  have he : E shifted = ((E a).1 + P.1,(E a).2) := by
    refine Prod.ext ?_ ?_
    · funext j
      change (syndromeCoordinateChart v i shifted).1 j = ((syndromeCoordinateChart v i a).1 + P.1) j
      rw [syndromeCoordinateChart_apply,syndromeCoordinateChart_apply]
      simp [shifted,transversalAddress]
    · funext j l
      change (syndromeCoordinateChart v i shifted).2 j l = (syndromeCoordinateChart v i a).2 j l
      rw [syndromeCoordinateChart_apply,syndromeCoordinateChart_apply]
      simp [shifted,transversalAddress,l.property]
  change (∏ j : Fin 3, sign (P.2 j ⬝ᵥ ((E a).1 j + P.1 j))) * D shifted r = _
  unfold coordinatePauli
  dsimp only
  exact congrArg (fun z => (∏ j : Fin 3, sign (P.2 j ⬝ᵥ ((E a).1 j + P.1 j))) * D z r)
    ((E.symm_apply_apply shifted).symm.trans (congrArg E.symm he))

private theorem prod_one_coord (i : Fin 14) (f : Fin 14 → ℂ) :
    (∏ j, f j) = f i * ∏ j : {j : Fin 14 // j ≠ i}, f j.1 := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  exact congrArg (f i * ·) (Finset.prod_subtype ({i}ᶜ) (fun j => by simp) f)

private theorem product_data_coords (i : Fin 14) (f : Fin 42 → ℂ) :
    (∏ j, f j) = (∏ r : Fin 3, f (transversalAddress i r)) *
      ∏ r : Fin 3, ∏ j : {j : Fin 14 // j ≠ i}, f (transversalAddress j.1 r) := by
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) f, Fintype.prod_prod_type]
  have h (r : Fin 3) : (∏ j : Fin 14, f (finProdFinEquiv (r,j))) =
      f (transversalAddress i r) * ∏ j : {j : Fin 14 // j ≠ i}, f (transversalAddress j.1 r) :=
    prod_one_coord i (fun j => f (transversalAddress j r))
  simp only [h,Finset.prod_mul_distrib]

theorem cipherBasis_clear (v : ℕ) (b : Bool) (a : Report v) :
    cipherBasis v (Equiv.refl _) ⟨0,0⟩ b a = innerColumn v b a := by
  simp [cipherBasis,encrypt,rawZIndex,innerColumn]

/-- Encode the other 39 packets into a reference while leaving the
selected coordinate's three logical bits available. -/
noncomputable def syndromeOtherEncoding {Ref : Type*} (v : ℕ) (i : Fin 14) (φ : Qubits 42 → Ref → ℂ)
    (d : Qubits 3) (r : SyndromeOffData v i × Ref) : ℂ :=
  ∑ z : SyndromeOffBits i, (∏ j : Fin 3, ∏ l : {l : Fin 14 // l ≠ i}, innerColumn v (z j l) (r.1 j l)) *
    φ ((syndromeLogicalCoordinateChart i).symm (d,z)) r.2

/-- The complete source trap encoding decomposes exactly into the
flagged three-packet encoding and the encoded complementary reference. -/
theorem encodeRegister_syndromeCoordinate {Ref : Type*} (v : ℕ) (i : Fin 14)
    (φ : Qubits 42 → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    let E := syndromeCoordinateChart v i
    encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r =
      encodeTrapCoordinate v (syndromeOtherEncoding v i φ) (E a).1 ((E a).2,r) := by
  dsimp only
  let E := syndromeCoordinateChart v i
  let B := syndromeLogicalCoordinateChart i
  unfold encodeRegister
  rw [← Equiv.sum_comp B.symm, Fintype.sum_prod_type]
  have hB (d : Qubits 3) (z : SyndromeOffBits i) :
      (∏ j, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (B.symm (d,z) j) (a j)) =
      (∏ j : Fin 3, innerColumn v (d j) ((E a).1 j)) *
        ∏ j : Fin 3, ∏ l : {l : Fin 14 // l ≠ i}, innerColumn v (z j l) ((E a).2 j l) := by
    let f (j : Fin 42) := cipherBasis v (Equiv.refl _) ⟨0,0⟩ (B.symm (d,z) j) (a j)
    rw [show (∏ j, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (B.symm (d,z) j) (a j)) = ∏ j, f j from rfl,
      product_data_coords i f]
    have hd (j : Fin 3) : B.symm (d,z) (transversalAddress i j) = d j :=
      congrFun (congrArg Prod.fst (B.apply_symm_apply (d,z))) j
    have hz (j : Fin 3) (l : {l : Fin 14 // l ≠ i}) : B.symm (d,z) (transversalAddress l.1 j) = z j l :=
      congrFun (congrFun (congrArg Prod.snd (B.apply_symm_apply (d,z))) j) l
    simp only [f,hd,hz,cipherBasis_clear]
    rfl
  simp only [hB,mul_assoc,← Finset.mul_sum]
  rfl

end QSampVerif.TriorthogonalCCZ
