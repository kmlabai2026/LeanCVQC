import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZPreparedForest
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReference

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

noncomputable section

private def blankReferenceBasisEquiv {X A S : Type*} (E : X ≃ A × S) (blank : S) :
    A ≃ {x : X // (E x).2 = blank} where
  toFun a := ⟨E.symm (a,blank),congrArg Prod.snd (E.apply_symm_apply _)⟩
  invFun x := (E x.val).1
  left_inv a := congrArg Prod.fst (E.apply_symm_apply (a,blank))
  right_inv x := Subtype.ext (E.injective ((E.apply_symm_apply _).trans (Prod.ext rfl x.2.symm)))

private theorem originalBlankReference_congr {X A B S T : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq T]
    (E : X ≃ A × S) (F : X ≃ B × T) (s : S) (t : T)
    (hBlank : ∀ x, (E x).2 = s ↔ (F x).2 = t) :
    (liveReference A (amplitudeDensity (fun z : S => if z = s then 1 else 0))).submatrix E E =
      (liveReference B (amplitudeDensity (fun z : T => if z = t then 1 else 0))).submatrix F F := by
  let e := (blankReferenceBasisEquiv E s).trans ((Equiv.subtypeEquivRight hBlank).trans (blankReferenceBasisEquiv F t).symm)
  have hCard := Fintype.card_congr e
  ext x y
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Matrix.vecMulVec_apply,amplitudeDensity,Pi.star_apply,hCard]
  by_cases hx : (E x).2 = s
  · by_cases hy : (E y).2 = s
    · have hx' := (hBlank x).mp hx
      have hy' := (hBlank y).mp hy
      have hE : (E x).1 = (E y).1 ↔ x = y :=
        ⟨fun h => E.injective (Prod.ext h (hx.trans hy.symm)),congrArg (Prod.fst ∘ E)⟩
      have hF : (F x).1 = (F y).1 ↔ x = y :=
        ⟨fun h => F.injective (Prod.ext h (hx'.trans hy'.symm)),congrArg (Prod.fst ∘ F)⟩
      simp only [hx,hy,hx',hy',hE,hF,if_true,star_one,mul_one]
    · have hy' := mt (hBlank y).mpr hy
      simp only [hy,hy',if_false,star_zero,mul_zero]
  · have hx' := mt (hBlank x).mpr hx
    simp only [hx,hx',if_false,zero_mul,mul_zero]

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private theorem afterFourCCZ_blank (x : Qubits ambient) :
    (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) ↔
      ∀ w ∉ forestSelectedWires R.originalWirePlacement isPreparedLeaf, x w = false := by
  constructor
  · intro h w hw
    let outside := R.originalRosterAfterFourCCZOutsideIndex w hw
    have hValue := (R.originalRosterAfterFourCCZBasis_outside x outside).symm.trans (congrFun h outside)
    rw [R.originalRosterAfterFourCCZOutsideIndex_val] at hValue
    exact hValue
  · intro h
    funext w
    rw [R.originalRosterAfterFourCCZBasis_outside]
    exact h _ (R.originalRosterAfterFourCCZOutside_disjoint w)

private theorem packetBasis_blank {roles : ℕ} (p : Fin roles × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    (ambientPacketBasis p x).2 = (fun _ => false) ↔ ∀ w ∉ Set.range p, x w = false := by
  constructor
  · intro h w hw
    exact (ambientPacketBasis_unused p x ⟨w,hw⟩).symm.trans (congrFun h ⟨w,hw⟩)
  · intro h
    funext w
    rw [ambientPacketBasis_unused]
    exact h w.val w.2

/-- The original live wire placement fills the post-Four chart when its exact packet bank has the same dimension. -/
theorem originalRosterAfterFourCCZ_range_of_subset_card {roles : ℕ}
    (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hSubset : Set.range p ⊆ forestSelectedWires R.originalWirePlacement isPreparedLeaf)
    (hCard : Fintype.card (OriginalRosterAfterFourCCZWords v d jobs) = Fintype.card (RegisterBasis v roles)) :
    Set.range p = forestSelectedWires R.originalWirePlacement isPreparedLeaf := by
  let W := forestSelectedWires R.originalWirePlacement isPreparedLeaf
  let L := {x : Qubits ambient // ∀ w ∉ Set.range p, x w = false}
  let U := {x : Qubits ambient // ∀ w ∉ W, x w = false}
  let E : OriginalRosterAfterFourCCZWords v d jobs ≃ U :=
    (blankReferenceBasisEquiv R.originalRosterAfterFourCCZBasis (fun _ => false)).trans
      (Equiv.subtypeEquivRight (R.afterFourCCZ_blank))
  let F : RegisterBasis v roles ≃ L :=
    (blankReferenceBasisEquiv (ambientPacketBasis p) (fun _ => false)).trans
      (Equiv.subtypeEquivRight (packetBasis_blank p))
  let combine (x : L) : U := ⟨x.val,fun w hw => x.2 w (fun h => hw (hSubset h))⟩
  have hCount : Fintype.card L = Fintype.card U :=
    (Fintype.card_congr F).symm.trans (hCard.symm.trans (Fintype.card_congr E))
  have hInject : Function.Injective combine := fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h)
  have hSurj := ((Fintype.bijective_iff_injective_and_card combine).mpr ⟨hInject,hCount⟩).2
  apply Set.Subset.antisymm hSubset
  intro w hw
  by_contra hMissing
  let word : Qubits ambient := fun j => decide (j = w)
  let x : U := ⟨word,fun j hj => decide_eq_false (fun he => hj (he.symm ▸ hw))⟩
  obtain ⟨y,he⟩ := hSurj x
  have hFalse := y.2 w hMissing
  have hSame := congrFun (congrArg Subtype.val he) w
  change y.val w = decide (w = w) at hSame
  rw [hFalse] at hSame
  simp at hSame

/-- The initial normalized original forest reference is the same reference installed by the Four output chart.
The unused physical coordinates use their original fixed blank word. -/
theorem originalRosterAfterFourCCZPlacement_frontierReference {roles : ℕ}
    (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hRange : Set.range p = forestSelectedWires R.originalWirePlacement isPreparedLeaf) :
    let L := R.originalRosterAfterFourCCZPlacement
    let A := ambientPacketBasis p
    let ξ (r : AmbientPacketReference p) : ℂ := if r = (fun _ => false) then 1 else 0
    L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ =
      (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix A A := by
  intro L A ξ
  let E := R.originalRosterAfterFourCCZBasis
  let X := OriginalRosterAfterFourCCZWords v d jobs
  let ζ (r : R.OriginalRosterAfterFourCCZOutside) : ℂ := if r = (fun _ => false) then 1 else 0
  have hBlank (x : Qubits ambient) : (E x).2 = (fun _ => false) ↔ (A x).2 = (fun _ => false) := by
    rw [show E = R.originalRosterAfterFourCCZBasis from rfl,show A = ambientPacketBasis p from rfl,
      R.afterFourCCZ_blank,packetBasis_blank,hRange]
  have hL : L = targetPlacedReferenceOperator (Prod.fst ∘ E) (ζ ∘ Prod.snd ∘ E) := by
    ext x z
    change R.originalRosterAfterFourCCZPlacement x z = _
    rw [R.originalRosterAfterFourCCZPlacement_entry]
    simp only [targetPlacedReferenceOperator,Matrix.of_apply,Function.comp_apply,ζ,E]
  have hMatrix := targetPlacedReference_uniformDensity (Prod.fst ∘ E) (Prod.snd ∘ E) ζ
  change targetPlacedReferenceOperator (Prod.fst ∘ E) (ζ ∘ Prod.snd ∘ E) *
    nativePacketUniformReference X * (targetPlacedReferenceOperator (Prod.fst ∘ E) (ζ ∘ Prod.snd ∘ E))ᴴ =
      (liveReference X (amplitudeDensity ζ)).submatrix E E at hMatrix
  rw [hL,hMatrix]
  exact originalBlankReference_congr E A (fun _ => false) (fun _ => false) hBlank

/-- The original carried outside column is the same fixed blank word in the initial physical forest coordinates. -/
theorem originalRosterAfterFourCCZBlank_frontier {roles : ℕ} (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hRange : Set.range p = forestSelectedWires R.originalWirePlacement isPreparedLeaf) (x : Qubits ambient) :
    R.originalRosterAfterFourCCZBlank x =
      if (ambientPacketBasis p x).2 = (fun _ => false) then 1 else 0 := by
  unfold originalRosterAfterFourCCZBlank
  apply if_congr _ rfl rfl
  rw [R.afterFourCCZ_blank,packetBasis_blank,hRange]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
