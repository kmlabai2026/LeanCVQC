import Theorems.Lem_QSampVerif_NativeSourceGraphTagBank
import Theorems.Lem_QSampVerif_RSPTagCheckedBank
import Theorems.Lem_QSampVerif_RSPTagPhysicalHistory

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

abbrev NativeSourceUncheckedPort := {p : RSPTagVertex r × Fin 8 // p ∉ Set.range (rspCheckedTagPort r S)}
abbrev NativeSourceCheckedCount := Fintype.card (RSPCheckedTagEdge r S)
abbrev NativeSourceCheckedReference (A : Type*) :=
  (NativeSourceUncheckedPort r S → Bool) × ((RSPTagVertex r → Bool) × A)

/-- The initial bank tape and prover input, in the physical chart of the
original checked Bell incidences and every untouched coordinate. -/
noncomputable def nativeSourceCheckedTagChart (A : Type*) :
    (A × (NativeSourceUnreadBank (r*r) 0 → Qubits 9)) ≃
      TagPairs (NativeSourceCheckedCount r S) × NativeSourceCheckedReference r S A :=
  ((Equiv.refl A).prodCongr ((nativeSourceGraphTagBasis r).trans
    ((rspCheckedTagBasis r S).prodCongr (Equiv.refl _)))).trans
      ((Equiv.prodComm _ _).trans ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _)))

private noncomputable def sourceCheckedTagSite (b : RSPTagVertex r → Bool)
    (a : RSPTagVertex r × Fin 8 → Axis × Bool)
    (U : NativeSourceUncheckedPort r S → Matrix Bool Bool ℂ)
    (C : RSPTagVertex r → Matrix Bool Bool ℂ) (v : RSPTagVertex r) (j : Fin 9) : Matrix Bool Bool ℂ :=
  Fin.cases (C v) (fun p => checkedTagSite (rspCheckedTagPort r S) (fun p => b p.1) a U (v,p)) j

/-- Each original checked port carries its uniform basis and sign
probability. Unchecked tags and the computation positions carry their
fixed physical input matrices. -/
noncomputable def nativeSourceCheckedTagBanks (b : RSPTagVertex r → Bool)
    (a : RSPTagVertex r × Fin 8 → Axis × Bool)
    (U : NativeSourceUncheckedPort r S → Matrix Bool Bool ℂ)
    (C : RSPTagVertex r → Matrix Bool Bool ℂ) (i : Fin (r*r)) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  Matrix.of fun x y => ∏ j, sourceCheckedTagSite r S b a U C ((rspTagVertexOrder r).symm i) j (x j) (y j)

/-- Only the selected checked ports carry the independent uniform label
weights. The computation coordinate is untouched by that weighting. -/
noncomputable def nativeSourceCheckedTagBankWeight (v : RSPTagVertex r) : ℝ :=
  ∏ j : Fin 9, Fin.cases 1 (fun p =>
    if (v,p) ∈ Set.range (rspCheckedTagPort r S) then (1/10 : ℝ) else 1) j

theorem nativeSourceCheckedTagBanks_eq_smul (b : RSPTagVertex r → Bool)
    (a : RSPTagVertex r × Fin 8 → Axis × Bool) (label : RSPTagVertex r → Fin 9 → Axis × Bool)
    (hLabel : ∀ p ∈ Set.range (rspCheckedTagPort r S), label p.1 p.2.succ = a p)
    (v : RSPTagVertex r) :
    nativeSourceCheckedTagBanks r S b a
      (fun p => orientedSourceTagState (b p.val.1) (label p.val.1 p.val.2.succ))
      (fun v => orientedSourceTagState (b v) (label v 0)) (rspTagVertexOrder r v) =
      nativeSourceCheckedTagBankWeight r S v •
        (if b v then (sourceBankState (fun j => (label v j).1) (fun j => (label v j).2)).map star
          else sourceBankState (fun j => (label v j).1) (fun j => (label v j).2)) := by
  ext x y
  let weight (j : Fin 9) : ℝ := Fin.cases 1 (fun p =>
    if (v,p) ∈ Set.range (rspCheckedTagPort r S) then (1/10 : ℝ) else 1) j
  have hSite (j : Fin 9) :
      sourceCheckedTagSite r S b a (fun p => orientedSourceTagState (b p.val.1) (label p.val.1 p.val.2.succ))
        (fun v => orientedSourceTagState (b v) (label v 0)) v j =
        weight j • orientedSourceTagState (b v) (label v j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [sourceCheckedTagSite, weight, Fin.cases_zero, one_smul]
    · by_cases hj : (v,j) ∈ Set.range (rspCheckedTagPort r S)
      · simp only [sourceCheckedTagSite, checkedTagSite, weight, Fin.cases_succ, dif_pos hj, if_pos hj, hLabel (v,j) hj]
        change (1 / 10 : ℂ) • orientedSourceTagState (b v) (a (v,j)) =
          ((1 / 10 : ℝ) : ℂ) • orientedSourceTagState (b v) (a (v,j))
        congr 1
        norm_num
      · simp only [sourceCheckedTagSite, checkedTagSite, weight, Fin.cases_succ, dif_neg hj, if_neg hj, one_smul]
  have hBank : (if b v then (sourceBankState (fun j => (label v j).1) (fun j => (label v j).2)).map star
       else sourceBankState (fun j => (label v j).1) (fun j => (label v j).2)) x y =
      ∏ j, orientedSourceTagState (b v) (label v j) (x j) (y j) := by
    cases b v <;> simp only [Bool.false_eq_true, if_true, if_false, Matrix.map_apply, sourceBankState,
      orientedSourceTagState, Matrix.of_apply, star_prod, Prod.eta]
  simp only [nativeSourceCheckedTagBanks, Matrix.of_apply, Equiv.symm_apply_apply, hSite,
    nativeSourceCheckedTagBankWeight, Matrix.smul_apply, hBank, Complex.real_smul]
  change (∏ j, (weight j : ℂ) * orientedSourceTagState (b v) (label v j) (x j) (y j)) =
    ((∏ j, weight j : ℝ) : ℂ) * ∏ j, orientedSourceTagState (b v) (label v j) (x j) (y j)
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

theorem nativeSourceCheckedTagBankWeight_of_defect (v : RSPTagVertex r) (hv : v ∈ S) :
    nativeSourceCheckedTagBankWeight r S v = 1 := by
  unfold nativeSourceCheckedTagBankWeight
  apply Finset.prod_eq_one
  intro j _
  refine Fin.cases rfl (fun j => ?_) j
  have h : (v,j) ∉ Set.range (rspCheckedTagPort r S) := by
    rintro ⟨⟨i,q⟩,he⟩
    let e := rspCheckedTagEdgeOrder r S i
    have hp := congrArg Prod.fst he
    cases q
    · change (rspTagPort r (e.val,false)).1 = v at hp
      rw [rspTagPort_left] at hp
      exact e.property.1 (hp ▸ hv)
    · change (rspTagPort r (e.val,true)).1 = v at hp
      rw [rspTagPort_right] at hp
      exact e.property.2 (hp ▸ hv)
  simp only [Fin.cases_succ, if_neg h]

noncomputable def nativeSourceCheckedTagReference {A : Type*} (U : NativeSourceUncheckedPort r S → Matrix Bool Bool ℂ)
    (C : RSPTagVertex r → Matrix Bool Bool ℂ) (ρ : Matrix A A ℂ) :
    Matrix (NativeSourceCheckedReference r S A) (NativeSourceCheckedReference r S A) ℂ :=
  uncheckedTagSiteProduct (rspCheckedTagPort r S) U ⊗ₖ ((Matrix.of fun x y => ∏ v, C v (x v) (y v)) ⊗ₖ ρ)

theorem nativeSourceCheckedTagReference_nonneg {A : Type*} [Fintype A]
    (U : NativeSourceUncheckedPort r S → Matrix Bool Bool ℂ)
    (C : RSPTagVertex r → Matrix Bool Bool ℂ) (ρ : Matrix A A ℂ)
    (hU : ∀ p, 0 ≤ U p) (hC : ∀ v, 0 ≤ C v) (hρ : 0 ≤ ρ) :
    0 ≤ nativeSourceCheckedTagReference r S U C ρ :=
  ((Matrix.nonneg_iff_posSemidef.mp
    (uncheckedTagSiteProduct_nonneg (rspCheckedTagPort r S) U hU)).kronecker
      ((Matrix.nonneg_iff_posSemidef.mp (tagSiteProduct_nonneg C hC)).kronecker
        (Matrix.nonneg_iff_posSemidef.mp hρ))).nonneg

/-- The independent weighted checked tags are the exact input to the
physical source tester. Its other inputs remain separate and fixed. -/
theorem nativeSourceCheckedTagChart_load {A : Type*}
    (b : RSPTagVertex r → Bool) (a : RSPTagVertex r × Fin 8 → Axis × Bool)
    (U : NativeSourceUncheckedPort r S → Matrix Bool Bool ℂ)
    (C : RSPTagVertex r → Matrix Bool Bool ℂ) (ρ : Matrix A A ℂ) :
    let port := rspCheckedTagPort r S
    let T := checkedTagPairProduct (NativeSourceCheckedCount r S) port (fun p => b p.1) a
    let Z := nativeSourceCheckedTagReference r S U C ρ
    let E := nativeSourceCheckedTagChart r S A
    (T ⊗ₖ Z).submatrix E E =
      ρ ⊗ₖ nativeSourceUnreadBankInput (nativeSourceCheckedTagBanks r S b a U C) 0 := by
  intro port T Z E
  let graph := nativeSourceGraphTagBasis r
  let checked := rspCheckedTagBasis r S
  let L := nativeSourceUnreadBankInput (nativeSourceCheckedTagBanks r S b a U C) 0
  let site := sourceCheckedTagSite r S b a U C
  let G := checkedTagSiteProduct port (fun p => b p.1) a U
  let B : Matrix (RSPTagVertex r → Bool) (RSPTagVertex r → Bool) ℂ :=
    Matrix.of fun x y => ∏ v, C v (x v) (y v)
  let R := uncheckedTagSiteProduct port U
  have hGraph : L.submatrix graph.symm graph.symm = G ⊗ₖ B := by
    have h := nativeSourceGraphTagBasis_product r (nativeSourceCheckedTagBanks r S b a U C) site fun v x y => by
      simp only [nativeSourceCheckedTagBanks, Matrix.of_apply, Equiv.symm_apply_apply, site]
    simpa only [site, sourceCheckedTagSite, Fin.cases_zero, Fin.cases_succ, Prod.eta, port,
      G, checkedTagSiteProduct, B, L, graph] using h
  have hChecked : G.submatrix checked.symm checked.symm = T ⊗ₖ R :=
    rspCheckedTagBasis_factor r S b a U
  have hGraphApply (x y : NativeSourceUnreadBank (r*r) 0 → Qubits 9) :
      L x y = G (graph x).1 (graph y).1 * B (graph x).2 (graph y).2 := by
    have h := congrFun (congrFun hGraph (graph x)) (graph y)
    simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply] using h
  have hCheckedApply (x y : RSPTagVertex r × Fin 8 → Bool) :
      G x y = T (checked x).1 (checked y).1 * R (checked x).2 (checked y).2 := by
    have h := congrFun (congrFun hChecked (checked x)) (checked y)
    simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply] using h
  ext ⟨u,x⟩ ⟨w,y⟩
  change T (checked (graph x).1).1 (checked (graph y).1).1 *
    (R (checked (graph x).1).2 (checked (graph y).1).2 * (B (graph x).2 (graph y).2 * ρ u w)) = ρ u w * L x y
  rw [hGraphApply, hCheckedApply]
  ring

section Chronological

variable {A : ℕ → Type*} [∀ k, Fintype (A k)]
variable {I : Fin (r*r) → Type*} [∀ i, Fintype (I i)]

private abbrev SourceTape (r k : ℕ) := NativeSourceUnreadBank (r*r) k → Qubits 9

/-- Fix the original public record and its arbitrary prover response
operators. Only the weighted private labels at the checked Bell ports
are variable in this positive chronological test. -/
noncomputable def nativeSourceCheckedTagHistory
    (K : ∀ i : Fin (r*r), I i → Matrix (A (i.val+1)) (A i.val × Qubits 9) ℂ)
    (finish : Matrix (A (r*r) × SourceTape r (r*r)) (A (r*r) × SourceTape r (r*r)) ℂ →ₗ[ℝ] ℝ)
    (hFinish : Monotone finish) (b : RSPTagVertex r → Bool) (report : Str)
    (log : (Fin (NativeSourceCheckedCount r S) → RSPTagPairLabel) → RSPAttemptLog)
    (hLog : ∀ a i, let e := ((rspCheckedTagEdgeOrder r S) i).val
      rspTagPrivateLabel r (log a) (rspTagPort r (e,false)) = (a i).1 ∧
      rspTagPrivateLabel r (log a) (rspTagPort r (e,true)) = (a i).2)
    (U : NativeSourceUncheckedPort r S → Matrix Bool Bool ℂ)
    (C : RSPTagVertex r → Matrix Bool Bool ℂ) (ρ : Matrix (A 0) (A 0) ℂ)
    (hU : ∀ p, 0 ≤ U p) (hC : ∀ v, 0 ≤ C v) (hρ : 0 ≤ ρ) :
    RSPTagPhysicalHistory r S (NativeSourceCheckedReference r S (A 0)) where
  orientation := b
  report := report
  log := log
  labels_at := hLog
  reference := nativeSourceCheckedTagReference r S U C ρ
  reference_nonneg := nativeSourceCheckedTagReference_nonneg r S U C ρ hU hC hρ
  test := nativeSourceTagTapeTest (A := A) (Q := SourceTape r) (r*r) (fun _ => Qubits 9) I
    (nativeSourceTagTapeSplit (Qubits 9)) K (nativeSourceCheckedTagChart r S (A 0)) finish
  test_monotone := nativeSourceTagTapeTest_monotone (A := A) (Q := SourceTape r) (r*r) (fun _ => Qubits 9) I
    (nativeSourceTagTapeSplit (Qubits 9)) K (nativeSourceCheckedTagChart r S (A 0)) finish hFinish

/-- The history's test is exactly the succession of the original physical
responses on the fresh banks with the prescribed checked labels. -/
theorem nativeSourceCheckedTagHistory_eval
    (K : ∀ i : Fin (r*r), I i → Matrix (A (i.val+1)) (A i.val × Qubits 9) ℂ)
    (finish : Matrix (A (r*r) × SourceTape r (r*r)) (A (r*r) × SourceTape r (r*r)) ℂ →ₗ[ℝ] ℝ)
    (hFinish : Monotone finish) (b : RSPTagVertex r → Bool) (report : Str)
    (log : (Fin (NativeSourceCheckedCount r S) → RSPTagPairLabel) → RSPAttemptLog)
    (hLog : ∀ a i, let e := ((rspCheckedTagEdgeOrder r S) i).val
      rspTagPrivateLabel r (log a) (rspTagPort r (e,false)) = (a i).1 ∧
      rspTagPrivateLabel r (log a) (rspTagPort r (e,true)) = (a i).2)
    (U : NativeSourceUncheckedPort r S → Matrix Bool Bool ℂ)
    (C : RSPTagVertex r → Matrix Bool Bool ℂ) (ρ : Matrix (A 0) (A 0) ℂ)
    (hU : ∀ p, 0 ≤ U p) (hC : ∀ v, 0 ≤ C v) (hρ : 0 ≤ ρ)
    (a : Fin (NativeSourceCheckedCount r S) → RSPTagPairLabel) :
    let H := nativeSourceCheckedTagHistory r S K finish hFinish b report log hLog U C ρ hU hC hρ
    let label := rspTagPrivateLabel r (log a)
    H.test (H.input a ⊗ₖ H.reference) =
      finish (dependentChronologicalApply (fun k => Matrix (A k × SourceTape r k) (A k × SourceTape r k) ℂ)
        (ρ ⊗ₖ nativeSourceUnreadBankInput (nativeSourceCheckedTagBanks r S b label U C) 0) (r*r)
        (fun i => nativeSourceTagTapeStage (nativeSourceTagTapeSplit _ i) (K i))) := by
  intro H label
  let port := rspCheckedTagPort r S
  let G := checkedTagPairProduct (NativeSourceCheckedCount r S) port (fun p => b p.1) label
  have hG : H.input a = G := by
    unfold RSPTagPhysicalHistory.input G checkedTagPairProduct
    congr 1
    funext i
    have h := hLog a i
    change label (port (i,false)) = (a i).1 ∧ label (port (i,true)) = (a i).2 at h
    obtain ⟨hLeft,hRight⟩ := h
    change rspTagPairInput _ _ (a i) = rspTagPairInput _ _ (label (port (i,false)),label (port (i,true)))
    rw [hLeft,hRight]
    rfl
  change nativeSourceTagTapeTest (A := A) (Q := SourceTape r) (r*r) (fun _ => Qubits 9) I
    (nativeSourceTagTapeSplit (Qubits 9)) K (nativeSourceCheckedTagChart r S (A 0)) finish
    (H.input a ⊗ₖ nativeSourceCheckedTagReference r S U C ρ) = _
  rw [nativeSourceTagTapeTest_apply, hG, nativeSourceCheckedTagChart_load r S b label U C ρ]

end Chronological

end QSampVerif.HNTest.NativeLabel
