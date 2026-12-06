import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralHigh
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralCutoff
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCentered

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection Distillation RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private theorem acceptedL1_scale_nonneg {O : Type*} [Fintype O] (f : O → ℂ) (c : ℝ) (hc : 0 ≤ c) :
    acceptedL1 ((c : ℂ) • f) = c * acceptedL1 f := by
  simp only [acceptedL1,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,Finset.mul_sum]

private theorem rankedLiteralHigh_mean_reindex {Raw A M T Rank Color O : Type*}
    [Fintype Raw] [Fintype A] [Fintype M] [Fintype T] [Fintype Rank] [Fintype Color]
    (E : Raw ≃ A × M × T) (select : A × M × T → Prop) [DecidablePred select]
    (out : A × M × T → Rank → Color → O → ℂ) (q r w : ℂ) :
    (∑ f : Raw, q • ∑ j, r • ∑ k, if select (E f) then w • out (E f) j k else 0) =
      w • ∑ a : A, ∑ m : M, ∑ t : T,
        if select (a,m,t) then q • ∑ j, r • ∑ k, out (a,m,t) j k else 0 := by
  let f (p : A × M × T) := if select p then q • ∑ j, r • ∑ k, out p j k else 0
  have he (z : Raw) : (q • ∑ j, r • ∑ k, if select (E z) then w • out (E z) j k else 0) = w • f (E z) := by
    by_cases h : select (E z)
    · simp only [f,if_pos h,Finset.smul_sum,smul_smul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ac_rfl
    · simp only [f,if_neg h,Finset.sum_const_zero,smul_zero]
  rw [Finset.sum_congr rfl (fun z _ => he z),← Finset.smul_sum,E.sum_comp f,Fintype.sum_prod_type]
  refine congrArg (w • ·) (Finset.sum_congr rfl (fun a _ => ?_))
  exact Fintype.sum_prod_type (fun b : M × T => f (a,b))

/-- Reindex the actual positive records of one ranked job fiber to its
literal edge reply, Pauli and terminal clocks, and apply its physical
first-high bound. The same accepted-cut reader is used for every
retained original graph pad. -/
theorem originalRankedGraphLiteralHigh_fiber {A O S Raw : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] [Fintype Raw] {K : ℕ}
    (front prior Vfy : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (cap start : ℕ)
    (kind : PreparationTreeKind) (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies d))) (baseColors : Qubits (kind.copies d))
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) (cutoff : ℕ)
    (weight : ℝ) (hWeight : 0 ≤ weight) :
    let m := kind.copies d
    let plans := originalRankedPreparationPlans kind v d bits π before after order
    let base := plans baseRank baseColors
    let addr := originalRankedPreparationCopy kind v d bits π before after order baseRank baseColors
    let geo := fun r c => originalRankedPreparationPlans_geometry kind v d bits π before after order baseRank r baseColors c
    ∀ (row : Raw → Equiv.Perm (Fin m) → Qubits m → O → ℂ)
      (high : Raw → Equiv.Perm (Fin m) → Qubits m → Bool)
      (record : MBQCOriginalRankedGraphRecord P base S cap start)
      (E : Raw ≃ Path P start record.count × FutureUseMasks record.width 0 record.count × record.Tail)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ k c, MBQCOriginalRosterCoherentSide P.n (plans k c) S 0)
      (selected : ∀ k c, A ↪ Rows (plans k c))
      (columns : ∀ k c, ∀ i : Fin (plans k c).length, 0 < (plans k c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → Qubits m → Prop) [DecidablePred (Function.uncurry active)]
      (observe : Raw → Equiv.Perm (Fin m) → Qubits m → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)),
    (∀ f k c, active k c → ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (observe f k c)) →
    (∀ k c, active k c → u.cipher = (w k c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geo k c) S 0)) →
    (∀ k c, active k c → mbqcOriginalRosterGeometryCharacters (geo k c) 0 u.charge = (w k c).charge) →
    (∀ k c, (w k c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans k c)) η) →
    (∀ k c i, i ∉ mbqcTouchedCopies (plans k c) marks → (w k c).charge i = 0) →
    (∀ f k c, high f k c =
      decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport base addr marks
        (record.onPath (E f).1 (E f).2.1 record.terminal).pauli).card)) →
    (∀ f k c, row f k c =
      if active k c then
        let q := (record.onPath (E f).1 (E f).2.1 (E f).2.2).transport (geo k c)
        q.selectedPairedOutput (columns k c) (w k c) (w k c) q.frames q.frames
          (selected k c) aux (observe f k c) else 0) →
    acceptedL1 (∑ f : Raw, (m.factorial : ℂ)⁻¹ • ∑ k : Equiv.Perm (Fin m),
      ((2 : ℂ)^m)⁻¹ • ∑ c : Qubits m,
        if high f k c then (weight : ℂ) • row f k c else 0) ≤
      weight * ((3/4 : ℝ)^(cutoff+1) * refMass (liveReference (Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher) := by
  intro m plans base addr geo row high record E u w selected columns active _ observe
    hObserve hCipher hCharge hClear hTouched hEvent hRow
  let Obs a q t := observe (E.symm (a,q,t))
  let supporter (p : Path P start record.count × FutureUseMasks record.width 0 record.count × record.Tail) :=
    cutoff+1 ≤ (originalRankedPreparationDetectedSupport base addr marks (record.onPath p.1 p.2.1 record.terminal).pauli).card
  let out (p : Path P start record.count × FutureUseMasks record.width 0 record.count × record.Tail) k c :=
    if active k c then
      let q := (record.onPath p.1 p.2.1 p.2.2).transport (geo k c)
      q.selectedPairedOutput (columns k c) (w k c) (w k c) q.frames q.frames
        (selected k c) aux (Obs p.1 p.2.1 p.2.2 k c) else 0
  have hPhase := originalRankedPreparationGraphHighAccepted_onPaths front prior Vfy P lam C decode cap start kind v d bits π
    before after order baseRank baseColors marks η hη aux (cutoff+1) record u w selected columns active Obs
    (fun a q t k c => hObserve (E.symm (a,q,t)) k c) hCipher hCharge hClear hTouched
  have he (f : Raw) (k : Equiv.Perm (Fin m)) (c : Qubits m) : row f k c = out (E f) k c := by
    unfold out Obs
    rw [E.symm_apply_apply]
    exact hRow f k c
  have hGuard (f : Raw) (k : Equiv.Perm (Fin m)) (c : Qubits m) :
      (if high f k c then (weight : ℂ) • row f k c else 0) =
      if supporter (E f) then (weight : ℂ) • out (E f) k c else 0 := by
    rw [he,hEvent]
    by_cases hs : supporter (E f)
    · have ht := decide_eq_true hs
      rw [show decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport base addr marks
        (record.onPath (E f).1 (E f).2.1 record.terminal).pauli).card) = true from ht,if_pos hs,if_pos rfl]
    · have ht := decide_eq_false hs
      rw [show decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport base addr marks
        (record.onPath (E f).1 (E f).2.1 record.terminal).pauli).card) = false from ht,if_neg hs,if_neg Bool.false_ne_true]
  simp only [hGuard]
  rw [rankedLiteralHigh_mean_reindex E supporter out,acceptedL1_scale_nonneg _ weight hWeight]
  exact mul_le_mul_of_nonneg_left hPhase hWeight

end

end QSampVerif.HNTest.NativeMeasurement
