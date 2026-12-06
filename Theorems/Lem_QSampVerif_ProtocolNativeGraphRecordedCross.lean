import Theorems.Lem_QSampVerif_ProtocolNativeGraphCrossObserver
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphFullUnion

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 13100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private theorem weightedGraphOutput_real {I : Type*} [Fintype I] (w : I → ℝ) (l : I → ℂ) :
    (∑ i, (w i : ℂ) * l i).re = ∑ i, w i * (l i).re := by
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem weightedGraphOutput_positive_norm {I : Type*} [Fintype I] (w : I → ℝ) (l : I → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, l i = ((l i).re : ℂ) ∧ 0 ≤ (l i).re) :
    ‖∑ i, (w i : ℂ) * l i‖ = ∑ i, w i * (l i).re := by
  have hL (i : I) : (w i : ℂ) * l i = ((w i*(l i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,← (hl i).1]
  simp only [hL,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hl i).2)]

/-- A single common raw partition, including an arbitrary high-event
indicator in its nonnegative weight, retains the geometric mean of
the two actual positive accepted outputs. -/
theorem graphWeightedCross_acceptedL1_le {I O : Type*} [Fintype I] [Fintype O]
    (w : I → ℝ) (cross left right : I → O → ℂ) (hw : ∀ i, 0 ≤ w i)
    (hL : ∀ i o, left i o = ((left i o).re : ℂ) ∧ 0 ≤ (left i o).re)
    (hR : ∀ i o, right i o = ((right i o).re : ℂ) ∧ 0 ≤ (right i o).re)
    (hCross : ∀ i o, ‖cross i o‖ ≤ Real.sqrt (left i o).re * Real.sqrt (right i o).re) :
    acceptedL1 (∑ i, (w i : ℂ) • cross i) ≤
      Real.sqrt (acceptedL1 (∑ i, (w i : ℂ) • left i)) * Real.sqrt (acceptedL1 (∑ i, (w i : ℂ) • right i)) := by
  let l (o : O) := ∑ i, w i * (left i o).re
  let r (o : O) := ∑ i, w i * (right i o).re
  have hLeft (o : O) : 0 ≤ l o := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hL i o).2
  have hRight (o : O) : 0 ≤ r o := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hR i o).2
  simp only [acceptedL1,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑ o, Real.sqrt (l o) * Real.sqrt (r o) := by
      exact Finset.sum_le_sum fun o _ => graphWeightedCross_sum_le w _ _ _ hw (fun i => (hL i o).2)
        (fun i => (hR i o).2) (fun i => hCross i o)
    _ ≤ Real.sqrt (∑ o, l o) * Real.sqrt (∑ o, r o) := Real.sum_sqrt_mul_sqrt_le _ hLeft hRight
    _ = _ := by
      simp only [weightedGraphOutput_positive_norm w _ hw (fun _ => hL _ _),
        weightedGraphOutput_positive_norm w _ hw (fun _ => hR _ _)]
      rfl

end

end QSampVerif.HNTest.NativeMeasurement

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The literal original paired graph record is controlled by the two
same-frame positive records under its actual selected-pad observer. -/
theorem selectedPairedOutput_observedCross {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {p : List MBQCCopyPlan} {cap start : ℕ} (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (l b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count)
    (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe) (o : O) :
    let left := (r.withFrameTape l).selectedPositiveOutput hCols u selected aux observe
    let right := (r.withFrameTape b).selectedPositiveOutput hCols v selected aux observe
    ‖r.selectedPairedOutput hCols u v l b selected aux observe o‖ ≤ Real.sqrt (left o).re * Real.sqrt (right o).re := by
  intro left right
  let State := MBQCOriginalRosterCoherentSide P.n p S 0
  let Frame := MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count
  let Dec := NativeFramedOutcomes r.width r.accepts 0 r.count
  let Pad := A → ZMod 2 × ZMod 2
  let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
  let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
  let out (u : State) (w : Frame) (d : Dec) := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d w u
  let value (u v : State) (l b : Frame) (i : Dec × Pad) :=
    let U := out u l i.1
    let W := out v b i.1
    observe i.2 (mbqcOriginalTerminalSelectedCoherentAt selected r.correction i.2 aux
      (r.matrix hCols U) (r.matrix hCols W) (U.clear ∘ E.symm) (W.clear ∘ E.symm) (F U.charge) (F W.charge)) o
  let w := (Fintype.card Pad : ℝ)⁻¹
  have hw : 0 ≤ w := by unfold w; positivity
  have val_eq (u v : State) (l b : Frame) : r.selectedPairedOutput hCols u v l b selected aux observe o =
      ∑ i : Dec × Pad, (w : ℂ) * value u v l b i := by
    unfold selectedPairedOutput
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,Complex.ofReal_inv,Complex.ofReal_natCast,Finset.mul_sum]
    rfl
  have hPos (u : State) (l : Frame) (i : Dec × Pad) : 0 ≤ (value u u l l i).re :=
    (hObserve.positive i.2 _ (mbqcOriginalTerminalSelectedCoherentAt_pos _ _ _ _ _ _ _) o).2
  have hCross (i : Dec × Pad) : ‖value u v l b i‖ ≤ Real.sqrt (value u u l l i).re * Real.sqrt (value v v b b i).re :=
    mbqcOriginalTerminalSelectedCoherentAt_observedCross hObserve selected r.correction aux i.2 o _ _ _ _ _ _
  have hL : (left o).re = ∑ i : Dec × Pad, w * (value u u l l i).re := by
    have h := congrFun (r.selectedPairedOutput_diagonalFrame hCols u l selected aux observe) o
    exact (congrArg Complex.re (h.symm.trans (val_eq u u l l))).trans (weightedGraphOutput_real _ _)
  have hR : (right o).re = ∑ i : Dec × Pad, w * (value v v b b i).re := by
    have h := congrFun (r.selectedPairedOutput_diagonalFrame hCols v b selected aux observe) o
    exact (congrArg Complex.re (h.symm.trans (val_eq v v b b))).trans (weightedGraphOutput_real _ _)
  rw [val_eq,hL,hR]
  exact graphWeightedCross_sum_le (fun _ => w) _ _ _ (fun _ => hw) (hPos u l) (hPos v b) hCross

/-- A common literal exceptional event is charged by the geometric
mean of the accepted diagonal exceptions. The roster, raw replies,
Fourier frames and selector may vary in the shared record index. -/
theorem selectedPairedOutput_centeredException_le {I A O S : Type*}
    [Fintype I] [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    (p : I → List MBQCCopyPlan) (cap start : ℕ)
    (record : ∀ i, MBQCOriginalRankedGraphRecord P (p i) S cap start)
    (hCols : ∀ i, ∀ j : Fin (p i).length, 0 < (p i)[j].shape.columns)
    (u v : ∀ i, MBQCOriginalRosterCoherentSide P.n (p i) S 0)
    (l b : ∀ i, MBQCOriginalCopyChoices (fun _ => Bool) 0 (record i).count)
    (selected : ∀ i, A ↪ Rows (p i)) (aux : I → Matrix S S ℂ)
    (observe : I → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ∀ i, ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe i))
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (high : I → Bool)
    (ideal : O → ℝ) (hIdeal : ∀ o, 0 ≤ ideal o) (hTotal : ∑ o, ideal o = 1) :
    let cross i := (record i).selectedPairedOutput (hCols i) (u i) (v i) (l i) (b i) (selected i) (aux i) (observe i)
    let left i := ((record i).withFrameTape (l i)).selectedPositiveOutput (hCols i) (u i) (selected i) (aux i) (observe i)
    let right i := ((record i).withFrameTape (b i)).selectedPositiveOutput (hCols i) (v i) (selected i) (aux i) (observe i)
    let keep (out : I → O → ℂ) := ∑ i, if high i then (weight i : ℂ) • out i else 0
    acceptedL1 (centerAccepted (fun o => (ideal o : ℂ)) (keep cross)) ≤
      2 * (Real.sqrt (acceptedL1 (keep left)) * Real.sqrt (acceptedL1 (keep right))) := by
  intro cross left right keep
  let w (i : I) : ℝ := if high i then weight i else 0
  have hw (i : I) : 0 ≤ w i := by unfold w; split <;> simp [hWeight]
  have hKeep (out : I → O → ℂ) : (∑ i, (w i : ℂ) • out i) = keep out := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : high i <;> simp only [w,hi,Bool.false_eq_true,if_false,if_true,Complex.ofReal_zero,zero_smul]
  have hLeft (i : I) (o : O) : left i o = ((left i o).re : ℂ) ∧ 0 ≤ (left i o).re :=
    ((record i).withFrameTape (l i)).selectedPositiveOutput_positive (hCols i) (u i) (selected i) (aux i) (observe i) (hObserve i) o
  have hRight (i : I) (o : O) : right i o = ((right i o).re : ℂ) ∧ 0 ≤ (right i o).re :=
    ((record i).withFrameTape (b i)).selectedPositiveOutput_positive (hCols i) (v i) (selected i) (aux i) (observe i) (hObserve i) o
  have hCross (i : I) (o : O) : ‖cross i o‖ ≤ Real.sqrt (left i o).re * Real.sqrt (right i o).re :=
    (record i).selectedPairedOutput_observedCross (hCols i) (u i) (v i) (l i) (b i) (selected i) (aux i) (observe i) (hObserve i) o
  have h := graphWeightedCross_acceptedL1_le w cross left right hw hLeft hRight hCross
  rw [hKeep,hKeep,hKeep] at h
  exact (originalAcceptedGraphHigh_center_le ideal hIdeal hTotal (keep cross)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))

end

end QSampVerif.MBQCOriginalRankedGraphRecord
