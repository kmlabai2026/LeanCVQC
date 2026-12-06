import Theorems.Lem_QSampVerif_ProtocolNativePristineCanonicalRawCoordinates
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileRead
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameMean

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option cleanup.letToHave false
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry
  protocolCoinPrecision protocolScale protocolPreparationFrontSetup
  protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- Change to the same supported frame pairs before averaging an
original roster's contribution to the common public record. -/
theorem graphRecordedFrameMean_rankedFramePairs {V F G U B I A T Y : Type*}
    [Fintype V] [Fintype F] [Fintype G] [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (profile : V → Prop)
    (read : V → Y) (row : V → F → G → U → B → I → A → T → Y)
    (hRead : ∀ v, profile v → read v = ∑ f : F, ∑ g : G, graphRecordedFrameMean scale pass (row v f g)) :
    (Fintype.card V : ℝ)⁻¹ • (∑ v : V, if profile v then read v else 0) =
      ∑ f : F, ∑ g : G, graphRecordedFrameMean scale pass fun u a i θ τ =>
        (Fintype.card V : ℝ)⁻¹ • ∑ v : V, if profile v then row v f g u a i θ τ else 0 := by
  let pair (v : V) (fg : F × G) := graphRecordedFrameMean scale pass (row v fg.1 fg.2)
  have hGuard (v : V) : (if profile v then read v else 0) =
      ∑ fg : F × G, if profile v then pair v fg else 0 := by
    by_cases h : profile v
    · simp only [if_pos h,Fintype.sum_prod_type,pair]
      exact hRead v h
    · simp only [if_neg h,Finset.sum_const_zero]
  simp only [hGuard]
  rw [Finset.sum_comm,Finset.smul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ =>
    graphRecordedFrameMean_rankedRoster scale pass profile (fun v => row v f g)

/-- At one common raw source cell, every actual roster contributes its
literal recorded graph frame sum on the admitted mode profile. The
rank average keeps its original denominator and goes inside each
physical frame mean on the common Bell and graph record. -/
theorem protocolNativePristineRankedProfileRawReader_frameMeans {S : QFHEScheme} {F G U B I A Q : Type*}
    [Fintype F] [Fintype G] [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype Q]
    (front prior V : ClassicalVerifier) (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (P : Prover) (suffixCap boundary : ℕ) (p : RSPPublicSetup) [NeZero p.side]
    (hK : K lam C = p.side*p.side) (hSize : M lam C ≤ p.side*p.side)
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (K lam C))) (family : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool)
    (profile : Fin T.card → Bool) (scale : ℝ) (pass : B → Prop)
    (row : Roster lam C → F → G → U → B → I → A → Q → Qubits width → ℂ) :
    let N := rspAttemptCount p.calibration (K lam C) p.defect
    let admitted (r : Roster lam C) := protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile
    let single := protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
      reference width T family majority q word neg
    let complete := protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
      reference width T family majority q word neg profile
    ∀ (cell : NativeSourcePristineGraphRawCell (S := S) P p N (K lam C) (M lam C) hK hSize (fun _ => default) reference T family),
    (∀ r, admitted r → cell.eval (single r) = ∑ f : F, ∑ g : G, graphRecordedFrameMean scale pass (row r f g)) →
    cell.eval complete = ∑ f : F, ∑ g : G, graphRecordedFrameMean scale pass (fun u a i θ τ =>
      (Fintype.card (Roster lam C) : ℝ)⁻¹ • ∑ r : Roster lam C, if admitted r then row r f g u a i θ τ else 0) := by
  intro N admitted single complete cell hRead
  let Raw := NativeSourcePristineGraphRawReader (S := S) (Y := Qubits width → ℂ)
    P p N (K lam C) (M lam C) hK hSize (fun _ => default) reference T family
  let value (read : Raw) : Qubits width → ℂ := cell.eval read
  let d := (Fintype.card (Roster lam C) : ℂ)⁻¹
  have hMean : cell.eval complete =
      (Fintype.card (Roster lam C) : ℂ)⁻¹ • ∑ r : Roster lam C, if admitted r then cell.eval (single r) else 0 := by
    let average : Raw := fun bg full outside raw outTags unchecked tail s tags =>
      d • ∑ r : Roster lam C, if admitted r then single r bg full outside raw outTags unchecked tail s tags else 0
    have hReader : complete = average := by
      funext bg full outside raw outTags unchecked tail s tags
      unfold complete protocolNativePristineRankedProfileRawReader average
      apply congrArg (d • ·)
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : admitted r
      · rw [if_pos h]
      · rw [if_neg h]
    have hDistribute : value average = d • ∑ r : Roster lam C, if admitted r then value (single r) else 0 := by
      rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
      simp only [value,average,NativeSourcePristineGraphRawCell.eval]
    exact (congrArg value hReader).trans hDistribute
  have hAction (x : Qubits width → ℂ) : (Fintype.card (Roster lam C) : ℂ)⁻¹ • x =
      (Fintype.card (Roster lam C) : ℝ)⁻¹ • x := by
    ext o
    simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [hMean,hAction]
  have hFinal := graphRecordedFrameMean_rankedFramePairs scale pass admitted (fun r => cell.eval (single r)) row hRead
  refine Eq.trans ?_ (hFinal.trans ?_)
  · apply congrArg ((Fintype.card (Roster lam C) : ℝ)⁻¹ • ·)
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : admitted r
    · simp only [if_pos h]
    · simp only [if_neg h]
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    apply congrArg (graphRecordedFrameMean scale pass)
    funext u a i θ τ
    apply congrArg ((Fintype.card (Roster lam C) : ℝ)⁻¹ • ·)
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : admitted v
    · simp only [if_pos h]
    · simp only [if_neg h]

end QSampVerif.HNTest.NativeMeasurement
