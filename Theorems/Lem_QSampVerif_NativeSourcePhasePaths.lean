import Theorems.Lem_QSampVerif_NativeSourcePhaseDyads
import Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths
import Theorems.Lem_QSampVerif_NativeSourceComplexHistory

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- One retained phase on a literal packet and answer, refined by the
actual key and encryption seeds. The independent forced-axis and twirl
settings carry their original weights in the path expansion. -/
noncomputable def nativeSourcePhasePacketPaths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (z : Fin 4) (history : List NativeSourcePublicRecord)
    (r : NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    NativeSourceKetHistory n (k+1) :=
  let w := nativeSourceWidth n k
  let v := r.2.2
  let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
  let phase (W : SourceAxisRequest) (s : SourceRecord S κ L first) :=
    nativeSourcePhaseBranchKet S κ L first next c.anchor W c.decode f.2 z s ψ
  let save (φ : RetainedBasis w → ℂ) : NativeSourceKetHistory n (k+1) :=
    Finsupp.single (history++[r],φ ∘ retainedLayoutBasis w) 1
  let reconstructed (W : SourceAxisRequest) (tail : Layered (regularTagWidth w)) (s : SourceRecord S κ L first) :=
    save (retainedRecordedKet v (runLayered tail (phase W s ∘ retainedLayoutBasis w)))
  match f.1.1 with
  | none =>
    if f.1.2 then
      ∑ s ∈ select (preparationQuestion 9 c.axes), reconstructed c.axes (reconstructionCircuit (retainedLabelLayout w) c.axes) s
    else
      ∑ s ∈ select (preparationQuestion 9 c.axes),
        if v = preparationBits (oldSourceLabel S κ L first c.axes c.decode s) then save (phase c.axes s) else 0
  | some i =>
    ((1 / 2 : ℝ)^i.val) • ∑ coins : Qubits i.val,
      (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ W : SourceAxisRequest, ∑ s ∈ select (forcedSourceQuestion i W),
        reconstructed (forcedSourceAxes i W) (defectRecordedTail w c.axes i f.1.2 coins) s

private theorem nativeSourcePhasePacketPaths_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily) (z : Fin 4)
    (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
    nativeSourceKetDensity n (k+1) (nativeSourcePhasePacketPaths k S κ L first next c f z h r ψ) =
      Finsupp.single (h++[r]) (Matrix.reindex e e
        (nativeSourceFilteredPolarizedFamily S κ L first next c.anchor c.axes c.decode
          (nativeSourcePublicSelection S κ L first (r.1,r.2.1)) (Matrix.vecMulVec ψ (star ψ)) f z r.2.2)) := by
  intro e
  let lift := (Finsupp.lsingle (h++[r])).comp
    (Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap
  let D := nativeSourceKetDensity n (k+1)
  have hSave (φ : RetainedBasis (nativeSourceWidth n k) → ℂ) :
      D (Finsupp.single (h++[r],φ ∘ retainedLayoutBasis (nativeSourceWidth n k)) 1) =
        lift (Matrix.vecMulVec φ (star φ)) := by
    simp only [D,nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul,lift,
      LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv,Finsupp.lsingle_apply]
    rfl
  change D (nativeSourcePhasePacketPaths k S κ L first next c f z h r ψ) =
    lift (nativeSourceFilteredPolarizedFamily S κ L first next c.anchor c.axes c.decode
      (nativeSourcePublicSelection S κ L first (r.1,r.2.1)) (Matrix.vecMulVec ψ (star ψ)) f z r.2.2)
  rw [nativeSourceFilteredPolarizedFamily_dyads]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b
    · simp only [nativeSourcePhasePacketPaths,Bool.false_eq_true,if_false,map_sum]
      apply Finset.sum_congr rfl
      intro s _
      split
      · exact hSave _
      · simp only [map_zero]
    · simp only [nativeSourcePhasePacketPaths,if_true,map_sum,hSave]
  | some i =>
    simp only [nativeSourcePhasePacketPaths,map_smul,map_sum,hSave]

/-- Feed the same actual reports to every later verifier operation for a
full local phase. Each term is an unnormalized native path ket. -/
noncomputable def nativeSourcePhaseKetStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k))
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily) (z : Fin 4) :
    NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p =>
    ∑ r ∈ nativeSourceQuestionSupport S κ L first (choose p.1).reference,
      nativeSourcePhasePacketPaths k S κ L first next (choose p.1) f z p.1 r p.2

theorem nativeSourceKetDensity_phase {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (z : Fin 4) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeSourcePhaseKetStep k S κ L (first k) (next k) (choose k) f z x) =
      nativeSourcePolarizedTransformComplex S κ L first next choose k f z (nativeSourceKetDensity n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    let P := nativeSourcePolarizedTransformComplex S κ L first next choose k f z
    have hScale (ρ : NativeSourcePublicState n k) : P (c • ρ) = c • P ρ := (P.restrictScalars ℝ).map_smul c ρ
    simp only [nativeSourcePhaseKetStep,nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    rw [hScale]
    apply congrArg (fun ρ : NativeSourcePublicState n (k+1) => c • ρ)
    change nativeSourceKetDensity n (k+1) _ = P _
    unfold P
    rw [nativeSourcePolarizedTransformComplex_single]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun r _ => nativeSourcePhasePacketPaths_density (n := n) k S κ L
      (first k) (next k) (choose k p.1) f z p.1 r p.2)

end QSampVerif.HNTest.NativeLabel
