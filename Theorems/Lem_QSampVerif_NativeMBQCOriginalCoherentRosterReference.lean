import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCopyAdvanceReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentCut

set_option autoImplicit false
set_option maxHeartbeats 8300000
set_option maxRecDepth 11900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical MatrixOrder ComplexOrder

noncomputable section

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- Pull back an arbitrary ciphertext reference through the actual
addressed original cut, keeping every idle copy and all original
retired/source/prover spectators in its common native reference. -/
def mbqcOriginalRosterCutAt_coherentReference {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (Ω : Matrix (MBQCOriginalRosterBasis plans S (k+1)) (MBQCOriginalRosterBasis plans S (k+1)) ℂ) :
    Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ :=
  let i := mbqcOriginalEdgeCopy plans hk
  let j := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let angles := mbqcOriginalCopyAngles rows cols j 1 (a,())
  let U := mbqcOriginalCopyPlacedUndo rows cols R (mbqcOriginalCopyAngleAt rows cols angles) (fun _ => 0) j
  let D := mbqcOriginalCopyReferenceLayout rows cols R j
  (U * D.prior (Ω.submatrix F.symm F.symm) * Uᴴ).submatrix E E

/-- The original full roster's charged ciphertext cut has its exact
common reference law, summing the full original prover replies and
every physical Pauli coefficient at that cut. -/
theorem mbqcOriginalRosterCutAt_coherentReference_eq {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k)
    (d : W (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool)
    (Ω : Matrix (MBQCOriginalRosterBasis plans S (k+1)) (MBQCOriginalRosterBasis plans S (k+1)) ℂ) :
    ∑ raw : Qubits s.outW.length, ∑ q : W (mbqcOriginalRosterCutAt plans S hk cap mode s) ×
        W (mbqcOriginalRosterCutAt plans S hk cap mode s),
      refMass Ω (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b).cipher =
      refMass (mbqcOriginalRosterCutAt_coherentReference plans hk cap mode s a Ω) u.cipher := by
  let i := mbqcOriginalEdgeCopy plans hk
  let j := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let angles := mbqcOriginalCopyAngles rows cols j 1 (a,())
  let current := u.focus hk
  let ρ := Ω.submatrix F.symm F.symm
  let C := mbqcOriginalRosterCutAt plans S hk cap mode s
  let advance (raw : Qubits s.outW.length) (q : W C × W C) :=
    mbqcOriginalCopyCoherentAdvance current cap s raw (mode i) angles q d b
  have hEdge : j < (brickworkEdges rows cols).length := mbqcOriginalEdgeCopy_at plans hk
  have hRaw (raw : Qubits s.outW.length) (q : W C × W C) :
      refMass Ω (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b).cipher =
        refMass ρ (advance raw q).cipher :=
    refMass_reindex_columns _ Ω F
  let U := mbqcOriginalCopyPlacedUndo rows cols R (mbqcOriginalCopyAngleAt rows cols angles) (fun _ => 0) j
  let D := mbqcOriginalCopyReferenceLayout rows cols R j
  let prior := U * D.prior ρ * Uᴴ
  have hCopy : (∑ raw : Qubits s.outW.length, ∑ q : W C × W C, refMass ρ (advance raw q).cipher) =
      refMass prior current.cipher :=
    mbqcOriginalCopyCoherentAdvance_reference hEdge current cap s (mode i) angles d b ρ
  simp only [hRaw]
  exact hCopy.trans (refMass_reindex_columns u.cipher prior E.symm)

/-- The pulled-back complete original ciphertext reference is positive
and has the same mass. It depends only on that original public cut
and the common terminal reference. -/
theorem mbqcOriginalRosterCutAt_coherentReference_density {n k : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (Ω : Matrix (MBQCOriginalRosterBasis plans S (k+1)) (MBQCOriginalRosterBasis plans S (k+1)) ℂ)
    (hΩ : Ω.PosSemidef) :
    let prev := mbqcOriginalRosterCutAt_coherentReference plans hk cap mode s a Ω
    prev.PosSemidef ∧ prev.trace = Ω.trace := by
  intro prev
  let i := mbqcOriginalEdgeCopy plans hk
  let j := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let angles := mbqcOriginalCopyAngles rows cols j 1 (a,())
  let U := mbqcOriginalCopyPlacedUndo rows cols R (mbqcOriginalCopyAngleAt rows cols angles) (fun _ => 0) j
  let D := mbqcOriginalCopyReferenceLayout rows cols R j
  let ρ := Ω.submatrix F.symm F.symm
  let prior := D.prior ρ
  change ((U * prior * Uᴴ).submatrix E E).PosSemidef ∧
    ((U * prior * Uᴴ).submatrix E E).trace = Ω.trace
  refine ⟨((D.prior_pos ρ (hΩ.submatrix F.symm)).mul_mul_conjTranspose_same U).submatrix E,?_⟩
  have hIsometry := mbqcOriginalCopyPlacedUndo_isometry rows cols R (mbqcOriginalCopyAngleAt rows cols angles) (fun _ => 0) j
  have hU : Uᴴ*U = 1 := by
    ext p q
    have h := congrFun (congrFun hIsometry p) q
    by_cases hp : p = q <;> simpa only [Matrix.one_apply,hp,if_true,if_false] using h
  calc
    _ = (U * prior * Uᴴ).trace := E.sum_comp (fun x => (U * prior * Uᴴ) x x)
    _ = prior.trace := by rw [Matrix.trace_mul_cycle,hU,Matrix.one_mul]
    _ = ρ.trace := D.prior_trace ρ
    _ = _ := F.symm.sum_comp (fun x => Ω x x)

end

end QSampVerif
