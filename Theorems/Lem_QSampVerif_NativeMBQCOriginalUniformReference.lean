import Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformUndo
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentPhysicalHistoryReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPlainProduct

set_option autoImplicit false
set_option maxHeartbeats 8600000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Live (plans : List MBQCCopyPlan) (k : ℕ) := ∀ j, MBQCOriginalRosterCopyWords plans k j

private abbrev Idle (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) :=
  ∀ j : {j : Fin plans.length // j ≠ i}, MBQCOriginalRosterCopyWords plans k j.val

private abbrev Copy (plans : List MBQCCopyPlan) (i : Fin plans.length) (t : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take t) → Bool

private def beforeLive (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    Live plans k ≃ Copy plans i r × Idle plans k i := by
  intro i r
  exact (Equiv.piSplitAt i _).trans
    ((Equiv.cast (congrArg (Copy plans i) (mbqcOriginalCopyProgress_current plans hk).1)).prodCongr (Equiv.refl _))

private def afterLive (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    Live plans (k+1) ≃ Copy plans i (r+1) × Idle plans k i := by
  intro i r
  let e := Equiv.piCongrRight (fun j : {a : Fin plans.length // a ≠ i} =>
    Equiv.cast (congrArg (Copy plans j.val) (mbqcOriginalCopyProgress_away plans hk j.val j.property)))
  exact (Equiv.piSplitAt i _).trans
    ((Equiv.cast (congrArg (Copy plans i) (mbqcOriginalCopyProgress_current plans hk).2)).prodCongr e)

private theorem beforeChart (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    mbqcOriginalRosterEdgeBefore plans S hk =
      (((beforeLive plans hk).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)) := by
  ext p : 1
  rfl

private theorem afterChart (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    mbqcOriginalRosterEdgeAfter plans S hk =
      (((afterLive plans hk).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)) := by
  ext p : 1
  rfl

/-- At an original whole-roster graph cut, the charged reference law
preserves the maximally mixed live register with precisely the same
external spectator density. The original public angle is arbitrary. -/
theorem mbqcOriginalRosterCutAt_coherentReference_live {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle) (Ω : Matrix S S ℂ) :
    mbqcOriginalRosterCutAt_coherentReference plans hk cap mode s a (liveReference (Live plans (k+1)) Ω) =
      liveReference (Live plans k) Ω := by
  let i := mbqcOriginalEdgeCopy plans hk
  let j := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let aux := liveReference (Idle plans k i) Ω
  let A := mbqcOriginalCopyAngles rows cols j 1 (a,())
  let angle := mbqcOriginalCopyAngleAt rows cols A
  let U := mbqcOriginalCopyPlacedUndo rows cols R angle (fun _ => 0) j
  let D := mbqcOriginalCopyReferenceLayout rows cols R j
  have hOut : (liveReference (Live plans (k+1)) Ω).submatrix F.symm F.symm =
      liveReference (Copy plans i (j+1)) aux := by
    have h := mbqcLiveReference_regroup (afterLive plans hk) Ω
    change (liveReference (Copy plans i (j+1)) aux).submatrix _ _ = _ at h
    rw [← afterChart plans S hk] at h
    change (liveReference (Copy plans i (j+1)) aux).submatrix F F = _ at h
    rw [← h]
    ext p q
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  have hIn : (liveReference (Copy plans i j) aux).submatrix E E = liveReference (Live plans k) Ω := by
    change (liveReference (Copy plans i j) aux).submatrix (mbqcOriginalRosterEdgeBefore plans S hk)
      (mbqcOriginalRosterEdgeBefore plans S hk) = _
    rw [beforeChart plans S hk]
    exact mbqcLiveReference_regroup (beforeLive plans hk) Ω
  have hPrior : D.prior (liveReference (Copy plans i (j+1)) aux) = liveReference (Copy plans i j) aux :=
    mbqcOriginalCopyReferenceLayout_prior_live (mbqcOriginalEdgeCopy_at plans hk) aux
  have hUndo : U * liveReference (Copy plans i j) aux * Uᴴ = liveReference (Copy plans i j) aux :=
    mbqcOriginalCopyPlacedUndo_live (mbqcOriginalEdgeCopy_at plans hk) angle (fun _ => 0) aux
  change (U * D.prior ((liveReference (Live plans (k+1)) Ω).submatrix F.symm F.symm) * Uᴴ).submatrix E E = _
  rw [hOut,hPrior,hUndo,hIn]

/-- The complete original raw reply and Pauli word at the active graph
cut preserve the incoming maximally mixed live reference while retaining
every idle, retired, and originally external coordinate. -/
theorem mbqcOriginalRosterCuts_coherentReference_live {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (a : (mbqcOriginalRosterCuts plans S cap mode step k).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k)
    (d : NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step k).width)
    (b : Bool) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits (step k).outW.length,
      ∑ q : NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step k).width ×
          NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step k).width,
        refMass (liveReference (Live plans (k+1)) Ω)
          ((mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step raw).nextSide a u q d b).cipher) =
      refMass (liveReference (Live plans k) Ω) u.cipher := by
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hCut : D = C := by unfold D C; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let laws (raw : Qubits (step k).outW.length) : C.CoherentLaw raw := ⟨
    mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩
  let W (Q : MBQCOriginalRosterCut plans S k (step k)) := NativeMeasuredWord Q.width
  let prior := liveReference (Live plans k) Ω
  let after := liveReference (Live plans (k+1)) Ω
  have hConst (X : MBQCOriginalRosterCut plans S k (step k)) (he : X = C) (a₀ : X.Angle) (d₀ : W X) :
      (∑ raw : Qubits (step k).outW.length, ∑ q : W X × W X,
        refMass after ((he.symm ▸ laws raw : X.CoherentLaw raw).nextSide a₀ u q d₀ b).cipher) =
      refMass prior u.cipher := by
    subst X
    change (∑ raw : Qubits (step k).outW.length, ∑ q : W C × W C,
      refMass after (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw a₀ u q d₀ b).cipher) = _
    rw [mbqcOriginalRosterCutAt_coherentReference_eq plans hk cap mode (step k) a₀ u d₀ b after]
    exact congrArg (fun M => refMass M u.cipher)
      (mbqcOriginalRosterCutAt_coherentReference_live plans hk cap mode (step k) a₀ Ω)
  exact hConst D hCut a d

end

end QSampVerif
