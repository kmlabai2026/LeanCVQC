import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRead
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentHistory

set_option autoImplicit false
set_option maxHeartbeats 7400000
set_option maxRecDepth 9950

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

private theorem amplitudeDyad_polarization {n : ℕ} (u v : QState n) :
    Matrix.vecMulVec u (star v) = (1/4 : ℂ) •
      (amplitudeDensity (u+v) - amplitudeDensity (u-v) + Complex.I •
        (amplitudeDensity (u+Complex.I • v) - amplitudeDensity (u-Complex.I • v))) := by
  ext i j
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.star_apply,star_add,star_sub,star_mul,smul_eq_mul,Complex.star_def,
    Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem nativeLinear_eq_onDyad {n : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (F G : Den n →ₗ[ℂ] Y) (h : ∀ z, F (amplitudeDensity z) = G (amplitudeDensity z)) (u v : QState n) :
    F (Matrix.vecMulVec u (star v)) = G (Matrix.vecMulVec u (star v)) := by
  simp only [amplitudeDyad_polarization,map_smul,map_add,map_sub,h]

private theorem nativePath_trace_congr (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (raw : Path P start h) (past : Transcript) (u v : QState P.n) :
    (adaptivePath P next start h raw past u).1 = (adaptivePath P next start h raw past v).1 := by
  rw [adaptivePath_eq_replay P next start h raw past u,adaptivePath_eq_replay P next start h raw past v]

private theorem conjugation_dyad {n : ℕ} (A : Den n) (u v : QState n) :
    physicalConjugation A (Matrix.vecMulVec u (star v)) = Matrix.vecMulVec (A *ᵥ u) (star (A *ᵥ v)) := by
  change A * Matrix.vecMulVec u (star v) * Aᴴ = _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- At every exact original graph and terminal raw path, the same
reindexed instrument acts on both sides of any native input dyad.
The strict original copy validation uses the original transcript. -/
theorem mbqcOriginalRosterGraphTerminal_reindexed_cross (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum) (u v : QState P.n) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let next := retainedNext plans keys mask V x
    let records := adaptiveRecords P next start e a []
    let tr := records.map Prod.snd
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start records
    let B := mbqcOriginalRosterReplay plans keys mask V x tr
    let cap := V.msgBound x
    let mode j := (B j).choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let maskAt := mbqcOriginalRosterReplayMask plans S cap B step
    let E := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let y := E (mbqcOriginalRosterReplayKeys plans 0 B,MBQCOriginalCopyChoices.ofFunction maskAt 0 e)
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let angle := mbqcOriginalRosterAngles D default 0 e y.2.1
    let leaf (w : QState P.n) := adaptivePath P next start (e+t) (appendPath P start e t a b) [] w
    mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw b y.1 y.2.1
      (nativePacketPhysicalSuffix m step (fun j => (D j).message (angle j)) raw
        (fun j => (D j).select) (fun j => (D j).accept) 0 e y.2.2 (Matrix.vecMulVec u (star v))) =
      if validateCopies plans 0 keys mask V x (leaf u).1 = true then Matrix.vecMulVec (leaf u).2 (star (leaf v).2) else 0 := by
  intro e t next records tr step raw B cap mode D m maskAt E y default angle leaf
  let A := adaptivePathKraus P next start (e+t) (appendPath P start e t a b) []
  let valid := validateCopies plans 0 keys mask V x (leaf u).1 = true
  let F := (mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw b y.1 y.2.1).comp
    (nativePacketPhysicalSuffix m step (fun j => (D j).message (angle j)) raw
      (fun j => (D j).select) (fun j => (D j).accept) 0 e y.2.2)
  let G : Den P.n →ₗ[ℂ] Den P.n := if valid then physicalConjugation A else 0
  have hOutput (w : QState P.n) : (leaf w).2 = A *ᵥ w := (adaptivePathKraus_apply P next start _ _ [] w).symm
  have hAccept (w : QState P.n) : (leaf w).1 = (leaf u).1 := nativePath_trace_congr P next start _ _ [] w u
  have hDiag (w : QState P.n) : F (amplitudeDensity w) = G (amplitudeDensity w) := by
    have h := mbqcOriginalRosterGraphTerminal_reindexed P plans S keys mask V x start hCols a b w
    change F (amplitudeDensity w) =
      if validateCopies plans 0 keys mask V x (leaf w).1 = true then amplitudeDensity (leaf w).2 else 0 at h
    rw [hAccept,hOutput] at h
    rw [h]
    change (if valid then amplitudeDensity (A *ᵥ w) else 0) = G (amplitudeDensity w)
    by_cases hh : valid
    · simp only [G,hh,if_true,amplitudeDensity,conjugation_dyad]
    · simp only [G,hh,if_false,LinearMap.zero_apply]
  change F (Matrix.vecMulVec u (star v)) = if valid then Matrix.vecMulVec (leaf u).2 (star (leaf v).2) else 0
  rw [nativeLinear_eq_onDyad F G hDiag,hOutput,hOutput]
  by_cases h : valid
  · simp only [G,h,if_true,conjugation_dyad]
  · simp only [G,h,if_false,LinearMap.zero_apply]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
