import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentSeed
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- On the original graph and terminal raw histories, the signed seed
replay is exactly the retained check applied to the actual native
Kraus product on the paired padded amplitudes. -/
theorem mbqcOriginalRosterSeedCoherentDensity_kraus (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) (seed : Seed plans) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let keys := List.ofFn seed.1
    let mask := List.ofFn seed.2
    let next := retainedNext plans keys mask V x
    let path := appendPath P start e t a b
    let book := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
    let history := adaptiveResourceHistory P next start (e+t) path []
    let K := adaptivePathKraus P next start (e+t) path []
    mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v seed =
      if validateCopies plans 0 keys mask V x history then
        K * Matrix.vecMulVec (u.ket book aux) (star (v.ket book aux)) * Kᴴ else 0 := by
  intro e t keys mask next path book history K
  have hK (w : MBQCOriginalRosterCoherentSide P.n plans S 0) :
      (adaptivePath P next start (e+t) path [] (w.ket book aux)).2 = K *ᵥ w.ket book aux :=
    (adaptivePathKraus_apply P next start (e+t) path [] _).symm
  have hHistory : (adaptivePath P next start (e+t) path [] (u.ket book aux)).1 = history :=
    congrArg Prod.fst (adaptivePath_eq_replay P next start (e+t) path [] (u.ket book aux))
  unfold mbqcOriginalRosterSeedCoherentDensity
  dsimp only
  change (if validateCopies plans 0 keys mask V x (adaptivePath P next start (e+t) path [] (u.ket book aux)).1 then
    Matrix.vecMulVec (adaptivePath P next start (e+t) path [] (u.ket book aux)).2
      (star (adaptivePath P next start (e+t) path [] (v.ket book aux)).2) else 0) = _
  rw [hHistory,hK u,hK v]
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
