import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentCut

set_option autoImplicit false
set_option maxHeartbeats 7400000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Word {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The exact original roster instrument at a fixed complete raw
response, including its charged branch transport on the same pads. -/
structure MBQCOriginalRosterCut.CoherentLaw {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S]
    {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s) (raw : Qubits s.outW.length) where
  nextSide : D.Angle → MBQCOriginalRosterCoherentSide n plans S k → Word D × Word D → Word D → Bool →
    MBQCOriginalRosterCoherentSide n plans S (k+1)
  average : ∀ (a : D.Angle) (next : MBQCOriginalRosterKeys plans (k+1)) (aux : Matrix S S ℂ)
    (u v : MBQCOriginalRosterCoherentSide n plans S k),
    let A := answerOperator s (D.message a) raw
    let old (p : Word D × Word D) := ((D.keys raw).symm (next,a,p)).1
    let advance := nextSide a
    (Fintype.card (Word D × Word D) : ℂ)⁻¹ • (∑ p : Word D × Word D, if D.select raw+p.1 ∈ D.accept then
      Matrix.vecMulVec (A *ᵥ u.ket (old p) aux) (star (A *ᵥ v.ket (old p) aux)) else 0) =
    ∑ q : Word D × Word D, ∑ d ∈ D.accept, ∑ b : Bool, ∑ b' : Bool,
      Matrix.vecMulVec ((advance u q d b).ket next aux) (star ((advance v q d b').ket next aux))

/-- Each strict graph clock has its charged instrument on the original
chronological public command and exact complete raw reply. -/
def mbqcOriginalRosterCuts_coherentLaw {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : Qubits (step k).outW.length) : (mbqcOriginalRosterCuts plans S cap mode step k).CoherentLaw raw := by
  have h : mbqcOriginalRosterCuts plans S cap mode step k = mbqcOriginalRosterCutAt plans S hk cap mode (step k) := by
    rw [mbqcOriginalRosterCuts,dif_pos hk]
  exact h.symm ▸ (⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩ :
      (mbqcOriginalRosterCutAt plans S hk cap mode (step k)).CoherentLaw raw)

private theorem physicalConjugation_cross {n : ℕ}
    (A : Matrix (Qubits n) (Qubits n) ℂ) (u v : Qubits n → ℂ) :
    physicalConjugation A (Matrix.vecMulVec u (star v)) = Matrix.vecMulVec (A *ᵥ u) (star (A *ᵥ v)) := by
  change A * Matrix.vecMulVec u (star v) * Aᴴ = _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- The original charged advance at the observed public angle. The
total family is used only through the admitted graph window. -/
def mbqcOriginalRosterCoherentAdvance {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (j : ℕ) (w : MBQCOriginalRosterCoherentSide n plans S j)
    (q : Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (d : Word (mbqcOriginalRosterCuts plans S cap mode step j)) (b : Bool) : MBQCOriginalRosterCoherentSide n plans S (j+1) :=
  if hj : j < mbqcPlanEdgeRounds plans then
    (mbqcOriginalRosterCuts_coherentLaw plans hj cap mode step (raw j)).nextSide (angle j) w q d b
  else ⟨0,0,fun _ _ => 0⟩

/-- The full original retained roster graph block implements its exact
coherent source Fourier expansion. The complete original fixed raw
replies, public angles, and every surviving original private key are
shared between ket and bra; Fourier choices remain separate. -/
theorem nativeMBQCOriginalRosterCoherentSuffix_density {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (finish : ∀ j, MBQCOriginalRosterKeys plans j) (aux : Matrix S S ℂ)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans) (u v : MBQCOriginalRosterCoherentSide n plans S k) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let msg j := (D j).message (angle j)
    let select j := (D j).select
    let accept j := (D j).accept
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let seed j l (t : FutureUseMasks m j l) (L R : MBQCOriginalRosterCoherentSide n plans S j) :=
      let key := mbqcOriginalRosterDeferredKeys D raw angle finish j l t
      Matrix.vecMulVec (L.ket key aux) (star (R.ket key aux))
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ • (∑ tape : FutureUseMasks m k h,
      nativePacketPhysicalSuffix m step msg raw select accept k h tape (seed k h tape u v)) =
    nativeCoherentFramedSuffix m accept advance advance (fun j => seed j 0 ()) k h u v := by
  intro D m msg select accept advance seed
  apply nativeCoherentFramedSuffix_eq_physical m step msg raw select accept advance advance seed
    (mbqcPlanEdgeRounds plans) _ k h hk u v
  intro j l hj tail L R
  let law : (D j).CoherentLaw (raw j) := mbqcOriginalRosterCuts_coherentLaw plans (by omega) cap mode step (raw j)
  have h := law.average (angle j) (mbqcOriginalRosterDeferredKeys D raw angle finish (j+1) l tail) aux L R
  simp only [seed,mbqcOriginalRosterDeferredKeys,physicalConjugation_cross,advance,mbqcOriginalRosterCoherentAdvance,
    dif_pos (show j < mbqcPlanEdgeRounds plans by omega)]
  exact h

end

end QSampVerif
