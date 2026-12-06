import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierReplay

set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 12900

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Row (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- The original charged graph average with its true terminal resource
selection on each shared raw path and each original public angle tape. -/
def mbqcOriginalRosterSelectedAverage {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    (P : Prover) (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) (selected : A ↪ Row plans) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let e := mbqcPlanEdgeRounds plans
  let cap := V.msgBound x
  let mode j := plans[j].choice.mode
  let step k := nativePacketProverStep P (start+k)
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let m j := (D j).width
  let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
  let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
  (Fintype.card Public : ℂ)⁻¹ • ∑ angleTape : Public,
    let angle := mbqcOriginalRosterAngles D default 0 e angleTape
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let endDyad j (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
      if h : j = e then
        let place := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) h)
        mbqcOriginalRosterSelectedFinish P plans S cap start hCols mode raw b angleTape aux (place L) (place R) selected
      else 0
    nativeCoherentFramedSuffix m (fun j => (D j).accept) advance advance endDyad 0 e u v

private theorem sum_swap_family {A B C M : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid M] (f : A → B → C → M) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Fourier-expand the actual marked source descriptions at the same
 original full graph-plus-terminal raw path. The exact two-sided replay
 preserves every cross term and the actual selected surviving leaves. -/
theorem mbqcOriginalRosterSeedSourceFourier_selectedAverage
    {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S] {e z e' z' : ℕ}
    (P : Prover) (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ)
    (equator : Fin e ↪ Vertices plans) (comp : Fin z ↪ Vertices plans)
    (equator' : Fin e' ↪ Vertices plans) (comp' : Fin z' ↪ Vertices plans)
    (K : Labels e z → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (L : Labels e' z' → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans S 0 → ℂ) (selected : A ↪ Row plans) :
    let left (seed : Seed plans) : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
      ⟨K (mbqcOriginalRosterSourceDescriptions equator comp key),ψ,fun _ _ => (0,0)⟩
    let right (seed : Seed plans) : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
      ⟨L (mbqcOriginalRosterSourceDescriptions equator' comp' key),φ,fun _ _ => (0,0)⟩
    let F := mbqcOriginalRosterSourceFourierSide equator comp K ψ
    let G := mbqcOriginalRosterSourceFourierSide equator' comp' L φ
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (left seed) (right seed) seed) =
      ∑ ν : Labels e z, ∑ μ : Labels e' z',
        mbqcOriginalRosterSelectedAverage P plans V x start hCols a b aux (F ν) (G μ) selected := by
  intro left right F G
  let weight : ℂ := (Fintype.card (Seed plans) : ℂ)⁻¹
  let value (seed : Seed plans) (ν : Labels e z) (μ : Labels e' z') :=
    mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (F ν) (G μ) seed
  have hPoint (seed : Seed plans) :
      mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (left seed) (right seed) seed =
        ∑ ν, ∑ μ, value seed ν μ :=
    mbqcOriginalRosterSeedCoherentDensity_sourceFourier P plans V x start a b aux equator comp equator' comp' K L ψ φ seed
  calc
    _ = weight • (∑ seed : Seed plans, ∑ ν : Labels e z, ∑ μ : Labels e' z', value seed ν μ) :=
      congrArg (weight • ·) (Finset.sum_congr rfl (fun seed _ => hPoint seed))
    _ = ∑ ν : Labels e z, ∑ μ : Labels e' z', weight • ∑ seed : Seed plans, value seed ν μ := by
      rw [sum_swap_family value,Finset.smul_sum]
      simp only [Finset.smul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl (fun ν _ => Finset.sum_congr rfl (fun μ _ => ?_))
      exact mbqcOriginalRosterSeedCoherentSelectedOutput_average P plans S V x start hCols a b aux (F ν) (G μ) selected

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
