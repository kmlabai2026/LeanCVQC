import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierReplay

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11400

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev V (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- Fourier expansion is valid through the actual seed-dependent
continuation. The original private seed and complete raw graph/terminal
replies remain available to the downstream readout in every term. -/
theorem mbqcOriginalRosterSeedSourceFourier_weighted
    {S O : Type*} [Fintype S] [DecidableEq S] [AddCommMonoid O] [Module ℂ O] {e z e' z' : ℕ}
    (P : Prover) (plans : List MBQCCopyPlan) (verifier : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ)
    (equator : Fin e ↪ V plans) (comp : Fin z ↪ V plans)
    (equator' : Fin e' ↪ V plans) (comp' : Fin z' ↪ V plans)
    (K : Labels e z → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (L : Labels e' z' → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans S 0 → ℂ)
    (read : Seed plans → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] O) :
    let left (seed : Seed plans) : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
      ⟨K (mbqcOriginalRosterSourceDescriptions equator comp key),ψ,fun _ _ => (0,0)⟩
    let right (seed : Seed plans) : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
      ⟨L (mbqcOriginalRosterSourceDescriptions equator' comp' key),φ,fun _ _ => (0,0)⟩
    let F := mbqcOriginalRosterSourceFourierSide equator comp K ψ
    let G := mbqcOriginalRosterSourceFourierSide equator' comp' L φ
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      read seed (mbqcOriginalRosterSeedCoherentDensity P plans S verifier x start a b aux (left seed) (right seed) seed)) =
      ∑ ν : Labels e z, ∑ μ : Labels e' z', (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
        read seed (mbqcOriginalRosterSeedCoherentDensity P plans S verifier x start a b aux (F ν) (G μ) seed)) := by
  intro left right F G
  let c : ℂ := (Fintype.card (Seed plans) : ℂ)⁻¹
  let value (seed : Seed plans) (ν : Labels e z) (μ : Labels e' z') :=
    read seed (mbqcOriginalRosterSeedCoherentDensity P plans S verifier x start a b aux (F ν) (G μ) seed)
  have hPoint (seed : Seed plans) :
      read seed (mbqcOriginalRosterSeedCoherentDensity P plans S verifier x start a b aux (left seed) (right seed) seed) =
        ∑ ν, ∑ μ, value seed ν μ := by
    have he := mbqcOriginalRosterSeedCoherentDensity_sourceFourier P plans verifier x start a b aux
      equator comp equator' comp' K L ψ φ seed
    exact (congrArg (read seed) he).trans (by simp only [map_sum,value,F,G])
  simp only [hPoint]
  change c • (∑ seed : Seed plans, ∑ ν : Labels e z, ∑ μ : Labels e' z', value seed ν μ) = _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed plans))),Finset.smul_sum]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  rw [Finset.sum_comm,Finset.smul_sum]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
