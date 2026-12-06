import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierStart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterSelectedOutput
import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus

set_option autoImplicit false
set_option maxHeartbeats 9300000
set_option maxRecDepth 12300

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation
open scoped Matrix Classical

noncomputable section

private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem originalAdaptivePath_fst (P : Prover) (next : Transcript → Str) (k h : ℕ)
    (p : Path P k h) (tr : Transcript) (ψ φ : QState P.n) :
    (adaptivePath P next k h p tr ψ).1 = (adaptivePath P next k h p tr φ).1 := by
  rw [adaptivePath_eq_replay P next k h p tr ψ,adaptivePath_eq_replay P next k h p tr φ]

/-- An uncharged original source arm applies exactly its physical pad
and rectangular ciphertext operator to the carried clear ket. -/
theorem originalSourceZeroCharge {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S]
    (K : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ : MBQCOriginalRosterBasis plans S 0 → ℂ) (keys : MBQCOriginalRosterKeys plans 0) (aux : Matrix S S ℂ) :
    (⟨K,ψ,fun _ _ => (0,0)⟩ : MBQCOriginalRosterCoherentSide n plans S 0).ket keys aux =
      K *ᵥ (mbqcOriginalRosterPadBank keys aux *ᵥ ψ) := by
  unfold MBQCOriginalRosterCoherentSide.ket mbqcOriginalRosterCharactersValue mbqcOriginalLiveCharacters
  simp only [mbqcOriginalKeyCharacter,equatorCharacter,ZMod.val_zero,zero_mul,pow_zero,PauliBinary.sign_zero,
    one_mul,Finset.prod_const_one,one_smul]

/-- Place a fixed marked-reply guard in the ciphertext operators before
the Fourier expansion. A failed guard gives zero on the same original
adaptive graph and terminal path, including all verifier checks. -/
theorem mbqcOriginalRosterSeedCoherentDensity_guarded {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (left right : MBQCOriginalRosterCoherentSide P.n plans S 0) (seed : Seed plans)
    (guard : Prop) [Decidable guard] :
    mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux
      {left with cipher := if guard then left.cipher else 0}
      {right with cipher := if guard then right.cipher else 0} seed =
    if guard then mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux left right seed else 0 := by
  by_cases h : guard
  · simp only [if_pos h]
  · simp only [if_neg h]
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
    let next := retainedNext plans (List.ofFn seed.1) (List.ofFn seed.2) V x
    let path := appendPath P start e t a b
    let u : MBQCOriginalRosterCoherentSide P.n plans S 0 := {left with cipher := 0}
    let v : MBQCOriginalRosterCoherentSide P.n plans S 0 := {right with cipher := 0}
    have hKet : u.ket key aux = 0 := by
      simp only [u,MBQCOriginalRosterCoherentSide.ket,Matrix.zero_mulVec,smul_zero]
    have hZero : (adaptivePath P next start (e+t) path [] (u.ket key aux)).2 = 0 := by
      rw [← adaptivePathKraus_apply,hKet,Matrix.mulVec_zero]
    unfold mbqcOriginalRosterSeedCoherentDensity
    change (if validateCopies plans 0 (List.ofFn seed.1) (List.ofFn seed.2) V x
      (adaptivePath P next start (e+t) path [] (u.ket key aux)).1 = true then
      Matrix.vecMulVec (adaptivePath P next start (e+t) path [] (u.ket key aux)).2
        (star (adaptivePath P next start (e+t) path [] (v.ket key aux)).2) else 0) = 0
    rw [hZero,Matrix.zero_vecMulVec,ite_self]

/-- The actual original accepted seed replay pairs the Fourier-expanded
source ket and bra on the very same complete raw preparation path.
The guard and actual adaptive messages are common to all Fourier
arms at a fixed private seed. -/
theorem mbqcOriginalRosterSeedCoherentDensity_sourceFourier
    {S : Type*} [Fintype S] [DecidableEq S] {e z e' z' : ℕ}
    (P : Prover) (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ)
    (equator : Fin e ↪ Vertices plans) (comp : Fin z ↪ Vertices plans)
    (equator' : Fin e' ↪ Vertices plans) (comp' : Fin z' ↪ Vertices plans)
    (K : Labels e z → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (L : Labels e' z' → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans S 0 → ℂ) (seed : Seed plans) :
    let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
    let left : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      ⟨K (mbqcOriginalRosterSourceDescriptions equator comp key),ψ,fun _ _ => (0,0)⟩
    let right : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      ⟨L (mbqcOriginalRosterSourceDescriptions equator' comp' key),φ,fun _ _ => (0,0)⟩
    let F := mbqcOriginalRosterSourceFourierSide equator comp K ψ
    let G := mbqcOriginalRosterSourceFourierSide equator' comp' L φ
    mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux left right seed =
      ∑ ν : Labels e z, ∑ μ : Labels e' z',
        mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (F ν) (G μ) seed := by
  intro key left right F G
  let k := mbqcPlanEdgeRounds plans
  let t := (mbqcOriginalTerminalSizes plans).sum
  let ks := List.ofFn seed.1
  let masks := List.ofFn seed.2
  let next := retainedNext plans ks masks V x
  let path := appendPath P start k t a b
  let W := adaptivePathKraus P next start (k+t) path []
  let accept := validateCopies plans 0 ks masks V x (adaptivePath P next start (k+t) path [] (zeroState P.n)).1
  let value (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) :=
    Matrix.vecMulVec (W *ᵥ u.ket key aux) (star (W *ᵥ v.ket key aux))
  have hPoint (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) :
      mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v seed =
      if accept = true then value u v else 0 := by
    have hTr := originalAdaptivePath_fst P next start (k+t) path [] (u.ket key aux) (zeroState P.n)
    have hK (w : MBQCOriginalRosterCoherentSide P.n plans S 0) :
        W *ᵥ w.ket key aux = (adaptivePath P next start (k+t) path [] (w.ket key aux)).2 :=
      adaptivePathKraus_apply P next start (k+t) path [] _
    unfold mbqcOriginalRosterSeedCoherentDensity
    change (if validateCopies plans 0 ks masks V x (adaptivePath P next start (k+t) path [] (u.ket key aux)).1 = true
      then Matrix.vecMulVec (adaptivePath P next start (k+t) path [] (u.ket key aux)).2
        (star (adaptivePath P next start (k+t) path [] (v.ket key aux)).2) else 0) = _
    rw [hTr,← hK u,← hK v]
  simp only [hPoint]
  by_cases hPass : accept = true
  · simp only [if_pos hPass]
    have hLeft : left.ket key aux = ∑ ν, (F ν).ket key aux := by
      exact (originalSourceZeroCharge _ _ key aux).trans (mbqcOriginalRosterSourceFourierStart_ket equator comp K ψ key aux)
    have hRight : right.ket key aux = ∑ μ, (G μ).ket key aux := by
      exact (originalSourceZeroCharge _ _ key aux).trans (mbqcOriginalRosterSourceFourierStart_ket equator' comp' L φ key aux)
    unfold value
    rw [hLeft,hRight,Matrix.mulVec_sum,Matrix.mulVec_sum,nativeCoherentDyad_sum]
  · simp only [if_neg hPass,Finset.sum_const_zero]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
