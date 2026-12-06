import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedAfterBell
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceSpectator
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierReplay

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 13100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay MBQCPadWord Distillation
open scoped Classical Matrix Kronecker

noncomputable section

attribute [local irreducible] protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- Read the paired original graph term on every complete graph and
terminal raw path, carrying the same spectator column on both arms. -/
def protocolNativeGraphSourceCrossReadout {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (before : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (next : Transcript → Str)
    (seed : (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool))
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) : ℂ :=
  let x := commonInput lam C
  let e := mbqcPlanEdgeRounds plans
  let t := (mbqcOriginalTerminalSizes plans).sum
  let side (F : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
      (f : B → ℂ) (i : I) (c : T) : MBQCOriginalRosterCoherentSide P.n plans R 0 :=
    ⟨F i, (fun v => f (E v).1 * U (E v).2 c), fun _ _ => (0,0)⟩
  ∑ i : I, ∑ c : T, ∑ a : Path P start e, ∑ d : Path P (start+e) t,
    let h := adaptiveResourceHistory P next start (e+t) (appendPath P start e t a d) []
    protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds x) (before++h) decode
      (mbqcOriginalRosterSeedCoherentDensity P plans R front x start a d aux (side K ψ i c) (side L φ i c) seed) o

/-- Read the literal accepted Bell and graph response at one fixed
minority Pauli tape, leaving the shared sign outside the raw sum. -/
def protocolNativeGraphSourceBellReadout {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (stop r : ℕ) [NeZero r]
    (history : Transcript) (log : RSPAttemptLog) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (next : Transcript → Str)
    (seed : (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool))
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) : ℂ :=
  let step := P.steps[stop]?
  let cap := V.msgBound (commonInput lam C)
  let msg := (rspVerifierTagMessage r log).take cap
  ∑ a : Outcome step, if rspTagReplyAccepted r log ((reply step a).take cap) then
    protocolNativeGraphSourceCrossReadout front prior V P lam C tape (stop+1) (history++[(msg,reply step a)])
      decode o plans next seed E ψ φ U aux (fun i => responseKraus step msg a * K i) (fun i => responseKraus step msg a * L i)
  else 0

/-- The Pauli coefficient is shared across all original Bell replies. -/
theorem nativeSourceBell_sum_pauli {A J : Type*} [Fintype A] [Fintype J]
    (passes : A → Bool) (scale : ℂ) (sign : J → ℂ) (read : A → J → ℂ) :
    (∑ a, if passes a then scale * ∑ q, sign q * read a q else 0) =
      scale * ∑ q, sign q * ∑ a, if passes a then read a q else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  apply Finset.sum_congr rfl
  intro a _
  cases passes a <;> simp

/-- The original post-Bell source cross density expands directly into
seeded graph and terminal replay on the original graph chart. Each
spectator column and source operator pair is shared through graph
acceptance and the actual target continuation. -/
theorem protocolNativeTargetCutOutput_graphSourceCross_afterBell {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (sourceHistory : Transcript)
    (log : RSPAttemptLog) (bellQuestion bellReply : Str) (decode : Str → Option O) (o : O) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let before := sourceHistory++[(bellQuestion,bellReply)]
    let seed := originalRSPGraphSeed plans log tape bits
    let book := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
    let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape tape bits m)) (mbqcMaskTape tape bits m) front x
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) → p.modes.length ≤ log.retained.length →
    ∀ (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
      (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ),
      let Pad := mbqcOriginalRosterPadBank book aux
      let clear := ((Matrix.vecMulVec ψ (star φ)) ⊗ₖ (U * Uᴴ)).submatrix E E
      let _left (i : I) (c : T) : MBQCOriginalRosterCoherentSide P.n plans R 0 :=
        ⟨K i, (fun x => ψ (E x).1 * U (E x).2 c), fun _ _ => (0,0)⟩
      let _right (i : I) (c : T) : MBQCOriginalRosterCoherentSide P.n plans R 0 :=
        ⟨L i, (fun x => φ (E x).1 * U (E x).2 c), fun _ _ => (0,0)⟩
      protocolNativeTargetCutOutput front prior V P lam C tape start before decode
        (nativeSourceCrossLinear K L (Pad * clear * Padᴴ)) o =
      protocolNativeGraphSourceCrossReadout front prior V P lam C tape start before decode o plans next seed E ψ φ U aux K L := by
  intro x plans p N start bits m before seed book next hReal hKeep E ψ φ U aux K L Pad clear left right
  unfold protocolNativeGraphSourceCrossReadout
  let read := protocolNativeTargetCutOutput front prior V P lam C tape start before decode
  have form := nativeSourceGraphSpectator_orientedCross E ψ φ U Pad K L
  change read (nativeSourceCrossLinear K L (Pad * clear * Padᴴ)) o = _
  dsimp only at form
  rw [form,map_sum]
  simp only [Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => ?_))
  have hL : (left i c).ket book aux = K i *ᵥ (Pad *ᵥ fun x => ψ (E x).1 * U (E x).2 c) :=
    originalSourceZeroCharge (K i) (left i c).clear book aux
  have hR : (right i c).ket book aux = L i *ᵥ (Pad *ᵥ fun x => φ (E x).1 * U (E x).2 c) :=
    originalSourceZeroCharge (L i) (right i c).clear book aux
  rw [← hL,← hR]
  exact protocolNativeTargetCutOutput_graphSeed_afterBell hFront hCap hNext P lam C tape later sourceHistory log
    bellQuestion bellReply decode o hReal hKeep aux (left i c) (right i c)

end

end QSampVerif.HNTest.NativeMeasurement
