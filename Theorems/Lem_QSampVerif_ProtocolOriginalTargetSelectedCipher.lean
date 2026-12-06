import Theorems.Lem_QSampVerif_ProtocolPreparedTargetReportFamily
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCleanPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetGroupedReadout

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

/-- Recover the normalized placed ciphertext of the literal completed
original preparation history. Its verifier view, keys, and outside
reference are common to all strict target refinements and to every
rectangular earlier prover operator. -/
theorem OriginalTargetCoreInput.selectedCipherRow {ambient : ℕ}
    {V beforeCCZ prior : ClassicalVerifier} {offset bank retained seed : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} {tape : Str} {past : Transcript} {φ : QState ambient}
    (hCore : OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape past φ)
    (hOut : C.outW.Nodup) (first : TargetStrictDecodedTape lam C) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let start := prior.rounds x
    let cap := V.msgBound x
    let order (j : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
      (targetInstructionRosterBase lam C j.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) j.2
    ∃ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let k : TargetPhysicalSecrets v lam C := (R.π,order,B.selectedPadInput R hJobs hDepth state initial)
      B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
      (∀ tr, past <+: tr →
        let view := V.view x tape tr
        (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
        R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) ∧
      ∃ η : TargetInitialOutside chart → ℂ,
        let E := targetOriginalInitialPlacement chart hOut split tracks η
        (∀ (d : TargetStrictDecodedTape lam C) (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
          K *ᵥ φ = (K * E) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks
            (d.padRefinement order) 1 (fun _ : Unit => 1)) ∧
        refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) E ≤
          targetInitialOutsideMass chart η := by
  intro x μ v depth start cap order
  obtain ⟨B,R,state,hJobs,hDepth,initial,resource,support,hPerm,hRoster,hOffset,hView,hResources,_,_,hJoint⟩ := hCore
  let orders (i : Fin (compiledTargetWord lam C).length) := targetCCZSecretOrder
    (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C (offset x).length tape)
  let b : TargetPadRefinement lam C := {first.padRefinement order with order := orders}
  obtain ⟨η,hExact,hMass⟩ := targetInitializedJointCipherPlacement_uniformReference hOut split tracks b
    B R hJobs hDepth state initial resource support φ hResources hJoint
  refine ⟨B,R,hJobs,hDepth,state,initial,hPerm,hRoster,hOffset,hView,η,?_,hMass⟩
  intro d n K
  let chart := B.selectedPhysicalInput R hJobs hDepth state
  let pads := B.selectedPadInput R hJobs hDepth state initial
  let E := targetOriginalInitialPlacement chart hOut split tracks η
  have hCipher : K *ᵥ φ = (K * E) *ᵥ pads.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1) :=
    hExact n K
  have hOrder (i : TargetCCZIndex lam C) : b.order i.val = (d.padRefinement order).order i.val :=
    funext fun g => (d.padRefinement_order order i g).symm
  have hChange := pads.initialColumn_eq_of_cczOrders hOut R.π split tracks b (d.padRefinement order)
    hOrder 1 (fun _ : Unit => 1)
  exact hCipher.trans (congrArg ((K * E) *ᵥ ·) hChange)

end QSampVerif.HNTest.NativeMeasurement
