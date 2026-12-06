import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestBoundaryAgreement
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryContinuation

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)

/-- On the same surviving physical pads, the actual original
chronological native reader is independent of the private refinement
used to realize the boundary. -/
theorem nativeContinuation_eq {O : Type*} [DecidableEq O]
    (M : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) (hPast : past ≤ R.nodes)
    (geom : (L.witness p).run.SuffixGeometryOn (M.witness p).run (past*Rounds))
    (P : Prover) (out answer : Transcript → Option O) (count remain : ℕ) :
    let A := L.witness p
    let B := M.witness p
    let clock := start+past*Rounds
    let stateL := A.run.stateAt split tracks start (V.msgBound x)
    let stateR := B.run.stateAt split tracks start (V.msgBound x)
    let scope := A.run.boundaryPadSlots past (fun j : Roots A.run =>
      cczStateMembers (j.val*cczDistillationNodes depth) A.seed.verifierState)
    past*Rounds+count ≤ A.run.horizon →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      stateL τ = none → ∀ q, τ <+: q → out q = none) →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P B.next clock count a B.prior
      stateR τ = none → ∀ q, τ <+: q → answer q = none) →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      let σ := adaptiveResourceHistory P B.next clock count a B.prior
      ∀ s t, stateL τ = some s → stateR σ = some t → A.run.OriginalBoundaryAgreement B.run past scope s t →
      nativeAcceptedOutputLinear P A.next out (clock+count) remain τ =
        nativeAcceptedOutputLinear P B.next answer (clock+count) remain σ) →
    nativeAcceptedOutputLinear P A.next out clock (count+remain) A.prior =
      nativeAcceptedOutputLinear P B.next answer clock (count+remain) B.prior := by
  intro A B clock stateL stateR scope hLen hNone hNone' hEnd
  exact A.nativeContinuation_eq B geom P out answer count remain hLen
    (L.boundaryAgreement R member M p hPast geom) hNone hNone' hEnd

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
