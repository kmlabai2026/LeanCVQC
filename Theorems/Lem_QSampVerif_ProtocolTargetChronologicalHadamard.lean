import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPads
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardBoundaryPads

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- The actual Hadamard read transports its original spent mask from
the incoming chronological pad into the continued gate pad. -/
theorem targetChronologicalHadamard_transport {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire) :
    let state := targetGatePadStateAt π split tracks b p i i.isLt.le
    let P := targetChronologicalPad hOut π split tracks b T p
    let W := targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let start := targetCompiledPadReadStart lam C
    loadedPadTransportAlong (targetReadPadWidth v lam C) (targetChronologicalBasis v lam C R hOut split tracks) W U P P
      (start i) (start (i.val+1)-start i) (targetCompiledGateSpentReadEquiv π split tracks b i (state.cut i).2).1 := by
  intro state P W U start
  apply targetCompiledGateSpentReadEquiv_hadamard_transport π split tracks b i wire hGate
  let st := state.advance i
  let fresh := cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate))
    (state.openFuture i).1
  let next := targetHadamardOriginalPadEquiv v π wire (b.hadamard i) (state.live,fresh)
  have hCut := targetGatePadCut_reindex_cast (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)
    state.live (state.openFuture i).1
  change ((state.cut i).1,cast (congrArg TargetGatePadCut.Spent
    (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) (state.cut i).2) = next at hCut
  have hLive : st.live = next.1 := (Prod.mk.inj hCut).1
  have hMask : cast (congrArg TargetGatePadCut.Spent
    (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) (state.cut i).2 = next.2 :=
    (Prod.mk.inj hCut).2
  let k := targetReadGateStart lam C i.val
  let d := targetChronologicalHadamardSucc i wire hGate
  let E₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
  let E₁ : targetChronologicalBasis v lam C R hOut split tracks (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
    Equiv.cast (by rw [← d,targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt])
  let hWidth : targetReadPadWidth v lam C k = 1*(3*7^v+3*7^v) :=
    congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
  let e₀ := targetGateHadamardInput (v := v) R i wire hGate
  let e₁ := (targetGateHadamardOutput (v := v) R i wire hGate).symm
  let Ref := TargetGateOutside v lam C R i
  let H := loadedHadamardPreparation v (Width lam C) wire Ref
  let rows := (Equiv.refl (HWord v)).prodCongr e₁
  let W₀ := (preparePhysicalBellRead v 1 (Equiv.refl _) H).submatrix rows e₀
  let frame := Function.update (fun _ : Fin (Width lam C) => (false,false)) wire (b.hadamard i)
  let F := packetBankPadMatrix (Equiv.refl (Positions v)) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
  let U₀ := (((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ Fᴴ) * preparePhysicalBellRead v 1 π H).submatrix rows e₀
  let r := TargetChronologicalRead.hadamard i wire hGate
  have hWp : W k = targetWindowMatrixMove hWidth E₀ E₁ W₀ := by
    rw [show W k = r.prepare R hOut split tracks (targetRefinedCCZMember b) none from
      targetChronologicalPrepare_on R hOut split tracks (targetRefinedCCZMember b) none r]
    rfl
  have hUp : U k = targetWindowMatrixMove hWidth E₀ E₁ U₀ := by
    rw [show U k = r.prepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b)) from
      targetChronologicalPrepare_on R hOut split tracks (targetRefinedCCZMember b) (some (π,b)) r]
    rfl
  have hP₀ : P k = (state.matrix T).submatrix E₀ E₀ :=
    targetChronologicalPad_gate hOut π split tracks b T p i i.isLt.le
  have hP₁ : P (k+1) = (st.matrix T).submatrix E₁ E₁ :=
    targetChronologicalPad_gateAt hOut π split tracks b T p (i.val+1) i.isLt (k+1) d
  have h := targetGateHadamardBoundary_transport (R := R) π split tracks b i wire hGate T
    state.live state.future st.past.1 state.past
  obtain ⟨phase,hPhase⟩ := h
  have hCore : W₀ * state.matrix T = PauliBinary.sign phase • ((wordPadMatrix next.2 ⊗ₖ st.matrix T) * U₀) := by
    change W₀ * targetGateBoundaryPad π split tracks b i T state.live state.future state.past =
      PauliBinary.sign phase • ((wordPadMatrix next.2 ⊗ₖ
        targetGateBoundaryPad π split tracks b (i.val+1) T st.live st.future (st.past.1,state.past)) * U₀)
    rw [hLive]
    exact hPhase
  let mask : NativeMeasuredWord (targetReadPadWidth v lam C k) × NativeMeasuredWord (targetReadPadWidth v lam C k) :=
    Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) hWidth.symm)
      (cast (congrArg TargetGatePadCut.Spent (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) (state.cut i).2)
  change ∃ phase : ZMod 2, W k * P k = PauliBinary.sign phase • ((wordPadMatrix mask ⊗ₖ P (k+1)) * U k)
  refine ⟨phase,?_⟩
  rw [hWp,hUp,hP₀,hP₁,show mask = Equiv.cast (congrArg
    (fun w => NativeMeasuredWord w × NativeMeasuredWord w) hWidth.symm) next.2 by unfold mask; rw [hMask]]
  exact targetWindowMatrixMove_transport hWidth E₀ E₁ W₀ U₀ (state.matrix T) (st.matrix T) next.2 phase hCore

end QSampVerif
