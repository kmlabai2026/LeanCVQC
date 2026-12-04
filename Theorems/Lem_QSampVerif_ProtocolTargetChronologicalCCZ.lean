import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalCCZBoundary

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- All ten actual replies of an original CCZ use the native pad
transports on the common chronological register, with the same
incoming and outgoing pads as the neighboring compiled gates. -/
theorem targetChronologicalCCZ_transport {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    let state := targetGatePadStateAt π split tracks b p i i.isLt.le
    let P := targetChronologicalPad hOut π split tracks b T p
    let W := targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let start := targetCompiledPadReadStart lam C
    loadedPadTransportAlong (targetReadPadWidth v lam C) (targetChronologicalBasis v lam C R hOut split tracks) W U P P
      (start i) (start (i.val+1)-start i) (targetCompiledGateSpentReadEquiv π split tracks b i (state.cut i).2).1 := by
  intro state P W U start
  apply targetCompiledGateSpentReadEquiv_ccz_transport π split tracks b i a d e h
  intro s
  let k := targetReadGateStart lam C i.val
  let op := ![a,d,e]
  let operand := targetCCZOperandEmbedding lam C i op h
  let selected := targetRefinedCCZMember b i
  let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
    (targetCompiledGatePadCut_ccz π split tracks b i op h)) (state.openFuture i).1
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ state.live) fresh
  let aux := targetCCZOriginalUsePads tracks selected key
  let ref := targetGateFuturePad π split tracks b (i.val+1) _ (state.openFuture i).2 ⊗ₖ
    targetGatePastPad π T i state.past
  let active := (packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 =>
      key (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2))))).submatrix
    (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  let outside := packetBankPadMatrix π (fun r : OutsideSelection operand => padComponents _ (state.live r.val))
  let Ref := TargetCCZGateOutside v lam C R i operand
  letI : Fintype Ref := targetCCZGateOutsideFintype v R i operand
  let refPad : Matrix Ref Ref ℂ := active ⊗ₖ (outside ⊗ₖ ref)
  let localTape := targetCCZLocalPadTableEquiv split tracks π (b.ccz i) aux
  let WP := targetCCZPauliPrepareAt (R := Ref) v split tracks
  let UP := targetCCZPauliClearAt (R := Ref) v split tracks π (b.ccz i)
  let PP := targetCCZPauliPadAt split tracks π (b.ccz i) aux refPad
  let chart := targetCCZGateWindowEquiv (v := v) R i a d e h operand split tracks selected
  let widths : targetReadPadWidth v lam C (k+s.val) = nativeUseLayerGroupWidth v s.val := by
    change targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) = _
    rw [targetReadPadWidth,targetReadRound_ccz lam C i a d e s h,targetRoundPadWidth]
    rfl
  let E₀ := (Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a d e h s.val s.isLt.le)).trans
    (chart s.val)
  let hNext : targetChronologicalBasis v lam C R hOut split tracks (k+s.val+1) =
      TargetCCZGateWindowBasis v R i operand split tracks (s.val+1) := by
    change targetChronologicalBasis v lam C R hOut split tracks
      (targetReadGateStart lam C i.val+s.val+1) = _
    rw [Nat.add_assoc]
    exact targetChronologicalBasis_ccz R hOut split tracks i a d e h (s.val+1) s.isLt
  let E₁ := (Equiv.cast hNext).trans (chart (s.val+1))
  let r := TargetChronologicalRead.ccz i a d e s h
  have hW : W (k+s.val) = targetWindowMatrixMove widths E₀ E₁ (WP s.val) := by
    rw [show W (k+s.val) = r.prepare R hOut split tracks (targetRefinedCCZMember b) none from
      targetChronologicalPrepare_on R hOut split tracks (targetRefinedCCZMember b) none r]
    rfl
  have hU : U (k+s.val) = targetWindowMatrixMove widths E₀ E₁ (UP s.val) := by
    rw [show U (k+s.val) = r.prepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b)) from
      targetChronologicalPrepare_on R hOut split tracks (targetRefinedCCZMember b) (some (π,b)) r]
    rfl
  have hPad (j : ℕ) (hj : j ≤ 10) :
      P (k+j) = targetCCZChronologicalPad hOut T i a d e h state j hj := by
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact (targetCCZChronologicalPad_zero hOut π split tracks b T p i a d e h).symm
    rcases hj.eq_or_lt with rfl | hlt
    · exact (targetCCZChronologicalPad_ten hOut π split tracks b T p i a d e h).symm
    · exact targetChronologicalPad_cczInterior hOut π split tracks b T p i a d e h ⟨j,hlt⟩ hp
  have hP₀ : P (k+s.val) = (PP s.val).submatrix E₀ E₀ := hPad s.val s.isLt.le
  have hP₁ : P (k+s.val+1) = (PP (s.val+1)).submatrix E₁ E₁ := by
    have hAlign (j : ℕ) (hj : k+(s.val+1) = j) :
        let e' : targetChronologicalBasis v lam C R hOut split tracks j ≃
            TargetCCZPauliRegister v split tracks Ref (s.val+1) :=
          (Equiv.cast (by
            rw [← hj]
            exact targetChronologicalBasis_ccz (v := v) R hOut split tracks i a d e h (s.val+1) s.isLt)).trans
            (chart (s.val+1))
        P j = (PP (s.val+1)).submatrix e' e' := by
      cases hj
      exact hPad (s.val+1) s.isLt
    exact hAlign _ (Nat.add_assoc ..).symm
  let cutEq := targetCompiledGatePadCut_ccz π split tracks b i op h
  let next := (targetCCZCompletePadCut operand split tracks π (b.order i) (b.ccz i)).reindex (state.live,fresh)
  have hCut : ((state.cut i).1,cast (congrArg TargetGatePadCut.Spent cutEq) (state.cut i).2) = next :=
    targetGatePadCut_reindex_cast cutEq state.live (state.openFuture i).1
  have hTape := targetCCZSelectedGateKeys_cut operand split tracks π (b.order i) (b.ccz i) state.live fresh
  have hSpent : next.2.1 = localTape.2 := hTape.2.1
  let measured := cast (congrArg TargetGatePadCut.Spent cutEq) (state.cut i).2
  have hM : measured.1.1 s = localTape.2.1 s := by
    have h' : measured = next.2 := (Prod.mk.inj hCut).2
    rw [h',hSpent]
  let mask : NativeMeasuredWord (targetReadPadWidth v lam C (k+s.val)) ×
      NativeMeasuredWord (targetReadPadWidth v lam C (k+s.val)) :=
    Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) widths.symm) (measured.1.1 s)
  obtain ⟨phase,hPhase⟩ := targetCCZPauliPadTransport_at split tracks π (b.ccz i) aux refPad s
  change ∃ phase : ZMod 2, W (k+s.val) * P (k+s.val) =
    PauliBinary.sign phase • ((wordPadMatrix mask ⊗ₖ P (k+s.val+1)) * U (k+s.val))
  refine ⟨phase,?_⟩
  rw [hW,hU,hP₀,hP₁,show mask = Equiv.cast (congrArg
    (fun w => NativeMeasuredWord w × NativeMeasuredWord w) widths.symm) (localTape.2.1 s) by unfold mask; rw [hM]]
  exact targetWindowMatrixMove_transport widths E₀ E₁ (WP s.val) (UP s.val) (PP s.val) (PP (s.val+1))
    (localTape.2.1 s) phase hPhase

end QSampVerif
