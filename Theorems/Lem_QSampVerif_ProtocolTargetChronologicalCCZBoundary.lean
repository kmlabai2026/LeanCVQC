import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPads

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

theorem targetChronologicalCCZSucc {lam : ℕ} {C : TargetCircuit} (i : Fin (Last lam C))
    (a d e : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    targetReadGateStart lam C (i.val+1) = targetReadGateStart lam C i.val+10 := by
  have he := targetReadGateStart_succ lam C i
  rwa [h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at he

theorem targetCCZChronologicalPad_zero {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    let state := targetGatePadStateAt π split tracks b p i i.isLt.le
    targetCCZChronologicalPad hOut T i a d e h state 0 (by decide) =
      targetChronologicalPad hOut π split tracks b T p (targetReadGateStart lam C i.val) := by
  intro state
  let op := ![a,d,e]
  let operand := targetCCZOperandEmbedding lam C i op h
  let selected := targetRefinedCCZMember b i
  let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
    (targetCompiledGatePadCut_ccz π split tracks b i op h)) (state.openFuture i).1
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ state.live) fresh
  let aux := targetCCZOriginalUsePads tracks selected key
  let ref := targetGateFuturePad π split tracks b (i.val+1) _ (state.openFuture i).2 ⊗ₖ
    targetGatePastPad π T i state.past
  let inactive := (packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 =>
      key (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2))))).submatrix
    (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  let outside := packetBankPadMatrix π (fun r : OutsideSelection operand => padComponents _ (state.live r.val))
  let E := targetGateCCZInput (v := v) R i a d e h operand split tracks selected
  let localPad := nativeUseBoundaryPadMatrix v split tracks π aux (b.ccz i) 0 (inactive ⊗ₖ (outside ⊗ₖ ref))
  have hPad : (state.matrix T).submatrix E.symm E.symm = localPad :=
    targetGateCCZInput_pad π split tracks b i op h T state.live state.future state.past
  let chart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
  rw [targetChronologicalPad_gate hOut π split tracks b T p i i.isLt.le]
  change localPad.submatrix (chart.trans E) (chart.trans E) = (state.matrix T).submatrix chart chart
  rw [← hPad]
  ext x y
  change state.matrix T (E.symm (E (chart x))) (E.symm (E (chart y))) = state.matrix T (chart x) (chart y)
  rw [E.symm_apply_apply,E.symm_apply_apply]

theorem targetCCZChronologicalPad_ten {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    let state := targetGatePadStateAt π split tracks b p i i.isLt.le
    targetCCZChronologicalPad hOut T i a d e h state 10 le_rfl =
      targetChronologicalPad hOut π split tracks b T p (targetReadGateStart lam C i.val+10) := by
  intro state
  let st := state.advance i
  let op := ![a,d,e]
  let operand := targetCCZOperandEmbedding lam C i op h
  let selected := targetRefinedCCZMember b i
  let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
    (targetCompiledGatePadCut_ccz π split tracks b i op h)) (state.openFuture i).1
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ state.live) fresh
  let aux := targetCCZOriginalUsePads tracks selected key
  let ref := targetGateFuturePad π split tracks b (i.val+1) _ (state.openFuture i).2 ⊗ₖ
    targetGatePastPad π T i state.past
  let inactiveKeys (r : Fin 3 × GadgetMemberEndpoint 2) := key (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2)))
  let inactive := (packetBankPadMatrix π inactiveKeys).submatrix (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  let outsideKeys := fun r : OutsideSelection operand => padComponents _ (state.live r.val)
  let outside := packetBankPadMatrix π outsideKeys
  let Ref := inactive ⊗ₖ (outside ⊗ₖ ref)
  let localTape := targetCCZLocalPadTableEquiv split tracks π (b.ccz i) aux
  let localPad := nativeUseBoundaryPadMatrix v split tracks π aux (b.ccz i) 10 Ref
  let hRetired : targetReadRetiredPads v lam C i =
      (UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v) := by
    have hTag : (compiledTargetWord lam C)[i.val]? = some (.ccz a d e) :=
      (List.getElem?_eq_getElem i.isLt).trans (congrArg some h)
    rw [targetReadRetiredPads,hTag]
  let retired := cast hRetired st.past.1
  let next := (targetCCZCompletePadCut operand split tracks π (b.order i) (b.ccz i)).reindex (state.live,fresh)
  let cutEq := targetCompiledGatePadCut_ccz π split tracks b i op h
  have hCut : ((state.cut i).1,cast (congrArg TargetGatePadCut.Spent cutEq) (state.cut i).2) = next :=
    targetGatePadCut_reindex_cast cutEq state.live (state.openFuture i).1
  have hTape := targetCCZSelectedGateKeys_cut operand split tracks π (b.order i) (b.ccz i) state.live fresh
  have hLive : st.live = (padComponents _).symm ∘
      (selectedRegister operand (Pad (Positions v))).symm (padComponents _ ∘ localTape.1,outsideKeys) :=
    (Prod.mk.inj hCut).1.trans hTape.1
  have hRet : retired = (localTape.2.2,next.2.2) := by
    unfold retired
    have hRet := targetCompiledGateSpentReadEquiv_ccz_retired π split tracks b i a d e h (state.cut i).2 hRetired
    dsimp only at hRet
    rw [(Prod.mk.inj hCut).2] at hRet
    change cast hRetired st.past.1 = (next.2.1.2,next.2.2) at hRet
    have hSpent : next.2.1 = localTape.2 := hTape.2.1
    rw [hRet,hSpent]
  have hInactive : (fun r : Fin 3 × GadgetMemberEndpoint 2 => padComponents _ (retired.2 r.1 r.2)) = inactiveKeys := by
    funext r
    rw [hRet]
    have hn : next.2.2 = fun g (u : GadgetMemberEndpoint 2) => fresh.2 (.gadget g ((!(selected g),u.1),u.2)) :=
      hTape.2.2
    rw [hn]
    rfl
  let E := targetGateCCZOutput (v := v) R i a d e h operand split tracks
  have hPad : (st.matrix T).submatrix E E = localPad := by
    have he := targetGateCCZOutput_pad π split tracks b i a d e h operand T localTape.1 outsideKeys
      st.future st.past.1 state.past
    change (targetGateBoundaryPad π split tracks b (i.val+1) T
      ((padComponents _).symm ∘ (selectedRegister operand (Pad (Positions v))).symm
        (padComponents _ ∘ localTape.1,outsideKeys)) st.future (st.past.1,state.past)).submatrix E E =
      targetCCZLocalFinalPad split tracks π localTape.1 retired.1
        (((packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 => padComponents _ (retired.2 r.1 r.2))).submatrix
          (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm) ⊗ₖ (outside ⊗ₖ ref)) at he
    rw [← hLive,hInactive] at he
    have hLower : retired.1 = localTape.2.2 := congrArg Prod.fst hRet
    rw [hLower] at he
    exact he.trans (targetCCZLocalOriginalPad_final split tracks π (b.ccz i) aux Ref).symm
  let k := targetReadGateStart lam C i.val+10
  let hClock : targetReadGateStart lam C (i.val+1) = k := targetChronologicalCCZSucc i a d e h
  let chart : targetChronologicalBasis v lam C R hOut split tracks k ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
    Equiv.cast (by rw [← hClock,targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt])
  rw [targetChronologicalPad_gateAt hOut π split tracks b T p (i.val+1) i.isLt k hClock]
  change localPad.submatrix (chart.trans E.symm) (chart.trans E.symm) = (st.matrix T).submatrix chart chart
  rw [← hPad]
  ext x y
  change st.matrix T (E (E.symm (chart x))) (E (E.symm (chart y))) = st.matrix T (chart x) (chart y)
  rw [E.apply_symm_apply,E.apply_symm_apply]

end QSampVerif
