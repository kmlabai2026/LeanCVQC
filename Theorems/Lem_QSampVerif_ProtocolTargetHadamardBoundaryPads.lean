import Theorems.Lem_QSampVerif_ProtocolTargetGatePadOperators
import Theorems.Lem_QSampVerif_ProtocolTargetGateMatrices

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadPair (v : ℕ) := Report v × Report v

/-- The H local input pad is the original incoming whole-gate pad, with
the two fresh resource endpoints moved ahead of the live bank. -/
theorem targetGateHadamardInput_pad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .h r) (T : Matrix R R ℂ) (keys : Fin (Width lam C) → PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i ((compiledTargetWord lam C).length-i.val))
    (past : targetGatePastKeys v lam C i) :
    let expanded := cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i)) future
    let head : PadPair v × PadPair v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard π split tracks b i r hGate)) expanded.1
    let rest := targetGateFuturePad π split tracks b (i.val+1) _ expanded.2 ⊗ₖ targetGatePastPad π T i past
    let E := targetGateHadamardInput R i r hGate
    (targetGateBoundaryPad π split tracks b i T keys future past).submatrix E.symm E.symm =
      packetPairPadMatrix v π (padComponents _ head.1) (padComponents _ head.2) ⊗ₖ
        (packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ rest) := by
  intro expanded head rest E
  let opened := targetGateBoundaryOpen R (v := v) i
  let fresh := targetGateFreshPad π split tracks b i expanded.1
  let data := packetBankPadMatrix π (padComponents _ ∘ keys)
  let splitFresh := Equiv.cast (targetGateFresh_hadamard v i r hGate)
  let P := targetGateBoundaryPad π split tracks b i T keys future past
  have hOpen : P.submatrix opened.symm opened.symm = data ⊗ₖ (fresh ⊗ₖ rest) :=
    targetGateBoundaryPad_open π split tracks b i T keys future past
  have hFresh : fresh.submatrix splitFresh.symm splitFresh.symm =
      packetPairPadMatrix v π (padComponents _ head.1) (padComponents _ head.2) :=
    targetGateFreshPad_hadamard π split tracks b i r hGate expanded.1
  ext a d
  have he (x : LoadedHadamardBasis v (Width lam C) (TargetGateOutside v lam C R i)) :
      E.symm x = opened.symm (x.2.1,splitFresh.symm x.1,x.2.2) := rfl
  rw [Matrix.submatrix_apply,he,he]
  have hEntry := congrArg (fun M => M (a.2.1,splitFresh.symm a.1,a.2.2) (d.2.1,splitFresh.symm d.1,d.2.2)) hOpen
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply] at hEntry
  change P (opened.symm (a.2.1,splitFresh.symm a.1,a.2.2)) (opened.symm (d.2.1,splitFresh.symm d.1,d.2.2)) = _
  rw [hEntry]
  have heFresh := congrArg (fun M => M a.1 d.1) hFresh
  rw [Matrix.submatrix_apply] at heFresh
  simp only [Matrix.kroneckerMap_apply,← heFresh]
  ring

/-- An H read retires no quantum packet beyond its two measured ones.
Its continued whole-gate pad is the corrected live pad tensored with
the original unchanged outside matrix. -/
theorem targetGateHadamardOutput_pad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .h r) (T : Matrix R R ℂ) (keys : Fin (Width lam C) → PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (i.val+1)
      ((compiledTargetWord lam C).length-(i.val+1)))
    (new : targetReadRetiredPads v lam C i) (past : targetGatePastKeys v lam C i) :
    let rest := targetGateFuturePad π split tracks b (i.val+1) _ future ⊗ₖ targetGatePastPad π T i past
    let E := targetGateHadamardOutput R i r hGate
    (targetGateBoundaryPad π split tracks b (i.val+1) T keys future (new,past)).submatrix E E =
      packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ rest := by
  intro rest E
  let close := targetGateBoundaryClose R (v := v) i
  let data := packetBankPadMatrix π (padComponents _ ∘ keys)
  let retired := targetGateRetiredPad π i new
  let P := targetGateBoundaryPad π split tracks b (i.val+1) T keys future (new,past)
  have hClose : P.submatrix close close = data ⊗ₖ (retired ⊗ₖ rest) :=
    targetGateBoundaryPad_close π split tracks b i T keys future new past
  let splitRetired := Equiv.cast (targetGateRetired_hadamard v i r hGate)
  have hTag : (compiledTargetWord lam C)[i.val]? = some (.h r) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some hGate)
  have hOne : retired (splitRetired.symm ()) (splitRetired.symm ()) = 1 := by
    let other : targetGateRetiredBasis v lam C i ≃ Unit := Equiv.cast (congrArg (targetGateRetiredBasisAt v) hTag)
    have hSame : splitRetired.symm () = other.symm () := splitRetired.injective (Subsingleton.elim _ _)
    rw [hSame]
    unfold retired
    have hRetired := targetGateRetiredPad_hadamard (C := C) (i := i.val) π hTag new
    have he := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) hRetired
    change (targetGateRetiredPad π i new).submatrix other.symm other.symm () () = _ at he
    simpa only [Matrix.submatrix_apply,Matrix.one_apply,if_true] using he
  ext a d
  have he (x : RegisterBasis v (Width lam C) × TargetGateOutside v lam C R i) :
      E x = close (x.1,splitRetired.symm (),x.2) := rfl
  rw [Matrix.submatrix_apply,he,he]
  have hEntry := congrArg (fun M => M (a.1,splitRetired.symm (),a.2) (d.1,splitRetired.symm (),d.2)) hClose
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply] at hEntry
  change P (close (a.1,splitRetired.symm (),a.2)) (close (d.1,splitRetired.symm (),d.2)) = _
  rw [hEntry]
  rw [hOne,one_mul]
  rfl

/-- The original complete H key reindex supplies exactly the measured
word and continued canonical pad between two chronological boundaries. -/
theorem targetGateHadamardBoundary_transport {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .h r) (T : Matrix R R ℂ) (keys : Fin (Width lam C) → PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i ((compiledTargetWord lam C).length-i.val))
    (new : targetReadRetiredPads v lam C i) (past : targetGatePastKeys v lam C i) :
    let expanded := cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i)) future
    let head : PadPair v × PadPair v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard π split tracks b i r hGate)) expanded.1
    let HWord := NativeMeasuredWord (1*(3*7^v+3*7^v))
    let input := targetGateHadamardInput R i r hGate
    let output := targetGateHadamardOutput R i r hGate
    let basis := (Equiv.refl HWord).prodCongr output.symm
    let Ref := TargetGateOutside v lam C R i
    let H := loadedHadamardPreparation v (Width lam C) r Ref
    let W := (preparePhysicalBellRead v 1 (Equiv.refl _) H).submatrix basis input
    let frame := Function.update (fun _ : Fin (Width lam C) => (false,false)) r (b.hadamard i)
    let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
    let U := (((1 : Matrix HWord HWord ℂ) ⊗ₖ Fᴴ) * preparePhysicalBellRead v 1 π H).submatrix basis input
    let E := targetHadamardOriginalPadEquiv v π r (b.hadamard i) (keys,head)
    let P := targetGateBoundaryPad π split tracks b i T keys future past
    let Q := targetGateBoundaryPad π split tracks b (i.val+1) T E.1 expanded.2 (new,past)
    ∃ phase : ZMod 2, W * P = PauliBinary.sign phase • ((wordPadMatrix E.2 ⊗ₖ Q) * U) := by
  intro expanded head HWord input output basis Ref H W frame F U E P Q
  let rest := targetGateFuturePad π split tracks b (i.val+1) _ expanded.2 ⊗ₖ targetGatePastPad π T i past
  have hP := targetGateHadamardInput_pad π split tracks b i r hGate T keys future past
  have hQ := targetGateHadamardOutput_pad π split tracks b i r hGate T E.1 expanded.2 new past
  let left := packetPairPadMatrix v π (padComponents _ head.1) (padComponents _ head.2) ⊗ₖ
    (packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ rest)
  let right := packetBankPadMatrix π (padComponents _ ∘ E.1) ⊗ₖ rest
  change P.submatrix input.symm input.symm = left at hP
  change Q.submatrix output output = right at hQ
  have hP' : left.submatrix input input = P := by
    rw [← hP,Matrix.submatrix_submatrix]
    ext a d
    simp only [Matrix.submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply]
  have hQ' : right.submatrix output.symm output.symm = Q := by
    rw [← hQ,Matrix.submatrix_submatrix]
    ext a d
    simp only [Matrix.submatrix_apply,Function.comp_apply,Equiv.apply_symm_apply]
  have hLive := targetHadamardOriginalPadEquiv_live v π r (b.hadamard i) keys head.1 head.2
  have hPad : E.2 = physicalBellWordPad v 1 (fun _ => (padComponents _ ∘ keys) r) (fun _ => padComponents _ head.1) :=
    targetHadamardOriginalPadEquiv_measured v π r (b.hadamard i) keys head.1 head.2
  obtain ⟨phase,hPhase⟩ := targetGateHadamardMaskTransport R i r hGate π (padComponents _ ∘ keys)
    (padComponents _ head.1) (padComponents _ head.2) (b.hadamard i) rest
  rw [← hLive] at hPhase
  refine ⟨phase,?_⟩
  rw [← hP',← hQ',hPad]
  exact hPhase

end QSampVerif
