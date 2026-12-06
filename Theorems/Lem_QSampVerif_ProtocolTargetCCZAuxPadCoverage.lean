import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZAuxPadGeometry

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8900
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation

private theorem targetCCZAux_evalKind (j : Fin cczEvaluationJobs.length) (p : TargetCCZAuxPacket)
    (h : p.jobOffset = j.val) : cczEvaluationJobs[j] = p.kind := by
  have hp := p.rosterKind
  rw [h,List.getElem?_eq_getElem j.isLt] at hp
  exact Option.some.inj hp

/-- Every packet after the magic source in the original target evaluation
prefix belongs to one of its actual fresh auxiliary labels. -/
theorem targetCCZAuxPacket_coversEvaluation (j : Fin cczEvaluationJobs.length) (hPos : 0 < j.val)
    (r : Fin cczEvaluationJobs[j].logicalWires) :
    ∃ p : TargetCCZAuxPacket, p.jobOffset = j.val ∧ p.row.val = r.val := by
  have hEnd : j.val < 14 := j.isLt
  by_cases hHad : j.val < 5
  · let g : Fin 4 := ⟨j.val-1,by omega⟩
    have hJob : (TargetCCZAuxPacket.hadamard g 0).jobOffset = j.val := by
      change 1+(j.val-1) = j.val
      omega
    have hKind : cczEvaluationJobs[j] = .hadamard := targetCCZAux_evalKind j (.hadamard g 0) hJob
    let e : Fin 2 := Fin.cast (congrArg PreparationTreeKind.logicalWires hKind) r
    exact ⟨.hadamard g e,hJob,rfl⟩
  by_cases hGadget : j.val < 8
  · let g : Fin 3 := ⟨j.val-5,by omega⟩
    let first : GadgetEndpoint 2 := ((false,false,0),0)
    have hJob : (TargetCCZAuxPacket.gadget g first).jobOffset = j.val := by
      change 5+(j.val-5) = j.val
      omega
    have hKind : cczEvaluationJobs[j] = .cnotPair := targetCCZAux_evalKind j (.gadget g first) hJob
    let e : Fin 32 := Fin.cast (congrArg PreparationTreeKind.logicalWires hKind) r
    refine ⟨.gadget g (PreparationTreeKind.cnotGadgetEndpoints.symm e),hJob,?_⟩
    exact congrArg Fin.val (PreparationTreeKind.cnotGadgetEndpoints.apply_symm_apply e)
  let g : Fin 3 := ⟨(j.val-8)/2,by omega⟩
  let e : Fin 2 := ⟨(j.val-8)%2,by omega⟩
  have hJob : (TargetCCZAuxPacket.lower g e).jobOffset = j.val := by
    change 8+2*((j.val-8)/2)+(j.val-8)%2 = j.val
    omega
  have hKind : cczEvaluationJobs[j] = .zero := targetCCZAux_evalKind j (.lower g e) hJob
  let t : Fin 1 := Fin.cast (congrArg PreparationTreeKind.logicalWires hKind) r
  have hr : r.val < 1 := t.isLt
  refine ⟨.lower g e,hJob,?_⟩
  change 0 = r.val
  omega

end QSampVerif
