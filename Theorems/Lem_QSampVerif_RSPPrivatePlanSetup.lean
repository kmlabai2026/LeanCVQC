import Theorems.Lem_QSampVerif_MBQCCopyModes
import Theorems.Lem_QSampVerif_RSPAttemptCoinFields

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem privatePlanShapes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCCopyPlan, f (tup (plans.map MBQCCopyPlan.encode)) =
      tup ((plans.map MBQCCopyPlan.shape).map RSPCopyShape.encode) := by
  obtain ⟨shape,hShape,hs⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hShape)
  refine ⟨f,hf,?_⟩
  intro plans
  have hp (p : MBQCCopyPlan) : shape p.encode = p.shape.encode := hs ![p.shape.encode,
    tup (p.angles.map fun a => List.ofFn (MBQCPadWord.phaseBits a))]
  rw [h,List.flatMap_map]
  simp only [Function.comp_apply,hp,tup,List.map_map,List.flatMap_map,Function.comp_def]

/-- The source's requested axes come from the very same private plan
records that the verifier uses in the later edge and terminal phases. -/
theorem rspSetupFromPrivatePlans_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code : Str),
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (plans.map MBQCCopyPlan.encode),code]) =
        (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code).encode := by
  obtain ⟨shape,hShape,hs⟩ := privatePlanShapes_polytime
  obtain ⟨setup,hSetup,hp⟩ := rspSetupFromCopies_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let args := [field 0,field 1,field 2,field 3,field 4,field 5,shape ∘ field 6,field 7]
  have hArgs : PolyTimeComputable (fun w => tup (args.map fun g => g w)) := by
    apply tuple_polytime
    intro g hg
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact hField 5
    · exact hShape.comp (hField 6)
    · exact hField 7
  refine ⟨fun w => setup (tup (args.map fun g => g w)),hSetup.comp hArgs,?_⟩
  intro C₀ d κ depth bits cap plans code
  let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (plans.map MBQCCopyPlan.encode),code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  change setup (tup (args.map fun g => g w)) = _
  simp only [args,List.map_cons,List.map_nil,Function.comp_apply,hA]
  change setup (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,shape (tup (plans.map MBQCCopyPlan.encode)),code]) = _
  rw [hs,hp]

/-- Public source lengths are computed from the normalization of the
source settings. Only sizes, rather than the private requested axes, are
needed to set the transcript and random-tape boundaries. -/
theorem rspPrivatePlanSourceLengths_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ p : RSPPublicSetup, f p.encode = tup [unary (2*rspAttemptCount p.calibration p.modes.length p.defect+1),
        unary (rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits)] := by
  obtain ⟨numbers,hNumbers,hn⟩ := tupField_polytime (0 : Fin 5)
  obtain ⟨bits,hBits,hb⟩ := rspSourceCoinLen_program hS
  let fields : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0,fun a => a 1,fun a => a 2]
  have hf (i : Fin 3) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  obtain ⟨rounds,hRounds,hr⟩ := reindex rspAttemptRounds_program fields hf
  refine ⟨fun w => tup [rounds (numbers w),bits (numbers w)],
    (hRounds.comp hNumbers).tup2 (hBits.comp hNumbers),?_⟩
  intro p
  change tup [rounds (numbers p.encode),bits (numbers p.encode)] = _
  rw [show numbers p.encode = input p.numerals from hn p.fields,hr,hb]
  rfl

end QSampVerif.HNTest
