import Theorems.Lem_QSampVerif_RSPPrivatePlanSetup
import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Public geometry determines a reference normalization used solely for
source dimensions and sizes. Private source requests still use the actual modes. -/
def rspSetupFromPublicGeometry (C₀ d κ depth bits cap : ℕ) (ds : List MBQCDimensions) (code : Str) : RSPPublicSetup :=
  rspSetupFromModes C₀ d κ depth bits cap (List.replicate (ds.map MBQCDimensions.vertices).sum .computational) code

theorem rspSetupFromPublicGeometry_sameSizes (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code : Str) :
    let publicSetup := rspSetupFromPublicGeometry C₀ d κ depth bits cap (plans.map MBQCCopyPlan.dimensions) code
    let privateSetup := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
    publicSetup.side = privateSetup.side ∧ publicSetup.numerals = privateSetup.numerals := by
  intro publicSetup privateSetup
  have hLen : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = mbqcPlanVertices plans := by
    rw [mbqcSourceModes_width]
    simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hPad : publicSetup.modes.length = privateSetup.modes.length := by
    simp only [publicSetup,privateSetup,rspSetupFromPublicGeometry,rspSetupFromModes,rspPaddedModes_length,List.length_replicate,hLen,mbqcPlanVertices]
  constructor
  · simp only [publicSetup,privateSetup,rspSetupFromPublicGeometry,rspSetupFromModes,List.length_replicate,hLen,mbqcPlanVertices]
  · ext i
    fin_cases i <;> first | exact hPad | rfl

theorem rspSetupFromPublicGeometry_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (ds : List MBQCDimensions) (code : Str),
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]) =
        (rspSetupFromPublicGeometry C₀ d κ depth bits cap ds code).encode := by
  obtain ⟨totals,hTotals,ht⟩ := mbqcCopyTotals_polytime
  obtain ⟨area,hArea,ha⟩ := tupField_polytime (0 : Fin 4)
  obtain ⟨setup,hSetup,hs⟩ := rspSetupFromModes_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let computational := StringTransducers.rewriteBits [] [] (fun _ => [false])
  have hComputational : PolyTimeComputable computational := StringTransducers.rewriteBits_polytime ..
  let modes := computational ∘ area ∘ totals ∘ field 6
  have hModes : PolyTimeComputable modes := hComputational.comp (hArea.comp (hTotals.comp (hField 6)))
  let args := [field 0,field 1,field 2,field 3,field 4,field 5,modes,field 7]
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
    · exact hModes
    · exact hField 7
  refine ⟨fun w => setup (tup (args.map fun g => g w)),hSetup.comp hArgs,?_⟩
  intro C₀ d κ depth bits cap ds code
  let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  let m := (ds.map MBQCDimensions.vertices).sum
  have hM : area (totals (field 6 w)) = unary m := by
    rw [show field 6 w = tup (ds.map MBQCDimensions.code) from hA 6,ht ds]
    exact ha ![unary m,unary ((ds.map MBQCDimensions.edgeRounds).sum),unary ((ds.map MBQCDimensions.terminalRounds).sum),
      unary ((ds.map MBQCDimensions.coreWidth).sum)]
  have hZero (i : ℕ) : computational (unary i) = rspModeWord (List.replicate i .computational) := by
    simp only [computational,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil,rspModeWord,List.map_replicate]
    change List.flatMap (fun _ : Bool => [false]) (List.replicate i true) = List.replicate i false
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.singleton_append,ih]
  have hModesEq : modes w = rspModeWord (List.replicate m .computational) := by
    change computational (area (totals (field 6 w))) = _
    rw [hM,hZero]
  change setup (tup (args.map fun g => g w)) = _
  simp only [args,List.map_cons,List.map_nil,hA,hModesEq]
  exact hs C₀ d κ depth bits cap (List.replicate m .computational) code

end QSampVerif.HNTest
