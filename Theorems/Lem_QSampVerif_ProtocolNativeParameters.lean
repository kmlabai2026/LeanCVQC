import Theorems.Lem_QSampVerif_ProtocolSourceParameters
import Theorems.Lem_QSampVerif_UnaryCeilingPower

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem ceilingLogUnary_polytime (base : ℕ) (hBase : 1 < base) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n : ℕ, f (unary n) = unary (Nat.clog base n) := by
  obtain ⟨raise,hRaise,hr⟩ := UnaryCeilingPower.polytime base 2 1 hBase (by decide) (by rw [pow_one]; omega)
  obtain ⟨logTwo,hLogTwo,hl⟩ := TicketPrecisionEmitter.clogUnary_polytime
  refine ⟨logTwo ∘ raise,hLogTwo.comp hRaise,?_⟩
  intro n
  change logTwo (raise (unary n)) = _
  rw [hr,hl,Nat.clog_pow 2 _ (by decide)]

/-- The native thresholds, copy counts and authentication parameters in
Section 14. The last two fields count leaves of the arity-four and
arity-fourteen trees. Their public copy counts are twice the leaf counts. -/
def protocolNativeParameterWord (μ : ℕ) : Str :=
  let d := 8*μ
  let h := μ^3
  let ell := Nat.clog 2 (h+2*d+1)
  let v := Nat.clog 3 h
  tup [unary d,unary (256*d),unary h,unary ell,unary v,unary (3^v),unary (7^v),unary (4^ell),unary (14^ell)]

/-- Compile the published depth and fixed-arity output counts without
running an exponential-size computation on the security-scale word. -/
theorem protocolNativeParameterWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ μ : ℕ, f (unary μ) = protocolNativeParameterWord μ := by
  let m := argument (0 : Fin 1)
  have hD : HasProgram (fun a : Fin 1 → ℕ => 8*a 0) := mul (constant 8) m
  have hH : HasProgram (fun a : Fin 1 → ℕ => (a 0)^3) := by
    simpa only [pow_succ,pow_zero,one_mul] using mul (mul m m) m
  obtain ⟨t,hTolerance,ht⟩ := mul (constant 256) hD
  obtain ⟨limit,hLimit,hlimit⟩ := add (add hH (mul (constant 2) hD)) (constant 1)
  obtain ⟨d,hDefect,hd⟩ := hD
  obtain ⟨h,hCutoff,hh⟩ := hH
  obtain ⟨binaryLog,hBinaryLog,hl⟩ := TicketPrecisionEmitter.clogUnary_polytime
  obtain ⟨ternaryLog,hTernaryLog,hv⟩ := ceilingLogUnary_polytime 3 (by decide)
  obtain ⟨distance,hDistance,hdist⟩ := UnaryCeilingPower.polytime 3 3 1 (by decide) (by decide) (by decide)
  obtain ⟨width,hWidth,hw⟩ := UnaryCeilingPower.polytime 3 7 2 (by decide) (by decide) (by decide)
  obtain ⟨four,hFour,hfour⟩ := UnaryCeilingPower.polytime 2 4 2 (by decide) (by decide) (by decide)
  obtain ⟨fourteen,hFourteen,hfourteen⟩ := UnaryCeilingPower.polytime 2 14 4 (by decide) (by decide) (by decide)
  let defect := d ∘ selfDelim
  let tolerance := t ∘ selfDelim
  let cutoff := h ∘ selfDelim
  let threshold := limit ∘ selfDelim
  have hFrame := StringTransducers.selfDelim_polytime
  have hM : PolyTimeComputable threshold := hLimit.comp hFrame
  have hB : PolyTimeComputable cutoff := hCutoff.comp hFrame
  let fields := [defect,tolerance,cutoff,binaryLog ∘ threshold,ternaryLog ∘ cutoff,distance ∘ cutoff,
    width ∘ cutoff,four ∘ threshold,fourteen ∘ threshold]
  have hf : PolyTimeComputable (fun w => tup (fields.map fun g => g w)) := by
    apply tuple_polytime
    intro g hg
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hDefect.comp hFrame
    · exact hTolerance.comp hFrame
    · exact hB
    · exact hBinaryLog.comp hM
    · exact hTernaryLog.comp hB
    · exact hDistance.comp hB
    · exact hWidth.comp hB
    · exact hFour.comp hM
    · exact hFourteen.comp hM
  refine ⟨_,hf,?_⟩
  intro μ
  have hInput : input (fun _ : Fin 1 => μ) = selfDelim (unary μ) := by
    simp only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hDef : defect (unary μ) = unary (8*μ) := by
    change d (selfDelim (unary μ)) = _
    rw [← hInput]
    exact hd _
  have hTol : tolerance (unary μ) = unary (256*(8*μ)) := by
    change t (selfDelim (unary μ)) = _
    rw [← hInput]
    exact ht _
  have hCube : cutoff (unary μ) = unary (μ^3) := by
    change h (selfDelim (unary μ)) = _
    rw [← hInput]
    exact hh _
  have hCut : threshold (unary μ) = unary (μ^3+2*(8*μ)+1) := by
    change limit (selfDelim (unary μ)) = _
    rw [← hInput]
    exact hlimit _
  simp only [fields,List.map_cons,List.map_nil,Function.comp_apply,hDef,hTol,hCube,hCut,hl,hv,hdist,hw,hfour,hfourteen,
    protocolNativeParameterWord]

theorem protocolNativeParametersFromCommon_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = protocolNativeParameterWord (protocolScale lam C.encode.length) := by
  obtain ⟨scale,hScale,hs⟩ := protocolScale_polytime
  obtain ⟨params,hParams,hp⟩ := protocolNativeParameterWord_polytime
  refine ⟨params ∘ scale,hParams.comp hScale,?_⟩
  intro lam C
  change params (scale (commonInput lam C)) = _
  rw [hs,hp]

end QSampVerif
