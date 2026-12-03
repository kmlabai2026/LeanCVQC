import Theorems.Lem_QSampVerif_ProtocolSelectedRosterFacts

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

noncomputable def protocolPreparationRevealRows (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) : List PreparationRevealRow :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := NativeMeasurement.protocolCoinPrecision μ
  let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) (protocolPermutationTape lam C first raw))
  preparationRosterRevealRows v ell bits π (protocolPreparationJobs lam C) (protocolPreparationRunTapes lam C first raw)

theorem protocolPreparationReveal_eq (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    protocolPreparationReveal lam C first raw = tup ((protocolPreparationRevealRows lam C first raw).map preparationRevealRowCode) :=
  congrArg tup (preparationRosterReveals_eq _ _ _ _ _ _)

theorem protocolPreparationRevealRows_length (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    (protocolPreparationRevealRows lam C first raw).length = (protocolPreparationJobs lam C).length :=
  preparationRosterRevealRows_length _ _ _ _ _ _ (protocolPreparationRunTapes_length lam C first raw).symm

private theorem resourceHandoffArguments_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first (raw : Str) (base : ℕ) (bank : Str),
      let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
      let js := protocolPreparationJobs lam C
      let rows := protocolPreparationRevealRows lam C first raw
      f (tup [commonInput lam C,unary first,raw,unary base,bank]) =
        tup [unary (7^v),unary base,bank,preparationJobsCode js,tup (rows.map preparationRevealRowCode),unary js.length] := by
  obtain ⟨reveal,hReveal,he⟩ := protocolPreparationReveal_polytime
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨width,hWidth,hw⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨count,hCount,hc⟩ := framedListLength_polytime
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let block := width ∘ header ∘ field 0
  have hBlock : PolyTimeComputable block := hWidth.comp (hHeader.comp (hField 0))
  let roster := jobs ∘ field 0
  have hRoster : PolyTimeComputable roster := hJobs.comp (hField 0)
  let size := count ∘ roster
  have hSize : PolyTimeComputable size := hCount.comp hRoster
  let opening (w : Str) := reveal (tup [field 0 w,field 1 w,field 2 w])
  have hOpening : PolyTimeComputable opening := by
    apply hReveal.comp
    apply tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let args (w : Str) := tup [block w,field 3 w,field 4 w,roster w,opening w,size w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [block,field 3,field 4,roster,opening,size]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hBlock
    · exact hField 3
    · exact hField 4
    · exact hRoster
    · exact hOpening
    · exact hSize
  refine ⟨args,hArgs,?_⟩
  intro lam C first raw base bank v js rows
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := NativeMeasurement.protocolCoinPrecision μ
  let x := commonInput lam C
  let a : Fin 5 → Str := ![x,unary first,raw,unary base,bank]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hBlockEq : block w = unary (7^v) := by
    change width (header (field 0 w)) = _
    rw [show field 0 w = x from hA 0,hh]
    have hWord : preparationTapeHeader μ = tup [] ++ selfDelim (unary (7^v)) ++ tup [unary bits,unary (4^ell),unary (14^ell)] := by
      simp only [preparationTapeHeader,tup,List.flatMap_cons,List.flatMap_nil,List.nil_append]
      rfl
    rw [hWord]
    exact hw [] rfl (unary (7^v)) (tup [unary bits,unary (4^ell),unary (14^ell)])
  have hRosterEq : roster w = preparationJobsCode js := by
    change jobs (field 0 w) = _
    rw [show field 0 w = x from hA 0,hj]
  have hSizeEq : size w = unary js.length := by
    change count (roster w) = _
    rw [hRosterEq,preparationJobsCode,hc,List.length_map]
  have hOpeningEq : opening w = tup (rows.map preparationRevealRowCode) := by
    change reveal (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [show field 0 w = x from hA 0,show field 1 w = unary first from hA 1,show field 2 w = raw from hA 2,he]
    exact protocolPreparationReveal_eq lam C first raw
  change tup [block w,field 3 w,field 4 w,roster w,opening w,size w] = _
  rw [hBlockEq,show field 3 w = unary base from hA 3,show field 4 w = bank from hA 4,hRosterEq,hOpeningEq,hSizeEq]

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

set_option maxHeartbeats 2400000 in
/-- Convert the accepted front's chronological terminal bank into the
ordered authenticated leaves of every distillation tree in the target. -/
theorem protocolSelectedResourceHandoff_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first (raw : Str) (base n start : ℕ) (keys : List Str),
      let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
      let jobs := protocolPreparationJobs lam C
      let rows := protocolPreparationRevealRows lam C first raw
      let plans := protocolRosterPlansFromTape lam C first raw
      let copies := mbqcVerifierCopies 0 0 start plans
      base+mbqcPlanVertices plans ≤ n → (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length →
      f (tup [commonInput lam C,unary first,raw,unary base,tup [tup (copies.map MBQCVerifierCopy.code),tup keys]]) =
        tup (preparationSelectedRosterBank v base jobs rows copies keys) := by
  obtain ⟨render,hRender,hr⟩ := preparationSelectedRosterBank_polytime
  obtain ⟨args,hArgs,ha⟩ := resourceHandoffArguments_polytime
  refine ⟨render ∘ args,hRender.comp hArgs,?_⟩
  intro lam C first raw base n start keys v js rows plans copies hData hKeys
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := NativeMeasurement.protocolCoinPrecision μ
  let bank := tup [tup (copies.map MBQCVerifierCopy.code),tup keys]
  let encoded := tup [unary (7^v),unary base,bank,preparationJobsCode js,
    tup (rows.map preparationRevealRowCode),unary js.length]
  have hLen : js.length = rows.length := (protocolPreparationRevealRows_length lam C first raw).symm
  let tapes := protocolPreparationRunTapes lam C first raw
  let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) (protocolPermutationTape lam C first raw))
  have hPlans : preparationRosterPlans v ell bits π js tapes = plans := rfl
  have hRows : preparationRosterRevealRows v ell bits π js tapes = rows := rfl
  have hCopyPlan : mbqcVerifierCopies 0 0 start (preparationRosterPlans v ell bits π js tapes) = copies :=
    congrArg (mbqcVerifierCopies 0 0 start) hPlans
  have hFit := preparationRosterSelected_fits v ell bits base n start π js tapes keys
    (protocolPreparationRunTapes_length lam C first raw).symm
    (hPlans.symm ▸ hData) (hCopyPlan.symm ▸ hKeys)
  dsimp only at hFit
  rw [hCopyPlan,hRows] at hFit
  have hArg : args (tup [commonInput lam C,unary first,raw,unary base,bank]) = encoded := ha lam C first raw base bank
  have hRenderEq : render encoded = tup (preparationSelectedRosterBank v base js rows copies keys) :=
    hr v base n js rows copies keys hLen hFit
  exact (congrArg render hArg).trans hRenderEq

end QSampVerif
