import Theorems.Lem_QSampVerif_ProtocolRosterFromTape

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

/-- Request one leaf count from the public run header, using the actual
resource kind to distinguish four-ary and fourteen-ary trees. -/
private theorem preparationRevealCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v ell bits k, f (tup [runPlanHeader v ell bits,PreparationTreeKind.code k]) = unary (k.realCopies ell) := by
  obtain ⟨kind,hKind,hk⟩ := preparationKindData_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  obtain ⟨flag,hFlag,hs⟩ := tupField_polytime (2 : Fin 3)
  let index := flag ∘ kind ∘ outer 1
  have hIndex : PolyTimeComputable index := hFlag.comp (hKind.comp (hOuter 1))
  let choices (w : Str) := tup [field 2 (outer 0 w),field 3 (outer 0 w)]
  have hChoices : PolyTimeComputable choices := ((hField 2).comp (hOuter 0)).tup2 ((hField 3).comp (hOuter 0))
  refine ⟨fun w => pick (tup [index w,choices w]),hPick.comp (hIndex.tup2 hChoices),?_⟩
  intro v ell bits k
  let h := runPlanHeader v ell bits
  let w := tup [h,k.code]
  have h0 : outer 0 w = h := hO 0 ![h,k.code]
  have h1 : outer 1 w = k.code := hO 1 ![h,k.code]
  let data : Fin 4 → Str := ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  have hChoice : choices w = tup [unary (4^ell),unary (14^ell)] := by
    change tup [field 2 (outer 0 w),field 3 (outer 0 w)] = _
    rw [h0,show field 2 h = unary (4^ell) from hF 2 data,show field 3 h = unary (14^ell) from hF 3 data]
  have hIndexEq : index w = unary (if k = .ccz then 1 else 0) := by
    change flag (kind (outer 1 w)) = _
    rw [h1,hk]
    exact hs (fun i => unary (preparationKindData k i))
  change pick (tup [index w,choices w]) = _
  rw [hIndexEq,hChoice,hp _ _ (by split <;> simp)]
  cases k <;> rfl

/-- The reveal packet for one run uses the plan compiler and the selected
positions of that very plan. -/
private theorem preparationRunRevealFromWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k v, 1 ≤ v → ∀ ell bits (raw : Str) (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      let tape := preparationRunTapeFromWord k ell bits raw
      f (tup [tup [runPlanHeader v ell bits,List.ofFn πTape],tup [k.code,raw]]) =
        mbqcRunReveal (k.realCopies ell) (preparationRunPlans v π tape) := by
  obtain ⟨count,hCount,hc⟩ := preparationRevealCount_polytime
  obtain ⟨run,hRun,hr⟩ := preparationRunPlanDispatch_polytime
  obtain ⟨reveal,hReveal,hs⟩ := mbqcRunReveal_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let needs (w : Str) := count (tup [field 0 (field 0 w),field 0 (field 1 w)])
  have hNeeds : PolyTimeComputable needs := hCount.comp
    (((hField 0).comp (hField 0)).tup2 ((hField 0).comp (hField 1)))
  refine ⟨fun w => reveal (tup [needs w,run w]),hReveal.comp (hNeeds.tup2 hRun),?_⟩
  intro k v hv ell bits raw πTape π tape
  let h := runPlanHeader v ell bits
  let a := tup [h,List.ofFn πTape]
  let z := tup [k.code,raw]
  let w := tup [a,z]
  have h0 : field 0 w = a := hF 0 ![a,z]
  have h1 : field 1 w = z := hF 1 ![a,z]
  have hNeed : needs w = unary (k.realCopies ell) := by
    change count (tup [field 0 (field 0 w),field 0 (field 1 w)]) = _
    rw [h0,h1,show field 0 a = h from hF 0 ![h,List.ofFn πTape],show field 0 z = k.code from hF 0 ![k.code,raw],hc]
  change reveal (tup [needs w,run w]) = _
  rw [hNeed,show run w = tup ((preparationRunPlans v π tape).map MBQCCopyPlan.encode) from hr k v hv ell bits raw πTape]
  exact hs _ _ (preparationRunPlans_realPositions v π tape).ge

/-- Each row opens the real copies of the matching job in the order in
which those copies supply the authenticated distillation leaves. -/
noncomputable def preparationRosterReveals (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) : List Str :=
  (jobs.zip tapes).map fun p => mbqcRunReveal (p.1.realCopies ell)
    (preparationRunPlans v π (preparationRunTapeFromWord p.1 ell bits p.2))

private theorem preparationRosterRevealWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ ell bits
      (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))) (jobs : List PreparationTreeKind) (tapes : List Str),
      jobs.length = tapes.length →
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      f (tup [tup [runPlanHeader v ell bits,List.ofFn πTape],preparationJobsCode jobs,tup tapes,unary jobs.length]) =
        tup (preparationRosterReveals v ell bits π jobs tapes) := by
  obtain ⟨reveal,hReveal,hr⟩ := preparationRunRevealFromWord_polytime
  obtain ⟨f,hf,h⟩ := preparationRosterRows_polytime (StringTransducers.selfDelim_polytime.comp hReveal)
  refine ⟨f,hf,?_⟩
  intro v hv ell bits πTape jobs tapes hLen π
  rw [h _ _ _ hLen]
  simp only [Function.comp_apply]
  rw [List.flatMap_congr (fun p _ => congrArg selfDelim (hr p.1 v hv ell bits p.2 πTape))]
  simp only [tup,preparationRosterReveals,List.flatMap_map]
  rfl

noncomputable def protocolPreparationReveal (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) : Str :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := NativeMeasurement.protocolCoinPrecision μ
  let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) (protocolPermutationTape lam C first raw))
  tup (preparationRosterReveals v ell bits π (protocolPreparationJobs lam C) (protocolPreparationRunTapes lam C first raw))

/-- Emit the entire real-copy and leaf assignment message from the same
private tape and boundary used by the verifier's preparation plans. -/
theorem protocolPreparationReveal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first raw, f (tup [commonInput lam C,unary first,raw]) = protocolPreparationReveal lam C first raw := by
  obtain ⟨input,hInput,hi⟩ := protocolRosterInputFromTape_polytime
  obtain ⟨reveal,hReveal,hr⟩ := preparationRosterRevealWord_polytime
  refine ⟨reveal ∘ input,hReveal.comp hInput,?_⟩
  intro lam C first raw
  change reveal (input (tup [commonInput lam C,unary first,raw])) = _
  rw [hi]
  exact hr _ (protocolAuthLevel_positive lam C) _ _ (protocolPermutationTape lam C first raw) _ _
    (protocolPreparationRunTapes_length lam C first raw).symm

end QSampVerif
