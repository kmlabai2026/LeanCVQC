import Theorems.Lem_QSampVerif_ProtocolRunPlanDispatch

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

/-- All job intervals are processed in the public roster order. The
single code permutation is shared by every generated run. -/
noncomputable def preparationRosterPlans (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) : List MBQCCopyPlan :=
  (jobs.zip tapes).flatMap fun (k,w) => preparationRunPlans v π (preparationRunTapeFromWord k ell bits w)

theorem preparationRosterPlans_valid (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) :
    ∀ p ∈ preparationRosterPlans v ell bits π jobs tapes, p.Valid := by
  intro p hp
  obtain ⟨⟨k,w⟩,_,hp⟩ := List.mem_flatMap.mp hp
  exact preparationRunPlans_valid v π (preparationRunTapeFromWord k ell bits w) p hp

theorem preparationRosterPlans_geometry (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) :
    (preparationRosterPlans v ell bits π jobs tapes).map MBQCCopyPlan.dimensions =
      preparationGeometry v ell jobs := by
  induction jobs generalizing tapes with
  | nil => rfl
  | cons k jobs ih =>
    cases tapes with
    | nil => simp at hLen
    | cons w tapes =>
      have he : jobs.length = tapes.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hLen
      simp only [preparationRosterPlans,List.zip_cons_cons,List.flatMap_cons,List.map_append,preparationRunPlans_geometry,
        preparationGeometry]
      exact congrArg (List.replicate (k.copies ell) (k.dimensions v) ++ ·) (ih tapes he)

/-- Replay a polynomial-time row compiler on the matching public job and
private tape interval of each run, in the original roster order. -/
theorem preparationRosterRows_polytime {render : Str → Str} (hRender : PolyTimeComputable render) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (header : Str) (jobs : List PreparationTreeKind) (tapes : List Str),
      jobs.length = tapes.length →
      f (tup [header,preparationJobsCode jobs,tup tapes,unary jobs.length]) =
        (jobs.zip tapes).flatMap fun p => render (tup [header,tup [p.1.code,p.2]]) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose inner hInner hI using (fun j : Fin 4 => tupField_polytime j)
  let field (j : Fin 4) := inner j ∘ outer 0
  have hField (j : Fin 4) : PolyTimeComputable (field j) := (hInner j).comp (hOuter 0)
  let record (i : Fin 4) (w : Str) := lookup (tup [outer 1 w,field i w])
  have hRecord (i : Fin 4) : PolyTimeComputable (record i) :=
    hLookup.comp ((hOuter 1).tup2 (hField i))
  let row (w : Str) := render (tup [field 0 w,tup [record 1 w,record 2 w]])
  have hRow : PolyTimeComputable row := hRender.comp ((hField 0).tup2 ((hRecord 1).tup2 (hRecord 2)))
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,inner 3 w]),hLoop.comp (hIdent.tup2 (hInner 3)),?_⟩
  intro header jobs tapes hLen
  let a : Fin 4 → Str := ![header,preparationJobsCode jobs,tup tapes,unary jobs.length]
  let input := tup (List.ofFn a)
  let paired := jobs.zip tapes
  have hPairs : paired.length = jobs.length := by simp [paired,hLen]
  let result (p : PreparationTreeKind × Str) := render (tup [header,tup [p.1.code,p.2]])
  have hAt (i : ℕ) (hi : i < jobs.length) : row (tup [input,unary i]) = result (paired[i]'(by omega)) := by
    let w := tup [input,unary i]
    have h0 : outer 0 w = input := hO 0 ![input,unary i]
    have h1 : outer 1 w = unary i := hO 1 ![input,unary i]
    have hF (j : Fin 4) : field j w = a j := by
      change inner j (outer 0 w) = _
      rw [h0]
      exact hI j a
    have hKind : record 1 w = jobs[i].code := by
      change lookup (tup [outer 1 w,field 1 w]) = _
      rw [h1,show field 1 w = tup (jobs.map PreparationTreeKind.code) from hF 1,hl _ _ (by simpa using hi),List.getElem_map]
    have hRaw : record 2 w = tapes[i]'(by omega) := by
      change lookup (tup [outer 1 w,field 2 w]) = _
      rw [h1,show field 2 w = tup tapes from hF 2,hl _ _ (by omega)]
    have hPair : paired[i]'(by omega) = (jobs[i],tapes[i]'(by omega)) := by
      simp only [paired,List.getElem_zip]
    change render (tup [field 0 w,tup [record 1 w,record 2 w]]) = _
    rw [show field 0 w = header from hF 0,hKind,hRaw,hPair]
  change loop (tup [ident input,inner 3 input]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],
    show inner 3 input = unary jobs.length from hI 3 a,h]
  have hRows : ((List.range jobs.length).map (fun i => row (tup [input,unary i]))) =
      paired.map result := by
    apply List.ext_getElem
    · simp [hPairs]
    · intro i hi hi'
      rw [List.getElem_map,List.getElem_range,List.getElem_map]
      exact hAt i (by simpa using hi)
  change ((List.range jobs.length).map (fun i => row (tup [input,unary i]))).flatten = _
  rw [hRows,List.flatMap_def]

/-- The verifier computes every private copy plan from the matching run
interval while passing the same permutation tape to each run compiler. -/
theorem preparationRosterPlans_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ ell bits
      (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))) (jobs : List PreparationTreeKind) (tapes : List Str),
      jobs.length = tapes.length →
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      f (tup [tup [runPlanHeader v ell bits,List.ofFn πTape],preparationJobsCode jobs,tup tapes,unary jobs.length]) =
        tup ((preparationRosterPlans v ell bits π jobs tapes).map MBQCCopyPlan.encode) := by
  obtain ⟨dispatch,hDispatch,hd⟩ := preparationRunPlanDispatch_polytime
  obtain ⟨f,hf,h⟩ := preparationRosterRows_polytime hDispatch
  refine ⟨f,hf,?_⟩
  intro v hv ell bits πTape jobs tapes hLen π
  rw [h _ _ _ hLen,List.flatMap_congr (fun p _ => hd p.1 v hv ell bits p.2 πTape)]
  let plan (p : PreparationTreeKind × Str) := preparationRunPlans v π (preparationRunTapeFromWord p.1 ell bits p.2)
  change (jobs.zip tapes).flatMap (fun p => tup ((plan p).map MBQCCopyPlan.encode)) =
    tup (((jobs.zip tapes).flatMap plan).map MBQCCopyPlan.encode)
  simp only [tup,List.map_flatMap,List.flatMap_map,List.flatMap_assoc]

end QSampVerif
