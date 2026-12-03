import Theorems.Lem_QSampVerif_NativeSharedPipelineSchedule

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval

/-- The disclosure transmits the identities of the selected preparation
copies. It does not change the honest prover's quantum state and has
an empty honest reply. -/
def Prover.appendDisclosure (P : Prover) : Prover :=
  ⟨P.n,P.steps ++ [⟨[],[],[]⟩]⟩

@[simp] theorem Prover.appendDisclosure_rounds (P : Prover) :
    P.appendDisclosure.steps.length = P.steps.length+1 := by simp [Prover.appendDisclosure]

theorem Prover.appendDisclosure_valid (P : Prover) (hP : P.Valid) : P.appendDisclosure.Valid := by
  intro s hs
  obtain h | h := List.mem_append.mp hs
  · exact hP s h
  · have he : s = ⟨[],[],[]⟩ := List.mem_singleton.mp h
    rw [he]
    simp

/-- Append the public disclosure round to an arbitrary uniform
preparation prover without changing its quantum register. -/
theorem Prover.appendDisclosure_qpt (P : ℕ → TargetCircuit → Prover) (hP : IsQPTProver P) :
    IsQPTProver (fun lam C => (P lam C).appendDisclosure) := by
  obtain ⟨hValid,encode,hEncode,he⟩ := hP
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let code := selfDelim (roundCode (⟨[],[],[]⟩ : RoundStep 0))
  let suffix := StringTransducers.rewriteBits code [] (fun _ => [])
  have hSuffix : PolyTimeComputable suffix := StringTransducers.rewriteBits_polytime ..
  let grow (w : Str) := tup [field 0 w,field 1 w ++ suffix w]
  have hGrow : PolyTimeComputable grow := (hField 0).tup2 ((hField 1).append hSuffix)
  refine ⟨fun lam C => (P lam C).appendDisclosure_valid (hValid lam C),grow ∘ encode,hGrow.comp hEncode,?_⟩
  intro lam C
  let base := P lam C
  let body := tup (base.steps.map roundCode)
  let w := base.encode
  have h0 : field 0 w = unary base.n := hF 0 ![unary base.n,body]
  have h1 : field 1 w = body := hF 1 ![unary base.n,body]
  have hSuffix' : suffix w = code := by
    have h : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [suffix,StringTransducers.rewriteBits,h,List.append_nil]
  change grow (encode (commonInput lam C)) = _
  rw [he]
  change tup [field 0 w,field 1 w ++ suffix w] = _
  rw [h0,h1,hSuffix']
  have hCode : code = selfDelim (roundCode (⟨[],[],[]⟩ : RoundStep base.n)) := rfl
  rw [hCode]
  change tup [unary base.n,body ++ selfDelim (roundCode (⟨[],[],[]⟩ : RoundStep base.n))] =
    tup [unary base.n,tup ((base.steps ++ [(⟨[],[],[]⟩ : RoundStep base.n)]).map roundCode)]
  simp only [List.map_append,List.map_cons,List.map_nil,body,tup,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

end QSampVerif
