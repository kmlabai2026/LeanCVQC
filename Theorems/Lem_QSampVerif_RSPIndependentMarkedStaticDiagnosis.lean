import Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticTemplate
import Theorems.Lem_QSampVerif_RSPIndependentMarkedLabelReplay

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeTapeTemplate HonestSourceEval Turing UnaryTupleArithmetic

/-- The post-first-reply program reads the same protected original
randomness and selected family as the message prepass. Its additional
input is the clipped original first prover report. -/
def independentMarkedStaticDiagnosisFields {size width : ℕ} (original : Fin size ↪ Fin width)
    (C₀ d κ L bits attempt : ℕ) (modes : List RSPComputationMode)
    (marks : Fin modes.length ↪ Fin width) (families : Fin modes.length × Fin 121 ↪ Fin width)
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) (code : Str) (raw : Template width) : Template width :=
  tuple [independentMarkedStaticFields original C₀ d κ L bits (2*attempt) modes
    (nativeMarksTemplate marks) (nativeFamiliesTemplate families) fresh,literal code,raw]

private theorem staticDiagnosisCompose {pack diagnose : Str → Str}
    (hPack : PolyTimeComputable pack) (hDiagnose : PolyTimeComputable diagnose) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ outer runtime code raw phase,
      pack outer = tup [phase,runtime] →
      f (tup [outer,code,raw]) = diagnose (tup [runtime,code,raw]) := by
  obtain ⟨readOuter,hOuter,hOuterRead⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨readCode,hCode,hCodeRead⟩ := tupField_polytime (1 : Fin 3)
  obtain ⟨readRaw,hRaw,hRawRead⟩ := tupField_polytime (2 : Fin 3)
  obtain ⟨second,hSecond,hSecondRead⟩ := tupField_polytime (1 : Fin 2)
  let data := second ∘ pack ∘ readOuter
  let input (w : Str) := tup [data w,readCode w,readRaw w]
  have hInput : PolyTimeComputable input := by
    refine tuple_polytime [data,readCode,readRaw] ?_
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSecond.comp (hPack.comp hOuter)
    · exact hCode
    · exact hRaw
  refine ⟨diagnose ∘ input,hDiagnose.comp hInput,?_⟩
  intro outer runtime code raw phase h
  let w := tup [outer,code,raw]
  have hData : data w = runtime := by
    change second (pack (readOuter w)) = _
    rw [show readOuter w = outer from hOuterRead ![outer,code,raw],h]
    exact hSecondRead ![phase,runtime]
  change diagnose (input w) = _
  simp only [input,hData,show readCode w = code from hCodeRead ![outer,code,raw],
    show readRaw w = raw from hRawRead ![outer,code,raw]]

/-- The diagnosis program shares the stopped static policy and the
independent auxiliary axes with the actual encrypted message prepass. -/
theorem independentMarkedStaticDiagnosis_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (original code raw : Str)
        (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j original
        let A := rspIndexedRequest C₀ d modes coins i
        let policy := aux.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i)
        let axes := sampleRSPTagAxes bits fresh
        let sk := (S.gen κ L (List.ofFn (coins i).keygen)).1
        f (tup [independentMarkedStaticInput C₀ d κ L bits (2*i) modes original aux fresh,code,raw]) =
          independentMarkedDiagnosticAxes A policy axes ++
            markedDefectLabelCode (decodeFirstReply S sk code (independentMarkedFirstPacket A reference policy axes (coins i)) raw) := by
  obtain ⟨pack,hPack,hPacked⟩ := independentMarkedStaticPacking_polytime hS
  obtain ⟨diagnose,hDiagnose,hDiagnosis⟩ := independentMarkedRuntimeDiagnosis_polytime hS reference
  obtain ⟨f,hF,hCompose⟩ := staticDiagnosisCompose hPack hDiagnose
  refine ⟨f,hF,?_⟩
  intro C₀ d κ L bits i modes original code raw aux fresh hC hd hK coins A policy axes sk
  let k := rspIndexedMarkedKept C₀ modes.length d coins i
  let prior := if k < modes.length then SourceCounters.tapeCount aux.marks k else d
  let s := independentMarkedStaticInput C₀ d κ L bits (2*i) modes original aux fresh
  let r := independentMarkedRuntimeInput C₀ d κ L bits i prior modes original
    (SourceCounters.nextTapeMark aux.marks k) (aux.familyAt k) fresh
  have hPackValue : pack s = tup [unary 0,r] := by
    have h := hPacked C₀ d κ L bits (2*i) modes original aux fresh hC hd hK
    simpa only [s,k,prior,r,coins,Nat.mul_div_cancel_left i (by decide : 0 < 2),Nat.mul_mod_right] using h
  let value (p : SourceSubstitution SourceDefectFamily) := independentMarkedDiagnosticAxes A p axes ++
    markedDefectLabelCode (decodeFirstReply S sk code (independentMarkedFirstPacket A reference p axes (coins i)) raw)
  have hRun : diagnose (tup [r,code,raw]) =
      value (sourceSubstitution prior d (SourceCounters.nextTapeMark aux.marks k) (aux.familyAt k)) :=
    hDiagnosis C₀ d κ L bits i prior modes original code raw (SourceCounters.nextTapeMark aux.marks k)
      (aux.familyAt k) fresh hC hd hK
  have hPolicy : sourceSubstitution prior d (SourceCounters.nextTapeMark aux.marks k) (aux.familyAt k) = policy :=
    aux.substitution_eq_static d k
  exact (hCompose s r code raw (unary 0) hPackValue).trans (hRun.trans (congrArg value hPolicy))

/-- Instantiate the actual diagnosis input from the arena's native
mark and family output banks and its original raw first-response wires. -/
theorem independentMarkedStaticDiagnosis_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (original : Fin size ↪ Fin width)
        (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (marks : Fin modes.length ↪ Fin width)
        (families : Fin modes.length × Fin 121 ↪ Fin width) (fresh : Fin (tagSampleBits bits) ↪ Fin width)
        (code : Str) (raw : Template width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → (∀ j, x (marks j) = aux.marks j) →
        (∀ j l, x (families (j,l)) = decide (sourceDefectFamilyIndex (aux.families j) = l)) →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ original))
        let A := rspIndexedRequest C₀ d modes coins i
        let policy := aux.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i)
        let axes := sampleRSPTagAxes bits (x ∘ fresh)
        let sk := (S.gen κ L (List.ofFn (coins i).keygen)).1
        f (instantiate x (independentMarkedStaticDiagnosisFields original C₀ d κ L bits i modes marks families fresh code raw)) =
          independentMarkedDiagnosticAxes A policy axes ++ markedDefectLabelCode
            (decodeFirstReply S sk code (independentMarkedFirstPacket A reference policy axes (coins i)) (instantiate x raw)) := by
  obtain ⟨f,⟨M⟩,hM⟩ := independentMarkedStaticDiagnosis_polytime hS reference
  refine ⟨f,M,?_⟩
  intro size width original C₀ d κ L bits i modes marks families fresh code raw x aux hC hd hK hMark hFamily
  have hStatic := independentMarkedStaticFields_instantiate original C₀ d κ L bits (2*i) modes
    (nativeMarksTemplate marks) (nativeFamiliesTemplate families) fresh x aux
    (nativeMarksTemplate_instantiate marks x aux hMark) (nativeFamiliesTemplate_instantiate families x aux hFamily)
  simp only [independentMarkedStaticDiagnosisFields,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal,hStatic]
  exact hM C₀ d κ L bits i modes (List.ofFn (x ∘ original)) code (instantiate x raw) aux (x ∘ fresh) hC hd hK

private theorem completeMarkedDiagnosis_polytime (dummy : Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ w, f w = if 36 ≤ w.length then w else dummy := by
  let length := StringTransducers.rewriteBits [] [] (fun _ => [true])
  have hLength : PolyTimeComputable length := StringTransducers.rewriteBits_polytime ..
  have hUnary (w : Str) : length w = unary w.length := by
    induction w with
    | nil => rfl
    | cons b rest ih =>
      have hStep : length (b::rest) = true :: length rest := by
        simp [length,StringTransducers.rewriteBits]
      rw [hStep,ih]
      rfl
  obtain ⟨cmp,hCmp,hValue⟩ := ifLt (argument (0 : Fin 1)) (constant 36) (constant 0) (constant 1)
  let fallback := StringTransducers.rewriteBits dummy [] (fun _ => [])
  have hFallback : PolyTimeComputable fallback := StringTransducers.rewriteBits_polytime ..
  have hId : PolyTimeComputable (id : Str → Str) := by
    have hh : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact hh ▸ StringTransducers.rewriteBits_polytime ..
  let choice : Fin 2 → Str → Str := ![fallback,id]
  have hChoice (j : Fin 2) : PolyTimeComputable (choice j) := by
    fin_cases j
    · exact hFallback
    · exact hId
  obtain ⟨emit,hEmit,hEmitVal⟩ := finiteProgramChoice_polytime choice hChoice
  let which := cmp ∘ selfDelim ∘ length
  have hWhich : PolyTimeComputable which := hCmp.comp (StringTransducers.selfDelim_polytime.comp hLength)
  refine ⟨fun w => emit (tup [which w,w]),hEmit.comp (hWhich.tup2 hId),?_⟩
  intro w
  have hw : which w = unary (if w.length < 36 then 0 else 1) := by
    change cmp (selfDelim (length w)) = _
    rw [hUnary,show selfDelim (unary w.length) = input (![w.length] : Fin 1 → ℕ) by simp [input,tup],hValue]
    rfl
  change emit (tup [which w,w]) = _
  by_cases h : 36 ≤ w.length
  · rw [if_pos h,hw,if_neg (not_lt.mpr h),show unary 1 = unary (1 : Fin 2).val from rfl,hEmitVal 1]
    rfl
  · rw [if_neg h,hw,if_pos (Nat.lt_of_not_ge h),show unary 0 = unary (0 : Fin 2).val from rfl,hEmitVal 0]
    simp [choice,fallback,StringTransducers.rewriteBits]

/-- Install a valid measured setting even on inactive tests. Preparing
attempts put the actual forced axes and clipped decoded label in the
thirty-six physical payload bits. -/
def independentMarkedStaticDiagnosisSetting (S : QFHEScheme) (κ L bits C₀ d i : ℕ)
    (modes : List RSPComputationMode) (original : Str) (aux : RSPMarkedTape modes.length)
    (fresh : Qubits (tagSampleBits bits)) (reference : Question 9) (code raw : Str) : DefectSetting :=
  let coins := fun j => rspAttemptCoinsAt S κ L bits j original
  let A := rspIndexedRequest C₀ d modes coins i
  let policy := aux.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i)
  let axes := sampleRSPTagAxes bits fresh
  let sk := (S.gen κ L (List.ofFn (coins i).keygen)).1
  let label := decodeFirstReply S sk code (independentMarkedFirstPacket A reference policy axes (coins i)) raw
  match A with
  | .test _ => (fun _ => Z,fun _ => false)
  | .prepare W => (independentMarkedAxes (markedPreparationChoice policy) W axes,markedDefectLabels label)

theorem independentMarkedStaticDiagnosis_payloadMachine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (original : Fin size ↪ Fin width)
        (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (marks : Fin modes.length ↪ Fin width)
        (families : Fin modes.length × Fin 121 ↪ Fin width) (fresh : Fin (tagSampleBits bits) ↪ Fin width)
        (code : Str) (raw : Template width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → (∀ j, x (marks j) = aux.marks j) →
        (∀ j l, x (families (j,l)) = decide (sourceDefectFamilyIndex (aux.families j) = l)) →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ original))
        let A := rspIndexedRequest C₀ d modes coins i
        let policy := aux.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i)
        let axes := sampleRSPTagAxes bits (x ∘ fresh)
        let sk := (S.gen κ L (List.ofFn (coins i).keygen)).1
        let label := decodeFirstReply S sk code (independentMarkedFirstPacket A reference policy axes (coins i)) (instantiate x raw)
        let setting : DefectSetting := match A with
          | .test _ => (fun _ => Z,fun _ => false)
          | .prepare W => (independentMarkedAxes (markedPreparationChoice policy) W axes,markedDefectLabels label)
        f (instantiate x (independentMarkedStaticDiagnosisFields original C₀ d κ L bits i modes marks families fresh code raw)) =
          markedDefectPayload setting := by
  obtain ⟨f,M,hM⟩ := independentMarkedStaticDiagnosis_machine hS reference
  let dummy : DefectSetting := (fun _ => Z,fun _ => false)
  obtain ⟨complete,hComplete,hValue⟩ := completeMarkedDiagnosis_polytime (markedDefectPayload dummy)
  obtain ⟨combined⟩ := hComplete.comp (show PolyTimeComputable f from ⟨M⟩)
  refine ⟨complete ∘ f,combined,?_⟩
  intro size width original C₀ d κ L bits i modes marks families fresh code raw x aux hC hd hK hMark hFamily
    coins A policy axes sk label setting
  let word := instantiate x (independentMarkedStaticDiagnosisFields original C₀ d κ L bits i modes marks families fresh code raw)
  let payload (A : RSPAttemptRequest) (label : Str) := independentMarkedDiagnosticAxes A policy axes ++ markedDefectLabelCode label
  have hRaw : f word = payload A label :=
    hM original C₀ d κ L bits i modes marks families fresh code raw x aux hC hd hK hMark hFamily
  have he (request : RSPAttemptRequest) (value : Str) :
      complete (payload request value) = markedDefectPayload (match request with
        | .test _ => dummy
        | .prepare W => (independentMarkedAxes (markedPreparationChoice policy) W axes,markedDefectLabels value)) := by
    cases request with
    | test t =>
      rw [hValue]
      have hLen : (payload (.test t) value).length = 9 := by
        simp only [payload,independentMarkedDiagnosticAxes,List.nil_append,markedDefectLabelCode,List.length_ofFn]
      rw [hLen,if_neg (by decide : ¬36 ≤ 9)]
    | prepare W =>
      rw [hValue]
      have hLen : (payload (.prepare W) value).length = 36 := by
        simp only [payload,independentMarkedDiagnosticAxes,markedDefectAxesCode,markedDefectLabelCode,
          List.length_append,List.length_ofFn]
      rw [hLen,if_pos le_rfl]
      rfl
  exact (congrArg complete hRaw).trans (he A label)

/-- The executable payload uses the literal decoded diagnosis of each
fixed raw history. -/
theorem independentMarkedStaticDiagnosis_settingMachine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (original : Fin size ↪ Fin width)
        (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (marks : Fin modes.length ↪ Fin width)
        (families : Fin modes.length × Fin 121 ↪ Fin width) (fresh : Fin (tagSampleBits bits) ↪ Fin width)
        (code : Str) (raw : Template width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → (∀ j, x (marks j) = aux.marks j) →
        (∀ j l, x (families (j,l)) = decide (sourceDefectFamilyIndex (aux.families j) = l)) →
        f (instantiate x (independentMarkedStaticDiagnosisFields original C₀ d κ L bits i modes marks families fresh code raw)) =
          markedDefectPayload (independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes
            (List.ofFn (x ∘ original)) aux (x ∘ fresh) reference code (instantiate x raw)) :=
  independentMarkedStaticDiagnosis_payloadMachine hS reference

end QSampVerif.HNTest
