import Theorems.Lem_QSampVerif_RSPIndependentMarkedPacket
import Theorems.Lem_QSampVerif_RSPNativeMarkedMessageProgram

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeTapeTemplate

def independentMarkedRuntimeInput (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape,rspMarkedPolicyWord prior d marked family,List.ofFn fresh]

/-- The same selected-control word drives both the encrypted public
request and the private axes used after the original first response. -/
theorem independentMarkedRuntimeRecord_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let policy := sourceSubstitution prior d marked family
        let a := sampleRSPTagAxes bits fresh
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        f (independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh) =
          tup [tup [sk,independentMarkedFirstPacket A reference policy a seed],
            A.secondMessage,independentMarkedDiagnosticAxes A policy a] := by
  obtain ⟨compile,hCompile,he⟩ := independentMarkedIndexedPacket_polytime hS reference
  obtain ⟨policy,hPolicy,hp⟩ := rspMarkedPolicyFunction_polytime (fun s => unary (markedPreparationChoice s).val)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [field 0 w,policy (field 1 w),field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,policy ∘ field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hPolicy.comp (hField 1)
    · exact hField 2
  refine ⟨compile ∘ args,hCompile.comp hArgs,?_⟩
  intro C₀ d κ L bits i prior modes tape marked family fresh hC hd hK
  let original := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let w := independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh
  let selected := sourceSubstitution prior d marked family
  have hRead (j : Fin 3) : field j w =
      (![original,rspMarkedPolicyWord prior d marked family,List.ofFn fresh] : Fin 3 → Str) j :=
    hF j ![original,rspMarkedPolicyWord prior d marked family,List.ofFn fresh]
  have hArgsVal : args w = independentMarkedIndexedInput C₀ d κ L bits i modes tape selected fresh := by
    simp only [args,hRead]
    change tup [original,policy (rspMarkedPolicyWord prior d marked family),List.ofFn fresh] = _
    rw [hp]
    rfl
  change compile (args w) = _
  rw [hArgsVal]
  exact he C₀ d κ L bits i modes tape selected fresh hC hd hK

def independentMarkedRuntimeMessage {S : QFHEScheme} (κ L bits C₀ d round prior : ℕ) (modes : List RSPComputationMode)
    (tape : Str) (reference : Question 9) (marked : Bool) (family : Option SourceDefectFamily)
    (fresh : Qubits (tagSampleBits bits)) : Str :=
  let i := round / 2
  let seed := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  if round % 2 = 0 then independentMarkedFirstPacket A reference (sourceSubstitution prior d marked family)
    (sampleRSPTagAxes bits fresh) seed else A.secondMessage

/-- The outgoing message splits off the opaque ciphertext envelope.
Neither the diagnosis axes nor the secret key is supplied to the prover. -/
theorem independentMarkedRuntimeMessage_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (tup [unary (round % 2),independentMarkedRuntimeInput C₀ d κ L bits (round / 2) prior modes tape marked family fresh]) =
          independentMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes tape reference marked family fresh := by
  obtain ⟨pack,hPack,hp⟩ := independentMarkedRuntimeRecord_polytime hS reference
  choose field hField hRead using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨pub,hPub,hP⟩ := tupField_polytime (1 : Fin 2)
  let first := pub ∘ field 0 ∘ pack
  let second := field 1 ∘ pack
  let word : Fin 2 → Str → Str := ![first,second]
  have hWord (j : Fin 2) : PolyTimeComputable (word j) := by
    fin_cases j
    · exact hPub.comp ((hField 0).comp hPack)
    · exact (hField 1).comp hPack
  obtain ⟨f,hf,h⟩ := finiteProgramChoice_polytime word hWord
  refine ⟨f,hf,?_⟩
  intro C₀ d κ L bits round prior modes tape marked family fresh hC hd hK
  let i := round / 2
  let w := independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh
  let j : Fin 2 := ⟨round % 2,Nat.mod_lt _ (by decide)⟩
  let A := rspIndexedRequest C₀ d modes (fun k => rspAttemptCoinsAt S κ L bits k tape) i
  let r := rspAttemptCoinsAt S κ L bits i tape
  let a := sampleRSPTagAxes bits fresh
  let policy := sourceSubstitution prior d marked family
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  let msg := independentMarkedFirstPacket A reference policy a r
  let axes := independentMarkedDiagnosticAxes A policy a
  have hPackEq : pack w = tup [tup [sk,msg],A.secondMessage,axes] :=
    hp C₀ d κ L bits i prior modes tape marked family fresh hC hd hK
  change f (tup [unary j.val,w]) = _
  rw [h]
  by_cases hEven : round % 2 = 0
  · have hj : j = 0 := Fin.ext hEven
    rw [hj]
    change pub (field 0 (pack w)) = _
    rw [hPackEq,show field 0 (tup [tup [sk,msg],A.secondMessage,axes]) = tup [sk,msg] from hRead 0 ![_,_,_],
      show pub (tup [sk,msg]) = msg from hP ![_,_]]
    simp only [independentMarkedRuntimeMessage,hEven,if_true]
    rfl
  · have hj : j = 1 := Fin.ext (show round % 2 = 1 by omega)
    rw [hj]
    change field 1 (pack w) = _
    rw [hPackEq,show field 1 (tup [tup [sk,msg],A.secondMessage,axes]) = A.secondMessage from hRead 1 ![_,_,_]]
    simp only [independentMarkedRuntimeMessage,hEven,if_false]
    rfl

/-- The extra field is wired as a separate bank. The original runtime
packet and marked policy still use their original source coordinates. -/
def independentMarkedRuntimeTemplate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) : Template width :=
  let original := (rspIndexedRequestTemplate size C₀ d κ L bits (round / 2) modes).map (Sum.map id tape)
  let policy := [Sum.inr budget,Sum.inr mark] ++ List.ofFn (fun i => Sum.inr (family i))
  tuple [literal (unary (round % 2)),tuple [original,policy,List.ofFn (Sum.inr ∘ fresh)]]

theorem independentMarkedRuntimeTemplate_instantiate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width) (C₀ d κ L bits round prior : ℕ)
    (modes : List RSPComputationMode) (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width)
    (f : Option SourceDefectFamily) (hBudget : x budget = decide (prior < d))
    (hFamily : ∀ i, x (family i) = decide (sourceDefectFamilyIndex f = i)) :
    instantiate x (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh) =
      tup [unary (round % 2),independentMarkedRuntimeInput C₀ d κ L bits (round / 2) prior modes
        (List.ofFn (x ∘ tape)) (x mark) f (x ∘ fresh)] := by
  have hPlace (w : Template size) : instantiate x (w.map (Sum.map id tape)) = instantiate (x ∘ tape) w := by
    simp only [instantiate,List.map_map]
    apply congrArg (fun f => w.map f)
    funext y
    cases y <;> rfl
  have hFlags : instantiate x
      ([Sum.inr budget,Sum.inr mark] ++ List.ofFn (fun i => Sum.inr (family i))) =
      rspMarkedPolicyWord prior d (x mark) f := by
    simp only [instantiate,List.map_append,List.map_cons,List.map_nil,Sum.elim_inr,hBudget,List.map_ofFn,
      rspMarkedPolicyWord]
    congr 1
    apply congrArg List.ofFn
    exact funext hFamily
  have hFresh : instantiate x (List.ofFn (Sum.inr ∘ fresh)) = List.ofFn (x ∘ fresh) := by
    simp only [instantiate,List.map_ofFn]
    rfl
  simp only [independentMarkedRuntimeTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal,
    hPlace,rspIndexedRequestTemplate_instantiate,hFlags,hFresh,independentMarkedRuntimeInput]

/-- Decode the raw first response with the very same private
key/ciphertext record and copy the diagnosis axes selected when that
ciphertext was generated. -/
theorem independentMarkedRuntimeDiagnosis_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let a := sampleRSPTagAxes bits fresh
        let policy := sourceSubstitution prior d marked family
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        let msg := independentMarkedFirstPacket A reference policy a seed
        f (tup [independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh,code,raw]) =
          independentMarkedDiagnosticAxes A policy a ++ markedDefectLabelCode (decodeFirstReply S sk code msg raw) := by
  obtain ⟨pack,hPack,hp⟩ := independentMarkedRuntimeRecord_polytime hS reference
  obtain ⟨decode,hDecode,hd⟩ := decodeFirstReply_polytime hS
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let record := pack ∘ field 0
  let packet := field 0 ∘ record
  let key := pair 0 ∘ packet
  let opaquePacket := pair 1 ∘ packet
  let axes := field 2 ∘ record
  let args (w : Str) := tup [key w,field 1 w,opaquePacket w,field 2 w]
  have hRecord := hPack.comp (hField 0)
  have hPacket := (hField 0).comp hRecord
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [key,field 1,opaquePacket,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hPair 0).comp hPacket
    · exact hField 1
    · exact (hPair 1).comp hPacket
    · exact hField 2
  refine ⟨fun w => axes w ++ markedDefectLabelCode (decode (args w)),
    ((hField 2).comp hRecord).append (markedDefectLabelCode_polytime.comp (hDecode.comp hArgs)),?_⟩
  intro C₀ d κ L bits i prior modes tape code raw marked family fresh hC hp₀ hK
  let seed := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let a := sampleRSPTagAxes bits fresh
  let policy := sourceSubstitution prior d marked family
  let keys := S.gen κ L (List.ofFn seed.keygen)
  let cipher := S.enc κ keys.1
    ((independentMarkedFirstQuestion A reference policy a).fixedCode (Question.frameWidth 9)) (List.ofFn seed.encrypt)
  let msg := tup [keys.2,cipher]
  let z := independentMarkedDiagnosticAxes A policy a
  let input := independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh
  let w := tup [input,code,raw]
  have hRead (j : Fin 3) : field j w = (![input,code,raw] : Fin 3 → Str) j := hF j ![input,code,raw]
  have hRec : record w = tup [tup [keys.1,msg],A.secondMessage,z] := by
    change pack (field 0 w) = _
    rw [show field 0 w = input from hRead 0]
    exact hp C₀ d κ L bits i prior modes tape marked family fresh hC hp₀ hK
  have hPkt : packet w = tup [keys.1,msg] := by
    change field 0 (record w) = _
    rw [hRec]
    exact hF 0 ![tup [keys.1,msg],A.secondMessage,z]
  have hAxes : axes w = z := by
    change field 2 (record w) = _
    rw [hRec]
    exact hF 2 ![tup [keys.1,msg],A.secondMessage,z]
  have hKey : key w = keys.1 := by
    change pair 0 (packet w) = _
    rw [hPkt]
    exact hP 0 ![keys.1,msg]
  have hPub : opaquePacket w = msg := by
    change pair 1 (packet w) = _
    rw [hPkt]
    exact hP 1 ![keys.1,msg]
  have hArgsVal : args w = tup [keys.1,code,msg,raw] := by
    simp only [args,hKey,hPub,hRead]
    rfl
  change axes w ++ markedDefectLabelCode (decode (args w)) = z ++ markedDefectLabelCode (decodeFirstReply S keys.1 code msg raw)
  rw [hAxes,hArgsVal]
  exact congrArg (fun t => z ++ markedDefectLabelCode t) (hd keys.1 code keys.2 cipher raw)

/-- A successful kept attempt produces the literal native thirty-six
bit G/B record from its independent inner axes and original raw reply. -/
theorem independentMarkedRuntimeDiagnosis_payload {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits))
        (W : SourceAxisRequest),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        A = .prepare W →
        let a := sampleRSPTagAxes bits fresh
        let policy := sourceSubstitution prior d marked family
        let msg := independentMarkedFirstPacket A reference policy a seed
        let lab := decodeFirstReply S (S.gen κ L (List.ofFn seed.keygen)).1 code msg raw
        f (tup [independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh,code,raw]) =
          markedDefectPayload
            (independentMarkedAxes (markedPreparationChoice policy) W a,markedDefectLabels lab) := by
  obtain ⟨f,hf,h⟩ := independentMarkedRuntimeDiagnosis_polytime hS reference
  refine ⟨f,hf,?_⟩
  intro C₀ d κ L bits i prior modes tape code raw marked family fresh W hC hd hK seed A hA a policy msg lab
  rw [h C₀ d κ L bits i prior modes tape code raw marked family fresh hC hd hK]
  change independentMarkedDiagnosticAxes A policy a ++ markedDefectLabelCode lab = _
  rw [hA]
  rfl

end QSampVerif.HNTest
