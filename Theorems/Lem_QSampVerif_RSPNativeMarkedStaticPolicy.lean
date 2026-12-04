import Theorems.Lem_QSampVerif_RSPNativeMarkedPolicyRecord
import Theorems.Lem_QSampVerif_RSPMarkedQuantumPrefix
import Theorems.Lem_QSampVerif_RSPNativeMarkedStaticTape

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeTapeTemplate Turing

/-- The control formatter uses the original private keep bit. Tests emit
inactive controls even when the next unused retained slot is marked. -/
theorem rspIndexedMarkedPolicyRecord_polytime {S : QFHEScheme} (hS : S.Efficient) (right : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        f (rspIndexedMarkedStaticInput C₀ d κ L bits round modes tape marked) =
          List.ofFn (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins marked (round/2))) := by
  obtain ⟨pack,hPack,hp⟩ := rspIndexedMarkedStaticPacking_polytime hS
  obtain ⟨keep,hKeep,hk⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨policy,hPolicy,hpCode⟩ := markedPolicyRecord_polytime right
  obtain ⟨first,hFirst,hf⟩ := tupField_polytime (0 : Fin 6)
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let clip := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hClip : PolyTimeComputable clip := StringTransducers.rewriteBits_polytime ..
  let picked := field 1 ∘ field 1 ∘ pack
  let pick := clip ∘ keep ∘ field 0 ∘ first
  let no : Str → Str := StringTransducers.rewriteBits (List.ofFn (markedPolicyRecord right .real)) [] (fun _ => [])
  let cases : Fin 2 → Str → Str := ![no,policy]
  have hCases (j : Fin 2) : PolyTimeComputable (cases j) := by
    fin_cases j
    · exact StringTransducers.rewriteBits_polytime ..
    · exact hPolicy
  obtain ⟨emit,hEmit,he⟩ := finiteProgramChoice_polytime cases hCases
  refine ⟨fun w => emit (tup [pick w,picked w]),
    hEmit.comp ((hClip.comp (hKeep.comp ((hField 0).comp hFirst))).tup2 ((hField 1).comp ((hField 1).comp hPack))), ?_⟩
  intro C₀ d κ L bits round modes tape marked hC hd hK coins
  let i := round / 2
  let w := rspIndexedMarkedStaticInput C₀ d κ L bits round modes tape marked
  let request := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let keepInput := tup [rspReplayHeader C₀ modes.length d κ L bits tape,unary i]
  let kept := rspIndexedMarkedKept C₀ modes.length d coins i
  let prior := if kept < modes.length then SourceCounters.tapeCount marked.marks kept else d
  let mark := SourceCounters.nextTapeMark marked.marks kept
  let member := marked.familyAt kept
  let policyWord := rspMarkedPolicyWord prior d mark member
  let retain := rspIndexedChoice C₀ modes.length d coins i
  have hRequest : first w = request :=
    hf ![request,marked.markWord,tup marked.familyWords,unary modes.length,unary d,unary (round % 2)]
  have hKeepInput : field 0 request = keepInput :=
    hRead 0 ![keepInput,rspModeWord modes]
  have hPacked : pack w = tup [unary (round%2),tup [request,policyWord]] :=
    hp C₀ d κ L bits round modes tape marked hC hd hK
  have hPicked : picked w = policyWord := by
    change field 1 (field 1 (pack w)) = _
    rw [hPacked,show field 1 (tup [unary (round%2),tup [request,policyWord]]) = _ from hRead 1 ![_,_]]
    exact hRead 1 ![request,policyWord]
  have hPick : pick w = unary retain.toNat := by
    change clip (keep (field 0 (first w))) = _
    rw [hRequest,hKeepInput]
    have hk' : keep keepInput = [retain] := hk C₀ modes.length d κ L bits i tape hC hd hK
    rw [hk']
    cases retain <;> rfl
  have hSub : sourceSubstitution prior d mark member = marked.substitution d kept :=
    marked.substitution_eq_static d kept
  change emit (tup [pick w,picked w]) = _
  rw [hPick,hPicked]
  change emit (tup [unary retain.toNat,policyWord]) =
    List.ofFn (markedPolicyRecord right (if retain then marked.substitution d kept else .real))
  cases retain
  · rw [show unary false.toNat = unary (0 : Fin 2).val from rfl,he 0]
    simp [cases,no,StringTransducers.rewriteBits]
  · rw [show unary true.toNat = unary (1 : Fin 2).val from rfl,he 1]
    change policy policyWord = List.ofFn (markedPolicyRecord right (marked.substitution d kept))
    exact (hpCode prior d mark member).trans (congrArg (List.ofFn ∘ markedPolicyRecord right) hSub)

/-- The executable controller reads the same original seed and sampled
mark and family records as the physical marked message prepass. -/
theorem rspIndexedMarkedPolicyRecord_machine {S : QFHEScheme} (hS : S.Efficient) (right : Bool) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode)
        (A : NativeMarkedTapeLayout size modes.length width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        (∀ j, x (A.mark j) = aux.marks j) →
        (∀ j l, x (A.family j l) = decide (sourceDefectFamilyIndex (aux.families j) = l)) →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ A.original))
        f (instantiate x (rspMarkedStaticTemplate C₀ d κ L bits (2*i) modes A)) =
          List.ofFn (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins aux i)) := by
  obtain ⟨f,⟨M⟩,hM⟩ := rspIndexedMarkedPolicyRecord_polytime hS right
  refine ⟨f,M,?_⟩
  intro size width C₀ d κ L bits i modes A x aux hC hd hK hMark hFamily coins
  rw [rspMarkedStaticTemplate_instantiate C₀ d κ L bits (2*i) modes A x aux hMark hFamily]
  simpa only [Nat.mul_div_cancel_left i (by decide : 0 < 2)] using
    hM C₀ d κ L bits (2*i) modes (List.ofFn (x ∘ A.original)) aux hC hd hK

end QSampVerif.HNTest.NativeLabel
