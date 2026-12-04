import Theorems.Lem_QSampVerif_NativeSourceFixedAttemptCircuit
import Theorems.Lem_QSampVerif_RSPVoteRuntime
import Theorems.Lem_QSampVerif_RSPMarkedRecordPorts

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing UnaryTupleArithmetic NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The nonchallenged test program takes its own fixed advice and two
coherent original raw reports. The other attempts' encryption seeds
are immaterial to its decoded vote. -/
def nativeSourceFixedVoteTemplate {tape : ℕ} (sample secret code packet : Str) (first second : Template tape) : Template tape :=
  tuple [literal sample,literal secret,literal code,literal packet,first,second]

/-- Compile the original decoder and test vote on the exact protected
raw report addresses after both original prover responses. -/
theorem nativeSourceFixedVoteTemplate_machine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {tape κ L bits : ℕ} (coins : RSPAttemptCoins S κ L bits) (code : Str)
        (u v : Template tape) (a : Qubits tape),
        let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
        let secret := (S.gen κ L (List.ofFn coins.keygen)).1
        let message := rspAttemptFirstPacket (.test trial) coins
        let w := nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v
        f (instantiate a w) =
          [trial.acceptsReport
            (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate a u)) (instantiate a v)] := by
  obtain ⟨decode,hDecode,hDec⟩ := decodeFirstReply_polytime hS
  obtain ⟨vote,hVote,hCheck⟩ := rspTestAcceptsReport_polytime
  choose get hGet hField using (fun j : Fin 6 => tupField_polytime j)
  let decryptArgs (w : Str) := tup [get 1 w,get 2 w,get 3 w,get 4 w]
  have hArgs : PolyTimeComputable decryptArgs := by
    apply tuple_polytime [get 1,get 2,get 3,get 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact hGet _
  let call (w : Str) := tup [get 0 w,decode (decryptArgs w),get 5 w]
  have hCall : PolyTimeComputable call := by
    apply tuple_polytime [get 0,decode ∘ decryptArgs,get 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hGet 0
    · exact hDecode.comp hArgs
    · exact hGet 5
  let f := vote ∘ call
  obtain ⟨M⟩ := hVote.comp hCall
  refine ⟨f,M,?_⟩
  intro tape κ L bits coins code u v a trial secret message w
  let values : Fin 6 → Str := ![List.ofFn coins.test,secret,code,message,instantiate a u,instantiate a v]
  have hInput (j : Fin 6) : get j (instantiate a w) = values j := by
    simp only [w,nativeSourceFixedVoteTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal]
    exact hField j values
  have hDecOut : decode (decryptArgs (instantiate a w)) =
      rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate a u) := by
    unfold decryptArgs
    simp only [hInput]
    let ek := (S.gen κ L (List.ofFn coins.keygen)).2
    let ct := S.enc κ secret (trial.first.fixedCode (Question.frameWidth 9)) (List.ofFn coins.encrypt)
    change decode (tup [secret,code,tup [ek,ct],instantiate a u]) = _
    exact hDec secret code ek ct (instantiate a u)
  simp only [f,Function.comp_apply,call,hInput,hDecOut]
  exact hCheck (bits+120) coins.test _ _

/-- A single protected vote stage preserves all earlier record cells
and the exact unnormalized live state on each copied raw pair. The
resulting decision bit is the original decoded test verdict. -/
theorem nativeSourceTapeFixedVote_run {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (hFit : 1 ≤ cap)
    (w : Template width) (a : Qubits tape) (ψ : QState n) (vote : Bool)
    (hBlank : ∀ j, a (L.work j) = false)
    (hVote : f (instantiate (a ∘ L.source) w) = [vote])
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    ∃ b : Qubits tape, b (markedProgramRecordPorts M L hFit 0) = vote ∧
      (∀ j, j ∉ Set.range L.work → b j = a j) ∧
      runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)) (withPacket ψ a) =
        withPacket ψ b := by
  let word := instantiate (a ∘ L.source) w
  let chosen : Qubits 1 := fun _ => vote
  obtain ⟨z,hz⟩ := markedProgramRecord_basis_family M L hFit w word chosen (List.length_map _) hTime hCap
    (hVote.trans (show List.ofFn chosen = [vote] by simp [chosen]).symm)
  let b := Steane.replaceBits L.work a z
  obtain ⟨hRun,hRecord,hKeep⟩ := hz a hBlank rfl
  exact ⟨b,congrFun hRecord 0,hKeep,withPacket_compute _ a b hRun ψ⟩

end QSampVerif.HNTest.NativeLabel
