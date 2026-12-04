import Theorems.Lem_QSampVerif_NativeSourceTapeFixedDiagnosis
import Theorems.Lem_QSampVerif_FiniteStackAlphabet
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original vote formatter uses a single finite-alphabet machine
for every choice of source advice and protected reply addresses. -/
theorem nativeSourceFixedVote_finiteMachine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ (f : Str → Str) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
      (_ : ∀ j, Fintype (M.tm.Γ j)),
      ∀ {tape κ L bits : ℕ} (coins : RSPAttemptCoins S κ L bits) (code : Str)
          (u v : Template tape) (a : Qubits tape),
        let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
        let secret := (S.gen κ L (List.ofFn coins.keygen)).1
        let message := rspAttemptFirstPacket (.test trial) coins
        f (instantiate a (nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v)) =
          [trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate a u))
            (instantiate a v)] := by
  obtain ⟨f,M,hM⟩ := nativeSourceFixedVoteTemplate_machine hS
  exact ⟨f,FiniteStackAlphabet.normalize M,FiniteStackAlphabet.normalizeAlphabet M,hM⟩

/-- The original label and phase formatter uses a single finite
alphabet for the actual decoder, including forced-axis settings. -/
theorem nativeSourceFixedDiagnosis_finiteMachine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ (f : Str → Str) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
      (_ : ∀ j, Fintype (M.tm.Γ j)),
      ∀ {tape κ L bits : ℕ} (axes : SourceAxisRequest) (coins : RSPAttemptCoins S κ L bits)
          (code : Str) (raw : Template tape) (a : Qubits tape),
        let secret := (S.gen κ L (List.ofFn coins.keygen)).1
        let message := rspAttemptFirstPacket (.prepare axes) coins
        f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code message raw)) =
          markedDefectPayload (axes,markedDefectLabels
            (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (instantiate a raw))) := by
  obtain ⟨f,M,hM⟩ := nativeSourceFixedDiagnosisTemplate_machine hS
  exact ⟨f,FiniteStackAlphabet.normalize M,FiniteStackAlphabet.normalizeAlphabet M,hM⟩

private theorem nativeSourceTemplate_pad_length {n : ℕ} (w : Template n) :
    (pad w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [pad,List.flatMap_cons,List.length_cons,List.cons_append]
    change (pad w).length+1+1 = 2*(w.length+1)
    rw [ih]
    omega

private theorem nativeSourceTemplate_tuple_cons {n : ℕ} (x : Template n) (xs : List (Template n)) :
    (tuple (x::xs)).length = 2*x.length+1+(tuple xs).length := by
  change ((pad x++[Sum.inl false])++tuple xs).length = _
  rw [List.length_append,List.length_append,nativeSourceTemplate_pad_length]
  rfl

/-- Each original test input consists of its fixed private advice and
the two literal raw response rows. -/
theorem nativeSourceVoteTemplate_length {n : ℕ} (sample secret code packet : Str)
    (first second : Template n) :
    (nativeSourceFixedVoteTemplate sample secret code packet first second).length =
      2*(sample.length+secret.length+code.length+packet.length+first.length+second.length)+6 := by
  unfold nativeSourceFixedVoteTemplate
  simp only [nativeSourceTemplate_tuple_cons,literal,List.length_map]
  change 2*sample.length+1+(2*secret.length+1+(2*code.length+1+(2*packet.length+1+
    (2*first.length+1+(2*second.length+1+0))))) = _
  omega

/-- The fixed diagnosis input includes its exact chosen axes and its
literal raw first response. -/
theorem nativeSourceDiagnosisTemplate_length {n : ℕ} (axes : SourceAxisRequest)
    (secret code packet : Str) (raw : Template n) :
    (nativeSourceFixedDiagnosisTemplate axes secret code packet raw).length =
      2*((markedDefectAxesCode axes).length+secret.length+code.length+packet.length+raw.length)+5 := by
  unfold nativeSourceFixedDiagnosisTemplate
  simp only [nativeSourceTemplate_tuple_cons,literal,List.length_map]
  change 2*(markedDefectAxesCode axes).length+1+(2*secret.length+1+(2*code.length+1+(2*packet.length+1+
    (2*raw.length+1+0)))) = _
  omega

/-- A common bound on fixed-input templates suffices for all compiled
source attempts. The workspace covers the original vote and diagnosis
outputs, every incoming input cell, and all reachable pushed cells. -/
def nativeSourceFormatterCapacity {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (inputBound : ℕ) : ℕ :=
  36 + inputBound + M.time.eval inputBound * pushMax M.tm.m

theorem nativeSourceFormatterCapacity_guard {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    {n inputBound : ℕ} (w : Template n) (hW : w.length ≤ inputBound) :
    let t := M.time.eval inputBound
    let cap := nativeSourceFormatterCapacity M inputBound
    M.time.eval w.length ≤ t ∧ w.length + t * pushMax M.tm.m ≤ cap ∧ 36 ≤ cap := by
  dsimp only [nativeSourceFormatterCapacity]
  exact ⟨evalNat_monotone _ hW,by omega,by omega⟩

/-- The native formatter capacity is polynomial in the shared bound
on original fixed advice and raw report width. -/
theorem nativeSourceFormatterCapacity_polynomial {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) :
    ∃ p : Polynomial ℕ, ∀ N, nativeSourceFormatterCapacity M N = p.eval N := by
  refine ⟨36+Polynomial.X+M.time*Polynomial.C (pushMax M.tm.m),?_⟩
  intro N
  simp [nativeSourceFormatterCapacity]

end QSampVerif.HNTest.NativeLabel
