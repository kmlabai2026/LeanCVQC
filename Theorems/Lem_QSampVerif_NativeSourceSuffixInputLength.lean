import Theorems.Lem_QSampVerif_NativeSourcePostBellCallbacks
import Theorems.Lem_QSampVerif_NativeSourceBellTerminalEvent

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate SyntheticSuffixData AdaptiveArena UnaryTupleArithmetic
open scoped Classical

/-- The original clipped Bell report has the same encoded input length
at every physical placement of the immutable header. -/
noncomputable def nativeSourceSuffixInputLength {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str) (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (Q : Prover) (r : ℕ) : ℕ :=
  let data := nativeSourcePostBellData A seed x later K N request
    (fun _ _ => (0 : Fin 1)) (literal (List.replicate (min r cap) false))
  (data.stageInput Q 0).length

private theorem nativeSourceSuffixInputLength_word {S : QFHEScheme} {κ L bits cap tape r : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str) (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (Q : Prover) (label : ℕ → Fin 9 → Fin tape) (bell : Template tape)
    (hBell : instantiate (fun _ => false) bell = List.replicate (min r cap) false) :
    let log := nativeSourceProtectedLog K N request (fun _ _ => false)
    let input := rspProtectedSyntheticRequest x later (A.attemptRow seed) log.retained.reverse
      (A.attemptPadding seed (N-K)) (List.replicate (min r cap) false) []
    ((nativeSourcePostBellData A seed x later K N request label bell).stageInput Q 0).length =
      (tup [unary cap,input]).length := by
  intro log input
  let data := nativeSourcePostBellData A seed x later K N request label bell
  let a : Qubits (recordWidth Q tape) := fun _ => false
  have hRead : instantiate a (data.stageInput Q 0) = tup [unary cap,input] := by
    rw [SyntheticSuffixData.stageInput]
    simp only [instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal,
      instantiate_rspProtectedSyntheticRequestTemplate_word,instantiate_liftSyntheticTemplate,
      data,nativeSourcePostBellData]
    rw [nativeSourceRetainedHeader_instantiate]
    change tup [unary cap,rspProtectedSyntheticRequestWord x later (A.attemptRow seed)
      (tup (log.retained.reverse.map rspProtectedPreparationWord)) (A.attemptPadding seed (N-K))
      (instantiate (fun _ => false) bell) []] = tup [unary cap,input]
    rw [hBell]
    rfl
  exact (List.length_map _).symm.trans (congrArg List.length hRead)

theorem nativeSourceSuffixInputLength_eq {S : QFHEScheme} {κ L bits cap tape r : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str) (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (Q : Prover) (ports : ℕ → Fin 9 → Fin tape) (dst : Fin r ↪ Fin tape) :
    ((nativeSourcePostBellData A seed x later K N request ports (nativeSourceBellRawTemplate dst cap)).stageInput Q 0).length =
      nativeSourceSuffixInputLength A seed x later K N request Q r := by
  let raw := List.replicate (min r cap) false
  have hRaw : instantiate (fun _ => false) (nativeSourceBellRawTemplate dst cap) = raw := by
    unfold nativeSourceBellRawTemplate instantiate
    simp only [List.map_take,List.map_ofFn,Function.comp_def,Sum.elim_inr]
    rw [List.ofFn_const,List.take_replicate]
    exact congrArg (fun m => List.replicate m false) (min_comm cap r)
  exact (nativeSourceSuffixInputLength_word A seed x later K N request Q ports _ hRaw).trans
    (nativeSourceSuffixInputLength_word A seed x later K N request Q (fun _ _ => (0 : Fin 1)) (literal raw)
      (instantiate_literal _ _)).symm

/-- The terminal's immutable input is polynomial in the original
coin width, message cap, later tape, and number of source attempts. -/
theorem nativeSourceSuffixInputLength_le {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str) (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (Q : Prover) (r : ℕ) :
    let row := rspAttemptCoinWidth S κ L bits+cap
    nativeSourceSuffixInputLength A seed x later K N request Q r ≤
      2*cap+4*(x.length+later.length+2*((5^9*2^9)*(4*row+5))+1+163*K+(4*row+5)*N+cap)+14 := by
  intro row
  let log := nativeSourceProtectedLog K N request (fun _ _ => false)
  let padding := A.attemptPadding seed (N-K)
  let raw := List.replicate (min r cap) false
  let word := rspProtectedSyntheticRequest x later (A.attemptRow seed) log.retained.reverse padding raw []
  have hRow (axes : SourceAxisRequest) (label : Qubits 9) :
      (A.attemptRow seed axes label).1.length+(A.attemptRow seed axes label).2.length ≤ row := by
    unfold RSPPreparedSourceAdvice.attemptRow row
    simp only [RSPAttemptCoins.rawWord_length]
    exact Nat.add_le_add_left (A.bounded axes label) _
  have hPad : ∀ z ∈ padding, z.1.length+z.2.length ≤ row := by
    intro z hz
    unfold padding RSPPreparedSourceAdvice.attemptPadding at hz
    rw [List.eq_of_mem_replicate hz]
    exact hRow _ _
  have hSize := rspProtectedSyntheticRequest_length_le x later (A.attemptRow seed)
    log.retained.reverse padding raw [] row hRow hPad
  have hKept : log.retained.reverse.length ≤ K := by
    simp only [log,nativeSourceProtectedLog,List.reverse_reverse,List.length_map,rspKeptIndices_count]
    exact Nat.min_le_left _ _
  have hCount : padding.length ≤ N := by
    simp only [padding,RSPPreparedSourceAdvice.attemptPadding,List.length_replicate,Nat.sub_le]
  have hKeepCost := Nat.mul_le_mul_left 163 hKept
  have hPadCost := Nat.mul_le_mul_left (4*row+5) hCount
  have hRaw : raw.length ≤ cap := by simp only [raw,List.length_replicate,Nat.min_le_right]
  have hWord : word.length ≤
      2*(x.length+later.length+2*((5^9*2^9)*(4*row+5))+1+163*K+(4*row+5)*N+cap)+6 := by
    change word.length ≤ _ at hSize
    simp only [List.length_nil,Nat.add_zero] at hSize
    omega
  have hInput : nativeSourceSuffixInputLength A seed x later K N request Q r = (tup [unary cap,word]).length :=
    nativeSourceSuffixInputLength_word A seed x later K N request Q (fun _ _ => (0 : Fin 1)) (literal raw)
      (instantiate_literal _ _)
  rw [hInput]
  simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length,
    unary,List.length_replicate]
  omega

end QSampVerif.HNTest.NativeLabel
