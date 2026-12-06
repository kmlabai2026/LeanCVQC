import Theorems.Lem_QSampVerif_NativePacketLiteralRecordedPath
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500
set_option cleanup.letToHave false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- At every existing row the literal raw decoder and the exact
finite native path table read the same full outcome. -/
theorem nativePacketLiteralRaw_eq_proverPathArray (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (initial : Transcript) (a : Path P start h) (i : Fin h) :
    nativePacketLiteralRaw P start (adaptiveRecords P next start h a initial) i.val =
      nativePacketProverPathArray P start h a i := by
  let rows := adaptiveRecords P next start h a initial
  have hAt : i.val < rows.length := (adaptiveRecords_length P next start h a initial).symm ▸ i.isLt
  let row := rows[i.val]
  have hRecord : rows[i.val]? = some row := List.getElem?_eq_getElem hAt
  have hReplies := congrArg (fun t : List Str => t[i.val]?)
    (nativePacketProverPathArray_replies P start h a next initial)
  change (rows.map (fun r => r.2.2))[i.val]? =
    (List.ofFn (fun j => List.ofFn (nativePacketProverPathArray P start h a j)))[i.val]? at hReplies
  have hSize : i.val < (List.ofFn (fun j => List.ofFn (nativePacketProverPathArray P start h a j))).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getElem?_map,hRecord,Option.map_some,List.getElem?_eq_getElem hSize,List.getElem_ofFn,Fin.eta] at hReplies
  exact List.ofFn_injective ((nativePacketLiteralRaw_at P next start h initial a i.val row hRecord).trans
    (Option.some.inj hReplies))

/-- At clocks beyond the chosen original path all raw rows are empty
value extensions and carry no extra recorded values. -/
theorem nativePacketLiteralRaw_eq_zero_of_ge (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (initial : Transcript) (a : Path P start h) (k : ℕ) (hk : h ≤ k) :
    nativePacketLiteralRaw P start (adaptiveRecords P next start h a initial) k = fun _ => false := by
  funext j
  unfold nativePacketLiteralRaw
  rw [List.getElem?_eq_none (by rwa [adaptiveRecords_length])]
  rfl

/-- A table containing the original complete outcomes determines the
same original transcript, including every actual verifier message. -/
theorem nativePacketTranscriptFromRows_eq_actual (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (initial : Transcript) (a : Path P start h)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (hRaw : ∀ i : Fin h, raw i.val = nativePacketProverPathArray P start h a i) :
    nativePacketTranscriptFromRows (fun k => nativePacketProverStep P (start+k)) next initial raw h =
      adaptiveResourceHistory P next start h a initial := by
  unfold adaptiveResourceHistory
  rw [nativePacketTranscriptFromRows_foldl,← adaptiveRecords_replies_foldl,
    nativePacketProverPathArray_replies]
  apply congrArg (fun rows : List Str => rows.foldl (fun tr r => tr++[(next tr,r)]) initial)
  apply congrArg List.ofFn
  funext i
  rw [hRaw i]

end QSampVerif.NativeFixedTranscript
