import Theorems.Lem_QSampVerif_NativePacketPauliPathHistory
import Theorems.Lem_QSampVerif_NativePacketCompletePaths

set_option autoImplicit false
set_option maxHeartbeats 5850000
set_option maxRecDepth 9750

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Classical

noncomputable section

private def emptyNativeStep (n : ℕ) : RoundStep n := ⟨[],[],[]⟩

/-- On the packet clock a missing original prover round has the unique
empty-reply identity instrument. Present rounds retain their full record. -/
def nativePacketNormalizeRecord {n : ℕ} (r : RoundRecord n) : RoundRecord n :=
  match r.1 with
  | some _ => r
  | none => (some (emptyNativeStep n),r.2.1,[])

theorem nativePacketNormalizeRecord_replay {n : ℕ} (ψ : QState n) (r : RoundRecord n) :
    replayRecord ψ (nativePacketNormalizeRecord r) = replayRecord ψ r := by
  obtain ⟨s,msg,raw⟩ := r
  cases s with
  | some s => rfl
  | none =>
    funext a
    simp only [nativePacketNormalizeRecord,replayRecord,rawResponse,emptyNativeStep,List.map_nil,if_true,
      QAlgorithms.Complexity.runLayered,List.foldl_nil,loadX,xmask,List.length_nil,List.finRange_zero,List.any_nil,
      Bool.xor_false]

theorem nativePacketNormalizeRecords_replay {n : ℕ} (ψ : QState n) (records : List (RoundRecord n)) :
    (records.map nativePacketNormalizeRecord).foldl replayRecord ψ = records.foldl replayRecord ψ := by
  induction records generalizing ψ with
  | nil => rfl
  | cons r tail ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,nativePacketNormalizeRecord_replay,ih]

/-- The complete literal reply extracted from the actual original
clock. The width comes from the prover's whole native step. -/
def nativePacketLiteralRaw (P : Prover) (start : ℕ) (records : List (RoundRecord P.n)) (k : ℕ) :
    Qubits (nativePacketProverStep P (start+k)).outW.length :=
  fun j => ((records[k]?.getD (none,[],[])).2.2).getD j.val false

private theorem ofFn_getD_of_length {w : ℕ} (raw : Str) (h : raw.length = w) :
    List.ofFn (fun j : Fin w => raw.getD j.val false) = raw := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using h.symm
  · intro j hj hj'
    rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hj']

theorem nativePacketLiteralRaw_at (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (initial : Transcript) (a : Path P start h) (k : ℕ) (r : RoundRecord P.n)
    (hr : (adaptiveRecords P next start h a initial)[k]? = some r) :
    List.ofFn (nativePacketLiteralRaw P start (adaptiveRecords P next start h a initial) k) = r.2.2 := by
  obtain ⟨hStep,_,hWidth⟩ := adaptiveRecords_at P next start h a initial k r hr
  have hS : nativePacketProverStep P (start+k) = r.1.getD (emptyNativeStep P.n) := by
    rw [hStep]
    rfl
  have hSize : r.2.2.length = (nativePacketProverStep P (start+k)).outW.length := by
    rw [hS,hWidth]
    cases r.1 <;> rfl
  unfold nativePacketLiteralRaw
  simp only [hr,Option.getD_some]
  exact ofFn_getD_of_length r.2.2 hSize

/-- Even if the prover runs out of native steps, the dimensionally
typed packet path replays the exact original quantum branch. -/
theorem NativePacketReadPath.records_eq_normalized_adaptive {m : ℕ → ℕ}
    (P : Prover) (next : Transcript → Str) (start h : ℕ) (initial : Transcript) (a : Path P start h)
    (R : NativePacketReadPath P.n m)
    (hStep : R.step = fun k => nativePacketProverStep P (start+k))
    (hRaw : ∀ k < h, List.ofFn (R.raw k) = List.ofFn (nativePacketLiteralRaw P start (adaptiveRecords P next start h a initial) k))
    (hMessage : ∀ k < h, R.msg k = next ((initial ++ (adaptiveRecords P next start h a initial).map Prod.snd).take (initial.length+k))) :
    R.records 0 h = (adaptiveRecords P next start h a initial).map nativePacketNormalizeRecord := by
  let records := adaptiveRecords P next start h a initial
  have hLen : records.length = h := adaptiveRecords_length P next start h a initial
  rw [R.records_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map]
    exact hLen.symm
  · intro k hk hK
    have hK' : k < records.length := by simpa only [List.length_map] using hK
    have hk' : k < h := by simpa only [List.length_ofFn] using hk
    let r := records[k]
    have hr : records[k]? = some r := List.getElem?_eq_getElem hK'
    obtain ⟨hs,hm,hw⟩ := adaptiveRecords_at P next start h a initial k r hr
    have hS : R.step k = r.1.getD (emptyNativeStep P.n) := by
      rw [hStep,hs]
      rfl
    have hR := (hRaw k hk').trans (nativePacketLiteralRaw_at P next start h initial a k r hr)
    have hM := (hMessage k hk').trans hm.symm
    rw [List.getElem_ofFn,List.getElem_map]
    let pack (j : ℕ) : RoundRecord P.n := (some (R.step j),R.msg j,List.ofFn (R.raw j))
    change pack (0+k) = nativePacketNormalizeRecord r
    rw [Nat.zero_add]
    change (some (R.step k),R.msg k,List.ofFn (R.raw k)) = nativePacketNormalizeRecord r
    rw [hM,hR,hS]
    rcases r with ⟨s,msg,raw⟩
    cases s with
    | some s => rfl
    | none =>
      have hEmpty : raw = [] := List.length_eq_zero_iff.mp hw
      rw [hEmpty]
      rfl

end

end QSampVerif.NativeFixedTranscript
