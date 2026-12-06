import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterReplayKeys
import Theorems.Lem_QSampVerif_NativePacketOriginalPathRows
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterAdaptiveRows

set_option autoImplicit false
set_option maxRecDepth 9900
set_option maxHeartbeats 2850000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev width (jobs : List PreparationTreeKind) (v d k : ℕ) := fourOriginalRosterWidth d (originalRosterWidth jobs v) k

/-- The complete literal path and the actual clipped projection for the
original Four window of an arbitrary prover, including missing rounds. -/
noncomputable def originalRosterReadPath {jobs : List PreparationTreeKind} {v d : ℕ}
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (initial : Transcript)
    (a : Path P start (Cuts jobs d)) (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j))) :
    NativePacketReadPath P.n (fun k => 3*width jobs v d k) :=
  let step k := nativePacketProverStep P (start+k)
  let records := adaptiveRecords P next start (Cuts jobs d) a initial
  let raw := nativePacketLiteralRaw P start records
  let ready (k : ℕ) := decide (3*width jobs v d k ≤ ((List.ofFn (raw k)).take cap).length)
  ⟨step,fun k => next (nativePacketTranscriptFromRows step next initial raw k),raw,
    fun k b => originalRosterReplyWord (width jobs v d k) ((List.ofFn b).take cap),fourOriginalRosterAccept V ready⟩

variable {v d bits base ambient sourceRounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    {front Vfy : ClassicalVerifier}
    (P : Prover) (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The normalized read-path representation retains every original raw
reply and message. Padding a missing step leaves its identity response. -/
theorem originalRosterReadPath_records
    (next : Transcript → Str) (start cap : ℕ) (initial : Transcript) (a : Path P start (Cuts jobs d))
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j))) :
    (originalRosterReadPath P next start cap initial a V).records 0 (Cuts jobs d) =
      (adaptiveRecords P next start (Cuts jobs d) a initial).map nativePacketNormalizeRecord := by
  let N := Cuts jobs d
  let Q := originalRosterReadPath P next start cap initial a V
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P next start N a initial)
  let step k := nativePacketProverStep P (start+k)
  have hTranscript : nativePacketTranscriptFromRows step next initial raw N =
      adaptiveResourceHistory P next start N a initial :=
    nativePacketTranscriptFromRows_eq_actual P next start N initial a raw
      (nativePacketLiteralRaw_eq_proverPathArray P next start N initial a)
  refine NativePacketReadPath.records_eq_normalized_adaptive P next start N initial a Q rfl (fun _ _ => rfl) ?_
  intro k hk
  change next (nativePacketTranscriptFromRows step next initial raw k) =
    next ((adaptiveResourceHistory P next start N a initial).take (initial.length+k))
  rw [← hTranscript,nativePacketTranscriptFromRows_take step next initial raw k N hk.le]

/-- The original packet chart uses exactly the chronological raw rows
that index the full adaptive Four reference. -/
theorem originalRosterReadPath_rawRows
    (next : Transcript → Str) (start cap : ℕ) (initial : Transcript) (a : Path P start (Cuts jobs d))
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j))) :
    let Q := originalRosterReadPath P next start cap initial a V
    Q.raw = fourOriginalRosterRawRow (nativePacketProverPathArray P start (Cuts jobs d) a) := by
  intro Q
  funext k
  change nativePacketLiteralRaw P start (adaptiveRecords P next start (Cuts jobs d) a initial) k =
    if hk : k < Cuts jobs d then nativePacketProverPathArray P start (Cuts jobs d) a ⟨k,hk⟩ else fun _ => false
  by_cases hk : k < Cuts jobs d
  · rw [dif_pos hk]
    exact nativePacketLiteralRaw_eq_proverPathArray P next start (Cuts jobs d) initial a ⟨k,hk⟩
  · rw [dif_neg hk]
    exact nativePacketLiteralRaw_eq_zero_of_ge P next start (Cuts jobs d) initial a k (Nat.le_of_not_gt hk)

/-- On a common public Four policy, the same original raw path gives the
same physical instrument across different private prefixes of equal length. -/
theorem originalRosterReadPath_eq_of_length (left right : Transcript → Str) (start cap : ℕ)
    (past past' : Transcript) (a : Path P start (Cuts jobs d))
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (hLength : past.length = past'.length)
    (hNext : ∀ u w : Transcript, u.length = w.length → left u = right w) :
    originalRosterReadPath P left start cap past a V = originalRosterReadPath P right start cap past' a V := by
  let N := Cuts jobs d
  let step k := nativePacketProverStep P (start+k)
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P left start N a past)
  let raw' := nativePacketLiteralRaw P start (adaptiveRecords P right start N a past')
  have hRaw : raw = raw' := (originalRosterReadPath_rawRows P left start cap past a V).trans
    (originalRosterReadPath_rawRows P right start cap past' a V).symm
  have hMessage : (fun k => left (nativePacketTranscriptFromRows step left past raw k)) =
      fun k => right (nativePacketTranscriptFromRows step right past' raw' k) := by
    funext k
    apply hNext
    rw [nativePacketTranscriptFromRows_length,nativePacketTranscriptFromRows_length,hLength]
  let packet (raw : ∀ k, Qubits (step k).outW.length) (msg : ℕ → Str) :
      NativePacketReadPath P.n (fun k => 3*width jobs v d k) :=
    ⟨step,msg,raw,fun k b => originalRosterReplyWord (width jobs v d k) ((List.ofFn b).take cap),
      fourOriginalRosterAccept V (fun k => decide (3*width jobs v d k ≤ ((List.ofFn (raw k)).take cap).length))⟩
  exact congrArg₂ packet hRaw hMessage

/-- The complete Four read path with the original measured pad tape
passes exactly when every actual clipped verifier verdict passes. -/
theorem originalRosterReadPath_passes (next : Transcript → Str)
    (x : Str) (initial : Transcript) (a : Path P (front.rounds x+1) (Cuts jobs d))
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : FourJobs jobs) (y : Fin 3 → Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (hLen : initial.length = front.rounds x+1) :
    let start := front.rounds x+1
    let N := Cuts jobs d
    let Q := originalRosterReadPath P next start (Vfy.msgBound x) initial a V
    let t := adaptiveResourceHistory P next start N a initial
    Q.passes 0 N (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) ↔
      ∀ i : Fin N, R.literalVerdicts (front := front) (V := Vfy) x t i.val = true := by
  intro start N Q t
  rw [fourOriginalRosterMeasuredEquiv_apply,← fourOriginalRosterMeasuredTape_eq,Q.passes_table]
  refine forall_congr' (fun i => ?_)
  have hRound : i.val < rounds jobs d := by rw [originalRosterCount]; exact i.isLt
  let r : Fin (rounds jobs d) := ⟨i.val,hRound⟩
  have hAt : start+i.val < t.length := by
    rw [adaptiveResourceHistory_length,hLen]
    exact Nat.add_lt_add_left i.isLt start
  let L := adaptiveRecords P next start N a initial
  have hRec : i.val < L.length := (adaptiveRecords_length P next start N a initial).symm ▸ i.isLt
  let packet := L[i.val]
  have hCell : t[start+i.val]? = some packet.2 := by
    change (initial ++ L.map Prod.snd)[start+i.val]? = _
    rw [List.getElem?_append_right (by rw [hLen]; omega),hLen,Nat.add_sub_cancel_left,List.getElem?_map,
      List.getElem?_eq_getElem hRec]
    rfl
  have hReport : (t[start+i.val]'hAt).2 = List.ofFn (Q.raw i.val) := by
    rw [List.getElem?_eq_getElem hAt] at hCell
    exact (congrArg Prod.snd (Option.some.inj hCell)).trans
      (nativePacketLiteralRaw_at P next start N initial a i.val packet (List.getElem?_eq_getElem hRec)).symm
  let pad (k : ℕ) := fourOriginalRosterMeasuredRow (originalRosterWidth jobs v) R.originalRosterKeyTape.2 k
  let accepts (k : ℕ) := Q.select k (Q.raw k) + (pad k).1 ∈ Q.accept k
  change accepts (0+i.val) ↔ R.literalVerdicts (front := front) (V := Vfy) x t i.val = true
  rw [Nat.zero_add]
  let clipped := (List.ofFn (Q.raw i.val)).take (Vfy.msgBound x)
  let ready : ℕ → Bool := fun _ => decide (3*width jobs v d i.val ≤ clipped.length)
  have hAccept : Q.accept i.val = fourOriginalRosterAccept V ready i.val := by
    change fourOriginalRosterAccept V (fun k => decide
      (3*width jobs v d k ≤ ((List.ofFn (Q.raw k)).take (Vfy.msgBound x)).length)) i.val = _
    unfold fourOriginalRosterAccept
    rfl
  have hCheck := R.literalVerdicts_iff_originalRosterAccept (front := front) (Vfy := Vfy) V hCSS x t r hAt i.isLt
  change (R.literalVerdicts (front := front) (V := Vfy) x t i.val = true ↔
    originalRosterReplyWord (width jobs v d i.val) ((t[start+i.val]'hAt).2.take (Vfy.msgBound x)) + (pad i.val).1 ∈
      fourOriginalRosterAccept V (fun _ => decide
        (3*width jobs v d i.val ≤ ((t[start+i.val]'hAt).2.take (Vfy.msgBound x)).length)) i.val) at hCheck
  rw [hReport] at hCheck
  change (Q.select i.val (Q.raw i.val) + (pad i.val).1 ∈ Q.accept i.val) ↔ _
  rw [hAccept]
  exact hCheck.symm

/-- The path instrument acts on the same original pure entering vector and
makes exactly the original controller's complete Four acceptance test. -/
theorem originalRosterReadPath_density (next : Transcript → Str)
    (x : Str) (initial : Transcript) (a : Path P (front.rounds x+1) (Cuts jobs d))
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : FourJobs jobs) (y : Fin 3 → Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (hLen : initial.length = front.rounds x+1) (ψ : QState P.n) :
    let start := front.rounds x+1
    let N := Cuts jobs d
    let Q := originalRosterReadPath P next start (Vfy.msgBound x) initial a V
    let t := adaptiveResourceHistory P next start N a initial
    let K := adaptivePathKraus P next start N a initial
    nativePacketPhysicalSuffix (fun k => 3*width jobs v d k) Q.step Q.msg Q.raw Q.select Q.accept 0 N
      (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) (amplitudeDensity ψ) =
      if ∀ i : Fin N, R.literalVerdicts (front := front) (V := Vfy) x t i.val = true
      then amplitudeDensity (K *ᵥ ψ) else 0 := by
  intro start N Q t K
  change nativePacketPhysicalSuffix _ Q.step Q.msg Q.raw Q.select Q.accept 0 N _
    (Matrix.vecMulVec ψ (star ψ)) = _
  rw [Q.physicalSuffix_eq_replay,
    originalRosterReadPath_records P next start (Vfy.msgBound x) initial a V,nativePacketNormalizeRecords_replay,
    if_congr (R.originalRosterReadPath_passes P next x initial a V hCSS hLen) rfl rfl]
  rw [show K *ᵥ ψ = _ from adaptivePathKraus_apply P next start N a initial ψ,adaptivePath_eq_replay]
  rfl

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
