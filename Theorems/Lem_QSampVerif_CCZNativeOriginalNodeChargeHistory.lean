import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeUseHistory
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeTailHistory

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Use := 14*10
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BW (v : ℕ) := 1*(3*7^v+3*7^v)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := L.OriginalNodeLoadedReference node member

/-- The physical tail and its retired packet reports in one full original
transcript come from the same syndrome, inverse and Bell replies as the
normalized reference instrument. -/
theorem originalNodeChargeHistory_tailRows (P : Prover) (next : Transcript → Str)
    (start cap : ℕ) (prior : Transcript) (first : Path P start 1) (a : Path P (start+1) Use)
    (syn : Path P (start+141) 1) (inv : Path P (start+142) 1) (bell : Path P (start+143) 11)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use) (d : OriginalDecoderPauliTape v)
    (hLength : start+154 ≤ P.steps.length) :
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let earlier := prior ++ [(next prior,List.ofFn (originalSingleReply P start first))]
    let useHistory := nativePacketProverPauliPathEquiv P (nativeUseLayerGroupWidth v) (start+1) Use (a,q)
    let t := nativePacketPauliTranscript (nativeUseLayerGroupWidth v) (fun j => step (1+j)) next earlier Use useHistory
    let bellHistory := nativePacketProverPauliPathEquiv P (fun _ => BW v) (start+143) 11 (bell,d)
    let B := originalNodeAdaptiveTailFields v cap step next t
      (originalSingleReply P (start+141) syn) (originalSingleReply P (start+142) inv) bellHistory
    let tail := appendPath P (start+141) 1 12 syn (appendPath P (start+142) 1 11 inv bell)
    let word := appendPath P start 1 (Use+13) first (appendPath P (start+1) Use 13 a tail)
    let F := NativePacketPathFields.adaptive P next start (1+(Use+13)) word prior
    ∀ j : Fin 13, F.record (141+j.val) = B.record (141+j.val) := by
  intro step earlier useHistory t bellHistory B tail word F j
  let p := prior ++ (adaptiveRecords P next start 1 first prior).map Prod.snd
  let I := originalNodeFieldSuffix F 1
  let J := originalNodeFieldSuffix I Use
  have hI : I = NativePacketPathFields.adaptive P next (start+1) (Use+13)
      (appendPath P (start+1) Use 13 a tail) p :=
    NativePacketPathFields.adaptive_suffix_appendPath P next start 1 (Use+13) first
      (appendPath P (start+1) Use 13 a tail) prior
  have he : p = earlier :=
    (originalNodeEncoderFields_on_joined_rows P next start (Use+13) first
      (appendPath P (start+1) Use 13 a tail) prior hLength).2
  have hUsePast : t = earlier ++ (adaptiveRecords P next (start+1) Use a earlier).map Prod.snd := by
    have aux (useStep : ℕ → RoundStep P.n) (hStep : useStep = fun i => nativePacketProverStep P (start+1+i))
        (hist : NativePacketPauliHistory (nativeUseLayerGroupWidth v) useStep Use) (hHist : HEq hist useHistory) :
        nativePacketPauliTranscript (nativeUseLayerGroupWidth v) useStep next earlier Use hist =
          earlier ++ (adaptiveRecords P next (start+1) Use a earlier).map Prod.snd := by
      subst useStep
      cases hHist
      exact nativePacketProverPauliPathEquiv_transcript P (nativeUseLayerGroupWidth v) (start+1) Use next earlier a q
    exact aux (fun j => step (1+j)) (by funext i; simp only [step,Nat.add_assoc]) useHistory (by rfl)
  have hj : J = NativePacketPathFields.adaptive P next (start+141) 13 tail t := by
    have hq : p ++ (adaptiveRecords P next (start+1) Use a p).map Prod.snd = t := by rw [he,hUsePast]
    unfold J
    rw [hI]
    have hs := NativePacketPathFields.adaptive_suffix_appendPath P next (start+1) Use 13 a tail p
    change originalNodeFieldSuffix (NativePacketPathFields.adaptive P next (start+1) (Use+13)
      (appendPath P (start+1) Use 13 a tail) p) Use =
      NativePacketPathFields.adaptive P next (start+141) 13 tail _ at hs
    rw [hq] at hs
    exact hs
  have hRows := originalNodeAdaptiveTailFields_eq_on_joined_rows v P next start cap t syn inv bell d hLength j
  have h := (congrArg (fun R : NativePacketPathFields P.n => R.record j) hj).trans hRows
  change F.record (1+(Use+j.val)) = _ at h
  have hClock : 1+(Use+j.val) = 141+j.val := by change 1+(140+j.val) = _; omega
  rwa [hClock] at h

/-- A single term of the normalized adaptive reference instrument has
the exact physically retired reports and common ciphertext operator of
the expanded literal original node. -/
theorem originalNodeChargeHistory_eq
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (prior : Transcript)
    (first : Path P start 1) (a : Path P (start+1) Use) (syn : Path P (start+141) 1)
    (inv : Path P (start+142) 1) (bell : Path P (start+143) 11)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (hLength : start+154 ≤ P.steps.length) (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) :
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let r := originalSingleReply P start first
    let h := nativePacketProverPauliPathEquiv P (nativeUseLayerGroupWidth v) (start+1) Use (a,q)
    let result := L.originalNodeAdaptiveUseResult node member split tr cap step next prior G r h
    let H := nativePacketProverPauliPathEquiv P (fun _ => BW v) (start+143) 11 (bell,d)
    let B := originalNodeAdaptiveTailFields v cap step next result.1
      (originalSingleReply P (start+141) syn) (originalSingleReply P (start+142) inv) H
    let D := originalDecoderAdaptivePauliTape v (fun j => step (143+j)) H
    let tail := appendPath P (start+141) 1 12 syn (appendPath P (start+142) 1 11 inv bell)
    let word := appendPath P start 1 (Use+13) first (appendPath P (start+1) Use 13 a tail)
    let F := NativePacketPathFields.adaptive P next start (1+(Use+13)) word prior
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm
      (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i)
    records = result.2.1 ∧ originalPlacedTailReports v cap F = originalPlacedTailReports v cap B ∧
      L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
        (L.originalNodeEncoderOuter node member split tr F G) =
      L.originalNodeCiphertextTail node member cap B s D
        (L.originalNodeUseTerminalOuter node member split tr result.2.1 result.2.2) := by
  intro step r h result H B D tail word F records
  let old := prior ++ (adaptiveRecords P next start 1 first prior).map Prod.snd
  let new := prior ++ [(next prior,List.ofFn r)]
  let step' (j : ℕ) := nativePacketProverStep P (start+1+j)
  let m := nativeUseLayerGroupWidth v
  let select (j : ℕ) (_ : Transcript) {width : ℕ} (raw : Qubits width) := nativeCCZOriginalLayerSelector v cap j raw
  let R : NativePacketPathFields P.n := ⟨fun _ => step 0,fun _ => next prior,fun _ => r⟩
  let C (j : ℕ) := NativeUseLayerRegister v split tr j (L.Load node member)
  let stats (k : ℕ → RoundStep P.n) (later : Transcript) (A : Matrix (Qubits P.n) (C 0) ℂ)
      (history : NativePacketPauliHistory m k Use) :=
    let path := nativePacketHistoryReadPath m k next later history (fun j t => select j t) (fun _ => ∅)
    let fields : NativePacketPathFields P.n := ⟨path.step,path.msg,path.raw⟩
    (fun i : Fin 14 => (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap fields i),
      nativePreparedPacketDirectHistoryOperator (C := C) m k (fun j t => select j t) next later
        (fun j _ => nativeUseLayerPrepareAt v split tr j) A Use history)
  have hEncoder := originalNodeEncoderFields_on_joined_rows P next start (Use+13) first
    (appendPath P (start+1) Use 13 a tail) prior hLength
  have hG := L.originalNodeEncoderOuter_eq_of_row node member split tr F R G hEncoder.1
  have hStats : stats step' old (L.originalNodeEncoderOuter node member split tr F G) h = result.2 := by
    change _ = stats (fun j => step (1+j)) new (L.originalNodeEncoderOuter node member split tr R G) h
    have hPrior : old = new := hEncoder.2
    rw [hPrior,hG]
    have aux (k : ℕ → RoundStep P.n) (hk : k = step')
        (hist : NativePacketPauliHistory m k Use) (hh : HEq hist h) :
        stats k new (L.originalNodeEncoderOuter node member split tr R G) hist =
          stats step' new (L.originalNodeEncoderOuter node member split tr R G) h := by
      subst k
      cases hh
      rfl
    exact (aux (fun j => step (1+j)) (by funext i; simp only [step,step',Nat.add_assoc]) h (by rfl)).symm
  let both := stats step' old (L.originalNodeEncoderOuter node member split tr F G) h
  obtain ⟨hRaw,hUse⟩ := L.originalNodeCompressedCiphertextOperator_useHistory node member split tr cap P next start prior
    first a tail hLength q s d G
  change records = both.1 at hRaw
  have hRows : ∀ j : Fin 13, F.record (141+j.val) = B.record (141+j.val) :=
    originalNodeChargeHistory_tailRows P next start cap prior first a syn inv bell q d hLength
  have hD : D = d := by
    let flat (j : ℕ) := nativePacketProverStep P (start+143+j)
    have aux (k : ℕ → RoundStep P.n) (hk : k = flat)
        (hist : NativePacketPauliHistory (fun _ => BW v) k 11) (hh : HEq hist H) :
        originalDecoderAdaptivePauliTape v k hist = d := by
      subst k
      cases hh
      exact nativePacketProverPauliPathEquiv_masks P (fun _ => BW v) (start+143) 11 bell d
    exact aux (fun j => step (143+j)) (by funext i; simp only [step,flat,Nat.add_assoc]) H (by rfl)
  refine ⟨hRaw.trans (congrArg Prod.fst hStats),originalPlacedTailReports_eq_of_rows v cap F B hRows,?_⟩
  change _ = L.originalNodeCiphertextTail node member cap F s d
    (L.originalNodeUseTerminalOuter node member split tr both.1 both.2) at hUse
  rw [hUse,show both = result.2 from hStats,hD]
  exact L.originalNodeCiphertextTail_eq_of_rows node member cap F B s d _ hRows

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
