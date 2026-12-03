import Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeReply
import Theorems.Lem_QSampVerif_NativeAuthenticatedHadamardReply
import Theorems.Lem_QSampVerif_NativeAuthenticatedReplyGuard

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic

/-- The decoder receives just the original 42 data keys after the syndrome
CNOTs. The keys of the measured syndrome ancillas are retired. -/
private theorem nativeSyndromeDataKeyTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (keys : RegisterKeys v 78),
      f (nativePacketKeys keys) = nativePacketKeys (syndromeDataKeys keys) := by
  let select (r : Fin 42) : Fin 78 :=
    let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm r
    syndromeDataSite a.1 a.2
  choose field hField hF using (fun r : Fin 42 => tupField_polytime (select r))
  refine ⟨fun w => tup ((List.ofFn field).map fun f => f w),tuple_polytime (List.ofFn field) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hField r
  intro v keys
  change tup ((List.ofFn field).map fun f => f (nativePacketKeys keys)) = _
  rw [List.map_ofFn]
  apply congrArg (tup ∘ List.ofFn)
  funext r
  exact hF r (fun j : Fin 78 => nativePacketKey (keys j))

open Classical in
/-- A passing original syndrome reply commits the surviving data-pad map.
A malformed or rejected reply has no update. -/
theorem nativeCCZSyndromePadPatch_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (raw : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,raw]) =
        if 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
            (syndromeRawPackets (fun i => raw.getD i.val false)) then
          encOpt (some (nativePacketKeys (syndromeDataKeys (runSyndromeKeys keys)))) else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeSyndromeClippedReply_polytime
  obtain ⟨update,hUpdate,hu⟩ := nativeSyndromeKeys_polytime
  obtain ⟨data,hData,hd⟩ := nativeSyndromeDataKeyTable_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => unary (w.getD 0 false).toNat)
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let padWidth := width ∘ selfDelim ∘ field 0
  have hPadWidth : PolyTimeComputable padWidth := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let keyArgs (w : Str) := tup [padWidth w,field 2 w]
  have hKeyArgs : PolyTimeComputable keyArgs := hPadWidth.tup2 (hField 2)
  let accept := (fun w : Str => true :: w) ∘ data ∘ update ∘ keyArgs
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp
    (hData.comp (hUpdate.comp hKeyArgs))
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => lookup (tup [index (check w),tup [reject w,accept w]]),
    hLookup.comp ((hIndex.comp hCheck).tup2 (hReject.tup2 hAccept)),?_⟩
  intro v π keys raw
  let a : Fin 4 → Str := ![unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,raw]
  let w := tup (List.ofFn a)
  let n := 36*(3*7^v)
  let good := zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
    (syndromeRawPackets (fun i => raw.getD i.val false))
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hCheck' : check w = if n ≤ raw.length then [decide good] else [false] := hc π keys raw
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change lookup (tup [index (check w),tup [reject w,accept w]]) =
    if n ≤ raw.length ∧ good then encOpt (some (nativePacketKeys (syndromeDataKeys (runSyndromeKeys keys)))) else [false]
  rw [hCheck',hReject']
  by_cases h : n ≤ raw.length ∧ good
  · rw [if_pos h.1,if_pos h,decide_eq_true h.2,hi _ (by simp)]
    change lookup (tup [unary 1,tup [[false],accept w]]) = _
    rw [hl _ _ (by simp)]
    have hWidth' : padWidth w = unary (3*7^v) := by
      change width (selfDelim (field 0 w)) = _
      rw [hA]
      change width (selfDelim (unary (7^v))) = _
      have hInput : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
      rw [hInput,hw]
      rfl
    change true :: data (update (tup [padWidth w,field 2 w])) = _
    rw [hWidth',show field 2 w = nativePacketKeys keys from hA 2]
    rw [show update (tup [unary (3*7^v),nativePacketKeys keys]) = _ from hu keys,hd]
    rfl
  · rw [if_neg h]
    have hBit : (if n ≤ raw.length then [decide good] else [false]) = [false] := by
      by_cases hw : n ≤ raw.length
      · rw [if_pos hw,decide_eq_false (fun hg => h ⟨hw,hg⟩)]
      · rw [if_neg hw]
    rw [hBit,hi _ (by simp)]
    change lookup (tup [unary 0,tup [[false],accept w]]) = _
    rw [hl _ _ (by simp)]
    rfl

/-- The decoder's authenticated Hadamard commits only the key of the
surviving endpoint. Short replies reject before that update can be used. -/
theorem nativeCCZDecoderHadamardPatch_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (p h₀ h₁ : Pad (Positions v)) (raw : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![p,h₀],nativePacketKey h₁,raw]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π p h₀ (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)).map
            fun b => nativePacketKey (absorbLogicalFrame π h₁ b.1 b.2))
        else [false] := by
  obtain ⟨answer,hAnswer,ha⟩ := nativeHadamardReadReply_polytime
  obtain ⟨guard,hGuard,hg⟩ := nativeAuthenticatedReplyGuard_polytime 2
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  refine ⟨fun w => guard (tup [field 0 w,field 4 w,answer w]),hGuard.comp (tuple_polytime [field 0,field 4,answer] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 4
    · exact hAnswer
  intro v π p h₀ h₁ raw
  let a : Fin 5 → Str := ![unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![p,h₀],nativePacketKey h₁,raw]
  let w := tup (List.ofFn a)
  change guard (tup [field 0 w,field 4 w,answer w]) = _
  rw [show field 0 w = unary (7^v) from hF 0 a,show field 4 w = raw from hF 4 a,hg]
  by_cases h : 2*(3*7^v) ≤ raw.length
  · rw [if_pos h,if_pos h]
    let packet (i : Fin (2*(3*7^v))) := raw.getD i.val false
    have hSplit : List.ofFn packet ++ raw.drop (2*(3*7^v)) = raw := nativeReply_take_ofFn _ _ h
    have hAnswer' := ha π p h₀ h₁ packet (raw.drop (2*(3*7^v)))
    rw [hSplit] at hAnswer'
    exact hAnswer'
  · rw [if_neg h,if_neg h]

end QSampVerif.TriorthogonalCCZ
