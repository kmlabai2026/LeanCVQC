import Theorems.Lem_QSampVerif_ProtocolCCZDistillationHorizon
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Dispatch a native CCZ round at its literal node clock. A use round
gets the same ordinal as the checked 140-group injection compiler. -/
theorem nativeCCZNodeDispatcher_polytime {encode inject syndrome decode : Str → Str} {finishH : Fin 11 → Str → Str}
    (hEncode : PolyTimeComputable encode) (hInject : PolyTimeComputable inject)
    (hSyndrome : PolyTimeComputable syndrome) (hDecode : PolyTimeComputable decode)
    (hFinishH : ∀ i, PolyTimeComputable (finishH i)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (k : Fin cczDistillationNodeRounds) (fixedContext useContext : Str),
        f (tup [unary k.val,fixedContext,useContext]) =
          match cczDistillationRoundAt k with
          | .outerEncoder => encode fixedContext
          | .use i j => inject (tup [unary (finProdFinEquiv (i,j)).val,useContext])
          | .syndrome => syndrome fixedContext
          | .outerDecoder => decode fixedContext
          | .decoderH i => finishH i fixedContext := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let position := argument (0 : Fin 1)
  obtain ⟨phase,hPhase,hp⟩ := ifLt position (constant 1) (constant 0)
    (ifLt position (constant 141) (constant 1)
      (ifLt position (constant 142) (constant 2) (ifLt position (constant 143) (constant 3) (constant 4))))
  obtain ⟨injIndex,hInjIndex,hi⟩ := sub position (constant 1)
  obtain ⟨hIndex,hHIndex,hh⟩ := sub position (constant 143)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let pos := selfDelim ∘ field 0
  have hPos : PolyTimeComputable pos := StringTransducers.selfDelim_polytime.comp (hField 0)
  let useArgs (w : Str) := tup [injIndex (pos w),field 2 w]
  have hUseArgs : PolyTimeComputable useArgs := (hInjIndex.comp hPos).tup2 (hField 2)
  let finish (w : Str) := tup (List.ofFn fun j => finishH j (field 1 w))
  have hFinish : PolyTimeComputable finish := by
    have h := tuple_polytime (List.ofFn (fun j : Fin 11 => finishH j ∘ field 1)) (fun f hf => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact (hFinishH j).comp (hField 1))
    simpa only [finish,List.map_ofFn,Function.comp_def] using h
  let readH (w : Str) := lookup (tup [hIndex (pos w),finish w])
  have hReadH : PolyTimeComputable readH := hLookup.comp ((hHIndex.comp hPos).tup2 hFinish)
  let fs := [encode ∘ field 1,inject ∘ useArgs,syndrome ∘ field 1,decode ∘ field 1,readH]
  let commands (w : Str) := tup (fs.map fun f => f w)
  have hCommands : PolyTimeComputable commands := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hEncode.comp (hField 1)
    · exact hInject.comp hUseArgs
    · exact hSyndrome.comp (hField 1)
    · exact hDecode.comp (hField 1)
    · exact hReadH
  refine ⟨fun w => lookup (tup [phase (pos w),commands w]),hLookup.comp ((hPhase.comp hPos).tup2 hCommands),?_⟩
  intro k fixedContext useContext
  let a : Fin 3 → Str := ![unary k.val,fixedContext,useContext]
  let w := tup (List.ofFn a)
  let last := List.ofFn fun j => finishH j fixedContext
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hPos' : pos w = input (![k.val] : Fin 1 → ℕ) := by
    change selfDelim (field 0 w) = _
    rw [hA]
    simp [a,input,tup]
  have hUse : useArgs w = tup [unary (k.val-1),useContext] := by
    change tup [injIndex (pos w),field 2 w] = _
    rw [hPos',hi,hA]
    rfl
  have hHorizon : k.val < 154 := k.isLt
  have hAtH (hk : 143 ≤ k.val) : readH w = finishH ⟨k.val-143,by omega⟩ fixedContext := by
    change lookup (tup [hIndex (pos w),finish w]) = _
    have hI : hIndex (pos w) = unary (k.val-143) := hPos' ▸ hh ![k.val]
    have hf' : finish w = tup last := by
      change tup (List.ofFn fun j => finishH j (field 1 w)) = _
      rw [show field 1 w = fixedContext from hA 1]
    rw [hI,hf',hl _ _ (by simp [last]; omega)]
    simp only [last,List.getElem_ofFn]
  let entries := [encode fixedContext,inject (tup [unary (k.val-1),useContext]),syndrome fixedContext,decode fixedContext,readH w]
  have hEntries : commands w = tup entries := by
    change tup [encode (field 1 w),inject (useArgs w),syndrome (field 1 w),decode (field 1 w),readH w] = _
    rw [show field 1 w = fixedContext from hA 1,hUse]
  have hPhase' : phase (pos w) = unary (if k.val < 1 then 0 else if k.val < 141 then 1
      else if k.val < 142 then 2 else if k.val < 143 then 3 else 4) := hPos' ▸ hp ![k.val]
  change lookup (tup [phase (pos w),commands w]) = _
  rw [hPhase',hEntries]
  by_cases h0 : k.val = 0
  · have hk : k = ⟨0,by decide⟩ := Fin.ext h0
    rw [if_pos (by omega),hl _ _ (by simp [entries]),hk,cczDistillationRoundAt_encoder]
    rfl
  · rw [if_neg (by omega)]
    by_cases h1 : k.val < 141
    · rw [if_pos h1,hl _ _ (by simp [entries])]
      let j : Fin 140 := ⟨k.val-1,by omega⟩
      let p := (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140).symm j
      have hChart : (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (p.1,p.2) = j :=
        Equiv.apply_symm_apply _ _
      have hRound : cczDistillationRoundAt k = .use p.1 p.2 := by
        unfold cczDistillationRoundAt
        rw [if_neg h0,dif_pos h1]
      rw [hRound]
      change inject (tup [unary (k.val-1),useContext]) =
        inject (tup [unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (p.1,p.2)).val,useContext])
      rw [hChart]
    · rw [if_neg h1]
      by_cases h2 : k.val = 141
      · have hk : k = ⟨141,by decide⟩ := Fin.ext h2
        rw [if_pos (by omega),hl _ _ (by simp [entries]),hk,cczDistillationRoundAt_syndrome]
        rfl
      · rw [if_neg (by omega)]
        by_cases h3 : k.val = 142
        · have hk : k = ⟨142,by decide⟩ := Fin.ext h3
          rw [if_pos (by omega),hl _ _ (by simp [entries]),hk,cczDistillationRoundAt_decoder]
          rfl
        · rw [if_neg (by omega),hl _ _ (by simp [entries])]
          have hk : 143 ≤ k.val := by omega
          have hRound : cczDistillationRoundAt k = .decoderH ⟨k.val-143,by omega⟩ := by
            unfold cczDistillationRoundAt
            rw [if_neg h0,dif_neg h1,if_neg h2,if_neg h3]
          rw [hRound]
          exact hAtH hk

end QSampVerif
