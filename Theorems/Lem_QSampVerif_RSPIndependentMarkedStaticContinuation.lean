import Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticTemplate
import Theorems.Lem_QSampVerif_RSPMarkedContinuationRecord
import Theorems.Lem_QSampVerif_RSPMarkedQuantumPrefix
import Theorems.Lem_QSampVerif_RSPNativeMarkedStaticTape

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeTapeTemplate HonestSourceEval UnaryTupleArithmetic Turing

private theorem staticContinuation_modeIndex (m : RSPComputationMode) (c : Fin 4) :
    (markedModeIndex (m,c)).val = 4*m.codeBit.toNat+c.val := by
  have h : (finTwoEquiv.symm m.codeBit).val = m.codeBit.toNat := by cases m <;> rfl
  change c.val + 4 * (finTwoEquiv.symm m.codeBit).val = _
  rw [h,Nat.add_comm]

/-- Continuation uses the original outer request and its tag coins. Its
Pauli and phase bits are a separate independent field from the inner
diagnosis axes and the retained mark tape. -/
def independentMarkedStaticContinuationSetting {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d i : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (aux : RSPMarkedTape modes.length) (twirl : Qubits 19) (phase : Bool) : MarkedContinuationSetting :=
  let ordinal := rspIndexedCodeIndex C₀ d modes coins i
  let mode := markedModeIndex.symm ⟨ordinal.val-1,by have := ordinal.isLt; omega⟩
  ⟨rspIndexedMarkedPolicy C₀ d modes coins aux i,
    rspPreparationAxes mode.1 mode.2 (sampleRSPTagAxes bits (coins i).tags),twirl,phase⟩

theorem independentMarkedStaticContinuation_axes {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d i : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (aux : RSPMarkedTape modes.length) (twirl : Qubits 19) (phase : Bool) (W : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes coins i = .prepare W) :
    (independentMarkedStaticContinuationSetting C₀ d i modes coins aux twirl phase).axes = W := by
  let pick := rspIndexedChoice C₀ modes.length d coins
  let rank := (rspKeptIndices pick modes.length i).length
  let m := modes.getD rank .computational
  let c := bitsEquivFin 2 (coins i).equatorial
  have hReq : (if pick i then .prepare (rspPreparationAxes m c (sampleRSPTagAxes bits (coins i).tags))
      else .test (sourceTrial (sampleSourceCoins (bits+120) (coins i).test))) = RSPAttemptRequest.prepare W := hRequest
  by_cases hKeep : pick i = true
  · rw [if_pos hKeep] at hReq
    have hOrdinal : rspIndexedCodeIndex C₀ d modes coins i = (markedModeIndex (m,c)).succ := by
      change rspRequestCodeIndex (pick i) m c = _
      apply Fin.ext
      rw [hKeep,rspRequestCodeIndex_value,Fin.val_succ,staticContinuation_modeIndex]
      simp only [Bool.toNat_true,one_ne_zero,if_false]
      omega
    have hMode : (⟨(rspIndexedCodeIndex C₀ d modes coins i).val-1,by
        have := (rspIndexedCodeIndex C₀ d modes coins i).isLt; omega⟩ : Fin 8) = markedModeIndex (m,c) := by
      apply Fin.ext
      change (rspIndexedCodeIndex C₀ d modes coins i).val-1 = _
      simpa only [Fin.val_succ,Nat.add_sub_cancel] using congrArg (fun j : Fin 9 => j.val-1) hOrdinal
    simp only [independentMarkedStaticContinuationSetting]
    rw [hMode,Equiv.symm_apply_apply]
    exact RSPAttemptRequest.prepare.inj hReq
  · rw [if_neg hKeep] at hReq
    cases hReq

/-- One uniform bounded-stack program writes the native continuation
record from the same presampled source and marked tape. -/
theorem independentMarkedStaticContinuation_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (original : Str)
        (aux : RSPMarkedTape modes.length) (twirl : Qubits 19) (phase : Bool),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j original
        f (tup [rspIndexedMarkedStaticInput C₀ d κ L bits (2*i) modes original aux,List.ofFn twirl ++ [phase]]) =
          List.ofFn (independentMarkedStaticContinuationSetting C₀ d i modes coins aux twirl phase).record := by
  obtain ⟨pack,hPack,hPacked⟩ := rspIndexedMarkedStaticPacking_polytime hS
  obtain ⟨ordinal,hOrdinal,hOrd⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨coins,hCoins,hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨emit,hEmit,hEmitted⟩ := rspMarkedContinuationRecord_polytime
  obtain ⟨isKeep,hIsKeep,hKeepVal⟩ := min (constant 1) (argument (0 : Fin 1))
  obtain ⟨mode,hMode,hModeVal⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨request,hRequest,hReadRequest⟩ := tupField_polytime (0 : Fin 6)
  obtain ⟨tag,hTag,hReadTag⟩ := tupField_polytime (2 : Fin 6)
  let indexed := request ∘ field 0
  let order := selfDelim ∘ ordinal ∘ indexed
  have hIndexed : PolyTimeComputable indexed := hRequest.comp (hField 0)
  have hOrder : PolyTimeComputable order := StringTransducers.selfDelim_polytime.comp (hOrdinal.comp hIndexed)
  let getTags := tag ∘ coins ∘ field 0 ∘ indexed
  have hGetTags : PolyTimeComputable getTags := hTag.comp (hCoins.comp ((hField 0).comp hIndexed))
  let selected := field 1 ∘ field 1 ∘ pack ∘ field 0
  have hSelected : PolyTimeComputable selected := (hField 1).comp ((hField 1).comp (hPack.comp (hField 0)))
  let idle := StringTransducers.rewriteBits (rspMarkedPolicyWord 0 0 false none) [] (fun _ => [])
  let choice : Fin 2 → Str → Str := ![idle,selected]
  have hChoice (j : Fin 2) : PolyTimeComputable (choice j) := by
    fin_cases j
    · exact StringTransducers.rewriteBits_polytime ..
    · exact hSelected
  obtain ⟨pick,hPick,hPicked⟩ := finiteProgramChoice_polytime choice hChoice
  have hId : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  let policy (w : Str) := pick (tup [isKeep (order w),w])
  have hPolicy : PolyTimeComputable policy := hPick.comp ((hIsKeep.comp hOrder).tup2 hId)
  let args (w : Str) := tup [policy w,mode (order w),getTags w,field 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [policy,mode ∘ order,getTags,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hPolicy
    · exact hMode.comp hOrder
    · exact hGetTags
    · exact hField 1
  refine ⟨emit ∘ args,hEmit.comp hArgs,?_⟩
  intro C₀ d κ L bits i modes original aux twirl phase hC hd hK cs
  let static := rspIndexedMarkedStaticInput C₀ d κ L bits (2*i) modes original aux
  let extra := List.ofFn twirl ++ [phase]
  let w := tup [static,extra]
  let src := rspIndexedRequestInput C₀ d κ L bits i modes original
  let row := tup [rspReplayHeader C₀ modes.length d κ L bits original,unary i]
  let rank := rspIndexedMarkedKept C₀ modes.length d cs i
  let idx := rspIndexedCodeIndex C₀ d modes cs i
  let me := markedModeIndex.symm ⟨idx.val-1,by have := idx.isLt; omega⟩
  let go := rspIndexedChoice C₀ modes.length d cs i
  let prior := if rank < modes.length then SourceCounters.tapeCount aux.marks rank else d
  let mark := SourceCounters.nextTapeMark aux.marks rank
  let member := aux.familyAt rank
  have hFirst : field 0 w = static := hRead 0 ![static,extra]
  have hLast : field 1 w = extra := hRead 1 ![static,extra]
  have hSrc : indexed w = src := by
    have hWord : static = tup [src,aux.markWord,tup aux.familyWords,unary modes.length,unary d,unary 0] := by
      simp only [static,rspIndexedMarkedStaticInput,src,Nat.mul_div_cancel_left i (by decide : 0 < 2),Nat.mul_mod_right]
    have hReadSrc : request (tup [src,aux.markWord,tup aux.familyWords,unary modes.length,unary d,unary 0]) = src :=
      hReadRequest ![src,aux.markWord,tup aux.familyWords,unary modes.length,unary d,unary 0]
    exact (congrArg request (hFirst.trans hWord)).trans hReadSrc
  have hRow : field 0 src = row := hRead 0 ![row,rspModeWord modes]
  have hOrderVal : order w = input (![idx.val] : Fin 1 → ℕ) := by
    have hOrdVal : ordinal src = unary idx.val := hOrd C₀ d κ L bits i modes original hC hd hK
    have hOne : selfDelim (unary idx.val) = input (![idx.val] : Fin 1 → ℕ) := by simp [input,tup]
    exact (congrArg (selfDelim ∘ ordinal) hSrc).trans ((congrArg selfDelim hOrdVal).trans hOne)
  have hModeRead : mode (order w) = unary (markedModeIndex me).val := by
    rw [hOrderVal,hModeVal,Equiv.apply_symm_apply]
    rfl
  have hTags : getTags w = List.ofFn (cs i).tags := by
    have h := hCoin C₀ modes.length d κ L bits i original
    have hTagField : tag (cs i).encode = List.ofFn (cs i).tags := by
      rw [RSPAttemptCoins.encode_fields]
      exact hReadTag (cs i).fields
    exact (congrArg (tag ∘ coins ∘ field 0) hSrc).trans
      ((congrArg (tag ∘ coins) hRow).trans ((congrArg tag h).trans hTagField))
  have hPackedVal : pack static = tup [unary 0,tup [src,rspMarkedPolicyWord prior d mark member]] := by
    have h := hPacked C₀ d κ L bits (2*i) modes original aux hC hd hK
    simpa only [static,rank,cs,prior,mark,member,src,rspMarkedRuntimeInput,
      Nat.mul_div_cancel_left i (by decide : 0 < 2),Nat.mul_mod_right] using h
  have hPolicyVal : selected w = rspMarkedPolicyWord prior d mark member := by
    let word := rspMarkedPolicyWord prior d mark member
    have hp₀ : field 1 (tup [unary 0,tup [src,word]]) = tup [src,word] := hRead 1 ![unary 0,tup [src,word]]
    have hp₁ : field 1 (tup [src,word]) = word := hRead 1 ![src,word]
    exact (congrArg (field 1 ∘ field 1 ∘ pack) hFirst).trans
      ((congrArg (field 1 ∘ field 1) hPackedVal).trans ((congrArg (field 1) hp₀).trans hp₁))
  have hGo : isKeep (order w) = unary (finTwoEquiv.symm go).val := by
    rw [hOrderVal,hKeepVal]
    change unary (min 1 idx.val) = _
    have hIdx : idx.val = if go then 1 + 4 * (modes.getD rank .computational).codeBit.toNat +
        (bitsEquivFin 2 (cs i).equatorial).val else 0 := by
      change (rspRequestCodeIndex go (modes.getD rank .computational) (bitsEquivFin 2 (cs i).equatorial)).val = _
      rw [rspRequestCodeIndex_value]
      cases go <;> rfl
    rw [hIdx]
    cases go
    · rfl
    · change unary (min 1 (1+4*(modes.getD rank .computational).codeBit.toNat+
          (bitsEquivFin 2 (cs i).equatorial).val)) = unary 1
      rw [min_eq_left (by omega)]
  have hRun (seen budget : ℕ) (marked : Bool) (family : Option SourceDefectFamily) :
      emit (tup [rspMarkedPolicyWord seen budget marked family,unary (markedModeIndex me).val,
        List.ofFn (cs i).tags,extra]) =
      List.ofFn (MarkedContinuationSetting.mk (sourceSubstitution seen budget marked family)
        (rspPreparationAxes me.1 me.2 (sampleRSPTagAxes bits (cs i).tags)) twirl phase).record :=
    hEmitted seen budget marked family me.1 me.2 (cs i).tags twirl phase
  change emit (args w) = _
  have hArgsVal : args w = tup [policy w,unary (markedModeIndex me).val,List.ofFn (cs i).tags,extra] := by
    simp only [args,hModeRead,hTags,hLast]
  rw [hArgsVal,show policy w = choice (finTwoEquiv.symm go) w by
    unfold policy; rw [hGo,hPicked]]
  change emit _ = List.ofFn (MarkedContinuationSetting.mk (if go then aux.substitution d rank else .real)
    (rspPreparationAxes me.1 me.2 (sampleRSPTagAxes bits (cs i).tags)) twirl phase).record
  cases go with
  | false =>
    have hIdle : choice (finTwoEquiv.symm false) w = rspMarkedPolicyWord 0 0 false none := by
      change idle w = _
      simp [idle,StringTransducers.rewriteBits]
    exact (congrArg (fun word => emit (tup [word,unary (markedModeIndex me).val,List.ofFn (cs i).tags,extra])) hIdle).trans
      (hRun 0 0 false none)
  | true =>
    have hSub : sourceSubstitution prior d mark member = aux.substitution d rank := aux.substitution_eq_static d rank
    have hh := (congrArg (fun word => emit (tup [word,unary (markedModeIndex me).val,List.ofFn (cs i).tags,extra]))
      hPolicyVal).trans (hRun prior d mark member)
    exact hh.trans (congrArg (fun p => List.ofFn
      (MarkedContinuationSetting.mk p (rspPreparationAxes me.1 me.2 (sampleRSPTagAxes bits (cs i).tags)) twirl phase).record) hSub)

/-- Read the original mark and family banks and the independent native
twirl and phase wires of the current attempt. -/
def independentMarkedStaticContinuationFields {size width : ℕ} (C₀ d κ L bits i : ℕ)
    (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width)
    (twirl : Fin 19 ↪ Fin width) (phase : Fin width) : Template width :=
  tuple [rspMarkedStaticTemplate C₀ d κ L bits (2*i) modes A,
    List.ofFn (Sum.inr ∘ twirl) ++ [Sum.inr phase]]

theorem independentMarkedStaticContinuation_machine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode)
        (A : NativeMarkedTapeLayout size modes.length width) (twirl : Fin 19 ↪ Fin width) (phase : Fin width)
        (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        (∀ j, x (A.mark j) = aux.marks j) →
        (∀ j l, x (A.family j l) = decide (sourceDefectFamilyIndex (aux.families j) = l)) →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ A.original))
        f (instantiate x (independentMarkedStaticContinuationFields C₀ d κ L bits i modes A twirl phase)) =
          List.ofFn (independentMarkedStaticContinuationSetting C₀ d i modes coins aux (x ∘ twirl) (x phase)).record := by
  obtain ⟨f,⟨M⟩,hM⟩ := independentMarkedStaticContinuation_polytime hS
  refine ⟨f,M,?_⟩
  intro size width C₀ d κ L bits i modes A twirl phase x aux hC hd hK hMark hFamily
  have hStatic := rspMarkedStaticTemplate_instantiate C₀ d κ L bits (2*i) modes A x aux hMark hFamily
  have hFresh : instantiate x (List.ofFn (Sum.inr ∘ twirl) ++ [Sum.inr phase]) =
      List.ofFn (x ∘ twirl) ++ [x phase] := by
    simp only [instantiate,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  simp only [independentMarkedStaticContinuationFields,instantiate_tuple,List.map_cons,List.map_nil,hStatic,hFresh]
  exact hM C₀ d κ L bits i modes (List.ofFn (x ∘ A.original)) aux (x ∘ twirl) (x phase) hC hd hK

end QSampVerif.HNTest
