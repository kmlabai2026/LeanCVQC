import Theorems.Lem_QSampVerif_BrickworkNativeSlotEncoding
import Theorems.Lem_QSampVerif_FixedSecretControlledSwap
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeControlledGates

private def embedSlot {n m : ℕ} (e : Fin n ↪ Fin m) : Option (Instr n) → Option (Instr m) :=
  Option.map (Steane.embedInstr e)

private theorem fixedSlotTemplate_polytime {n : ℕ} (gs : List (Option (Instr n))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (m : ℕ) (e : Fin n ↪ Fin m),
      f (tup (List.ofFn fun i => unary (e i).val)) = tup ((gs.map (embedSlot e)).map brickworkGateSlotCode) := by
  choose field hField hF using (fun i : Fin n => tupField_polytime i)
  let fixed (s : Str) := StringTransducers.rewriteBits s [] (fun _ => [])
  have hFixed (s : Str) : PolyTimeComputable (fixed s) := StringTransducers.rewriteBits_polytime ..
  have hf (s w : Str) : fixed s w = s := by simp [fixed,StringTransducers.rewriteBits]
  have hRecord : ∀ g : Option (Instr n), ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (m : ℕ) (e : Fin n ↪ Fin m),
      f (tup (List.ofFn fun i => unary (e i).val)) = selfDelim (brickworkGateSlotCode (embedSlot e g)) := by
    have hOne (op : ℕ) (i : Fin n) : PolyTimeComputable
        (fun w => selfDelim (tup [fixed (unary op) w,field i w,fixed (unary 0) w])) := by
      apply StringTransducers.selfDelim_polytime.comp
      apply tuple_polytime [fixed (unary op),field i,fixed (unary 0)]
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl
      · apply hFixed
      · exact hField i
      · apply hFixed
    have hEval (op : ℕ) (i : Fin n) {m : ℕ} (e : Fin n ↪ Fin m) :
        let w := tup (List.ofFn fun i => unary (e i).val)
        selfDelim (tup [fixed (unary op) w,field i w,fixed (unary 0) w]) =
          selfDelim (tup [unary op,unary (e i).val,unary 0]) := by
      intro w
      rw [hf,hf,show field i w = unary (e i).val from hF i (fun i => unary (e i).val)]
    intro g
    cases g with
    | none =>
      refine ⟨fixed (selfDelim (brickworkGateSlotCode (n := n) none)),hFixed _,?_⟩
      intro m e
      rw [hf]
      rfl
    | some g =>
      cases g with
      | h i => exact ⟨_,hOne 1 i,fun m e => hEval 1 i e⟩
      | s i => exact ⟨_,hOne 2 i,fun m e => hEval 2 i e⟩
      | t i => exact ⟨_,hOne 3 i,fun m e => hEval 3 i e⟩
      | x i => exact ⟨_,hOne 4 i,fun m e => hEval 4 i e⟩
      | cnot i j h =>
        let emit (w : Str) := selfDelim (tup [fixed (unary 5) w,field i w,field j w])
        have hEmit : PolyTimeComputable emit := by
          apply StringTransducers.selfDelim_polytime.comp
          apply tuple_polytime [fixed (unary 5),field i,field j]
          intro f hf
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with rfl | rfl | rfl
          · apply hFixed
          · exact hField i
          · exact hField j
        refine ⟨emit,hEmit,?_⟩
        intro m e
        let w := tup (List.ofFn fun i => unary (e i).val)
        change selfDelim (tup [fixed (unary 5) w,field i w,field j w]) =
          selfDelim (tup [unary 5,unary (e i).val,unary (e j).val])
        rw [hf,show field i w = unary (e i).val from hF i (fun i => unary (e i).val),
          show field j w = unary (e j).val from hF j (fun i => unary (e i).val)]
  induction gs with
  | nil => exact ⟨fixed [],hFixed [],fun m e => hf [] _⟩
  | cons g gs ih =>
    obtain ⟨head,hHead,hh⟩ := hRecord g
    obtain ⟨tail,hTail,ht⟩ := ih
    refine ⟨fun w => head w ++ tail w,hHead.append hTail,?_⟩
    intro m e
    change head (tup (List.ofFn fun i => unary (e i).val)) ++ tail (tup (List.ofFn fun i => unary (e i).val)) = _
    rw [hh,ht]
    rfl

def threeWireSwap (b : Bool) : List (Option (Instr 3)) :=
  fixedSecretControlledSwap 2 0 1 (by decide) (by decide) (by decide) b

private theorem nativeCCZ_embed {n m : ℕ} (e : Fin n ↪ Fin m) (i j k : Fin n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (nativeCCZWord i j k hij hik hjk).map (Steane.embedInstr e) =
      nativeCCZWord (e i) (e j) (e k) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk) := by
  have h := congrArg List.flatten (nativeLayeredWord_embed e [RealInstr.ccz i j k])
  have hDistinct : i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨hij,hik,hjk⟩
  have hImage : e i ≠ e j ∧ e i ≠ e k ∧ e j ≠ e k :=
    ⟨e.injective.ne hij,e.injective.ne hik,e.injective.ne hjk⟩
  have hFlat {n : ℕ} (w : List (Instr n)) : (w.map fun g => [g]).flatten = w := by
    simpa only [List.flatMap] using List.flatMap_singleton' w
  have hFlattenMap (w : List (Instr n)) :
      (w.map fun g => [Steane.embedInstr e g]).flatten = w.map (Steane.embedInstr e) := by
    have h := hFlat (w.map (Steane.embedInstr e))
    simpa only [List.map_map,Function.comp_def] using h
  simpa only [nativeLayeredWord,singletonLayers,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_cons,
    RealInstr.embed,nativeGateWord,dif_pos hDistinct,dif_pos hImage,List.flatMap_cons,List.flatMap_nil,
    Steane.embedCircuit,List.map_map,Function.comp_def,List.map_singleton,List.map_nil,hFlat,hFlattenMap] using h.symm

theorem threeWireSwap_embed {n : ℕ} (e : Fin 3 ↪ Fin n) (b : Bool) :
    (threeWireSwap b).map (embedSlot e) =
      fixedSecretControlledSwap (e 2) (e 0) (e 1) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) b := by
  cases b <;>
    simp only [threeWireSwap,fixedSecretControlledSwap,secretControlPhaseSlots,controlledSwap,toffoli,
      List.map_append,List.map_cons,List.map_nil,List.map_replicate,List.map_map,Function.comp_def,embedSlot,
      Option.map_none,Option.map_some,Bool.false_eq_true,if_false,if_true]
  all_goals
    have h := congrArg (List.map some) (nativeCCZ_embed e (2 : Fin 3) 1 0 (by decide) (by decide) (by decide))
    rw [List.map_map,Function.comp_def] at h
    rw [h]
    rfl

/-- The actual 49-slot controlled-swap template with a private enable
bit, instantiated at any three distinct physical addresses. -/
theorem brickworkSecretSwapSlots_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (e : Fin 3 ↪ Fin n) (b : Bool),
      f (tup [tup (List.ofFn fun i => unary (e i).val),[b]]) =
        tup ((fixedSecretControlledSwap (e 2) (e 0) (e 1) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide)) b).map brickworkGateSlotCode) := by
  obtain ⟨disabled,hDisabled,hd⟩ := fixedSlotTemplate_polytime (threeWireSwap false)
  obtain ⟨enabled,hEnabled,he⟩ := fixedSlotTemplate_polytime (threeWireSwap true)
  obtain ⟨select,hSelect,hs⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  refine ⟨fun w => pick (tup [select (field 1 w),tup [disabled (field 0 w),enabled (field 0 w)]]),
    hPick.comp ((hSelect.comp (hField 1)).tup2 ((hDisabled.comp (hField 0)).tup2 (hEnabled.comp (hField 0)))),?_⟩
  intro n e b
  let address := tup (List.ofFn fun i => unary (e i).val)
  let w := tup [address,[b]]
  change pick (tup [select (field 1 w),tup [disabled (field 0 w),enabled (field 0 w)]]) = _
  rw [show field 1 w = [b] from hF 1 ![address,[b]],show field 0 w = address from hF 0 ![address,[b]],
    hs [b] (by simp)]
  cases b
  · rw [show unary ([false].getD 0 false).toNat = unary 0 from rfl,
      hp [disabled address,enabled address] 0 (by simp)]
    rw [show [disabled address,enabled address][0] = disabled address from rfl,hd,threeWireSwap_embed]
  · rw [show unary ([true].getD 0 false).toNat = unary 1 from rfl,
      hp [disabled address,enabled address] 1 (by simp)]
    rw [show [disabled address,enabled address][1] = enabled address from rfl,he,threeWireSwap_embed]

end QSampVerif
