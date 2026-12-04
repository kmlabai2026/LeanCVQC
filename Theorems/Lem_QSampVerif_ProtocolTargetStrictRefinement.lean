import Theorems.Lem_QSampVerif_ProtocolTargetOrderTape
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPads
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

/-- The strict original decoder has one record per actual compiled
instruction and one output word. No label is counted at a gate of the
other kind. -/
abbrev TargetStrictDecodedTape (lam : ℕ) (C : TargetCircuit) :=
  (TargetHadamardIndex lam C → BellLabel) ×
    (TargetCCZIndex lam C → UseDecodedRecord) × Qubits C.outW.length

/-- Extend the strict gate-indexed tables to the fixed-window pad
refinement. Values outside the relevant gate kind are unused. -/
noncomputable def TargetStrictDecodedTape.padRefinement {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (order : (TargetCCZIndex lam C × Fin 3) → Bool) : TargetPadRefinement lam C where
  hadamard i := if h : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false then d.1 ⟨i,h⟩ else default
  ccz i := if h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false then d.2.1 ⟨i,h⟩ else default
  order i g := if h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false then order (⟨i,h⟩,g) else false

theorem TargetStrictDecodedTape.padRefinement_hadamard {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (order : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetHadamardIndex lam C) : (d.padRefinement order).hadamard i.val = d.1 i := by
  simp only [padRefinement,dif_pos i.property]

theorem TargetStrictDecodedTape.padRefinement_ccz {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (order : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetCCZIndex lam C) : (d.padRefinement order).ccz i.val = d.2.1 i := by
  simp only [padRefinement,dif_pos i.property]

theorem TargetStrictDecodedTape.padRefinement_order {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (order : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetCCZIndex lam C) (g : Fin 3) : (d.padRefinement order).order i.val g = order (i,g) := by
  simp only [padRefinement,dif_pos i.property]

/-- At every actual CCZ gate, the private-order reindex exposes exactly
the common fixed physical selector used in the ciphertext operator. -/
theorem TargetStrictDecodedTape.reindexed_member {lam : ℕ} {C : TargetCircuit}
    (d : TargetStrictDecodedTape lam C) (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetCCZIndex lam C) (g : Fin 3) :
    let logical := (d.padRefinement (fun _ => false)).ccz
    let e := targetCCZOrderSelectorsEquiv lam C logical
    targetRefinedCCZMember (d.padRefinement (e.symm selected)) i.val g = selected (i,g) := by
  intro logical e
  change xor (useDecodedBit ((d.padRefinement (e.symm selected)).ccz i.val).2.2 g)
    ((d.padRefinement (e.symm selected)).order i.val g) = selected (i,g)
  rw [d.padRefinement_order (e.symm selected) i g,d.padRefinement_ccz (e.symm selected) i]
  have h := congrFun (e.apply_symm_apply selected) (i,g)
  change xor (useDecodedBit (logical i.val).2.2 g) (e.symm selected (i,g)) = selected (i,g) at h
  rw [show logical i.val = d.2.1 i from d.padRefinement_ccz (fun _ => false) i] at h
  exact h

private theorem nativeUseDecoded_eq_of_labels {b d : UseDecodedRecord}
    (h : ∀ s : Fin 10, nativeUseLabel b (nativeUseLayerGroup s) = nativeUseLabel d (nativeUseLayerGroup s)) : b = d := by
  apply Prod.ext
  · funext j
    fin_cases j
    · exact h 0
    · exact h 2
    · exact h 4
    · exact h 9
  · apply Prod.ext
    · funext j
      fin_cases j
      · exact h 3
      · exact h 6
      · exact h 8
    · exact Prod.ext (h 1) (Prod.ext (h 5) (h 7))

private theorem targetRoundNativeAccept_reindex {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    {r s : Option TargetReadRound} (e : r = s) (word : NativeMeasuredWord (targetRoundPadWidth v r)) :
    word ∈ targetRoundNativeAccept π b output r ↔
      Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) e) word ∈ targetRoundNativeAccept π b output s := by
  cases e
  rfl

/-- At a fixed complete table of clear words every compatible strict
refinement has exactly the same accepted H, CCZ and terminal records.
The hidden orders can differ and do not enter this decoding identity. -/
theorem targetStrictDecodedTape_eq_of_words {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b d : TargetStrictDecodedTape lam C)
    (order order' : (TargetCCZIndex lam C × Fin 3) → Bool)
    (word : ∀ k, NativeMeasuredWord (targetReadPadWidth v lam C k))
    (hb : ∀ k, k < (targetReadRounds lam C).length →
      word k ∈ targetRoundNativeAccept π (b.padRefinement order) b.2.2 ((targetReadRounds lam C)[k]?))
    (hd : ∀ k, k < (targetReadRounds lam C).length →
      word k ∈ targetRoundNativeAccept π (d.padRefinement order') d.2.2 ((targetReadRounds lam C)[k]?)) : b = d := by
  have hClipped (k : ℕ) {r : TargetReadRound} (h : (targetReadRounds lam C)[k]? = some r) :
      let w := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) h) (word k)
      w ∈ targetRoundNativeAccept π (b.padRefinement order) b.2.2 (some r) ∧
        w ∈ targetRoundNativeAccept π (d.padRefinement order') d.2.2 (some r) := by
    intro w
    have hk := (List.getElem?_eq_some_iff.mp h).choose
    exact ⟨(targetRoundNativeAccept_reindex π _ _ h (word k)).mp (hb k hk),
      (targetRoundNativeAccept_reindex π _ _ h (word k)).mp (hd k hk)⟩
  apply Prod.ext
  · funext i
    cases hGate : (compiledTargetWord lam C)[i.val] with
    | h wire =>
      let k := targetReadGateStart lam C i.val.val
      have h := targetReadRound_hadamard lam C i.val wire hGate
      obtain ⟨hB,hD⟩ := hClipped k h
      let w := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) h) (word k)
      simp only [targetRoundNativeAccept,dif_pos i.val.isLt] at hB hD
      rw [b.padRefinement_hadamard order i] at hB
      rw [d.padRefinement_hadamard order' i] at hD
      let one (f : BellLabel) : UseDecodedRecord := (fun _ => f,default)
      have eB := (nativeUseGroupAcceptSet_mem_iff_decode v π (one (b.1 i)) (.hadamard 0) w).mp hB
      have eD := (nativeUseGroupAcceptSet_mem_iff_decode v π (one (d.1 i)) (.hadamard 0) w).mp hD
      exact Option.some.inj (eB.symm.trans eD)
    | ccz a c e =>
      have hi := i.property
      rw [hGate,PhysicalEmitter.gateTag] at hi
      contradiction
  · apply Prod.ext
    · funext i
      cases hGate : (compiledTargetWord lam C)[i.val] with
      | h wire =>
        have hi := i.property
        rw [hGate,PhysicalEmitter.gateTag] at hi
        exact (hi rfl).elim
      | ccz a c e =>
        apply nativeUseDecoded_eq_of_labels
        intro s
        let k := targetReadGateStart lam C i.val.val+s.val
        have h := targetReadRound_ccz lam C i.val a c e s hGate
        obtain ⟨hB,hD⟩ := hClipped k h
        let w := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) h) (word k)
        simp only [targetRoundNativeAccept,dif_pos i.val.isLt] at hB hD
        rw [b.padRefinement_ccz order i] at hB
        rw [d.padRefinement_ccz order' i] at hD
        have eB := (nativeUseGroupAcceptSet_mem_iff_decode v π (b.2.1 i) (nativeUseLayerGroup s) w).mp hB
        have eD := (nativeUseGroupAcceptSet_mem_iff_decode v π (d.2.1 i) (nativeUseLayerGroup s) w).mp hD
        exact Option.some.inj (eB.symm.trans eD)
    · funext i
      let j := Fin.cast (targetTerminalWires_length lam C).symm i
      let k := targetReadGateStart lam C (compiledTargetWord lam C).length+j.val
      have h := targetReadRound_terminal lam C j
      obtain ⟨hB,hD⟩ := hClipped k h
      have hi : j.val < C.outW.length := i.isLt
      simp only [targetRoundNativeAccept,dif_pos hi,strictUseMeasurementWords,Finset.mem_filter,Finset.mem_univ,true_and]
        at hB hD
      exact Option.some.inj (hB.symm.trans hD)

end QSampVerif
