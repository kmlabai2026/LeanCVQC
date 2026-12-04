import Theorems.Lem_QSampVerif_RSPNativeMarkedRun
import Theorems.Lem_QSampVerif_RSPMarkedDefectPayload
import Theorems.Lem_QSampVerif_NativeWireGather

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- Only the two uniform private formatting outputs feed this transfer.
Their flags, chosen family, and source ciphertext remain in their own records. -/
structure MarkedFormatterPorts (extra : ℕ) where
  defect : Fin 36 ↪ Fin extra
  continuation : Fin 54 ↪ Fin extra
  disjoint : ∀ i j, defect i ≠ continuation j

namespace MarkedFormatterPorts

private def source {extra : ℕ} (S : MarkedFormatterPorts extra) : (Fin 36 ⊕ Fin 54) ↪ Fin extra :=
  ⟨Sum.elim S.defect S.continuation, by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (S.defect.injective h)
    · exact (S.disjoint _ _ h).elim
    · exact (S.disjoint _ _ h.symm).elim
    · exact congrArg Sum.inr (S.continuation.injective h)⟩

private def target (n : ℕ) : (Fin 36 ⊕ Fin 54) ↪ Fin (width n) :=
  let out : (Fin 36 ⊕ Fin 54) → Fin (width n) := Sum.elim
    (fun j => (NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm j))) ((NativeMarkedKeepLayout.continuation n).record)
  ⟨out, by
    intro a b h
    cases a with
    | inl j =>
      cases b with
      | inl k =>
        have hs := Sum.inr.inj ((NativeMarkedKeepLayout.defect n).record.injective h)
        exact congrArg Sum.inl (markedDefectPayloadIndex.symm.injective hs)
      | inr k =>
        have hLeft : ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm j))).val < regularTagWidth n + 37 := by
          change regularTagWidth n + (defectRecordIndex.symm (.inr (markedDefectPayloadIndex.symm j))).val < _
          exact Nat.add_lt_add_left (defectRecordIndex.symm _).isLt _
        have hRight : regularTagWidth n + 87 ≤ ((NativeMarkedKeepLayout.continuation n).record k).val := by
          change regularTagWidth n + 87 ≤ regularTagWidth n + 87 + k.val
          omega
        have he := congrArg Fin.val h
        change ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm j))).val = ((NativeMarkedKeepLayout.continuation n).record k).val at he
        omega
    | inr j =>
      cases b with
      | inr k => exact congrArg Sum.inr ((NativeMarkedKeepLayout.continuation n).record.injective h)
      | inl k =>
        have hLeft : regularTagWidth n + 87 ≤ ((NativeMarkedKeepLayout.continuation n).record j).val := by
          change regularTagWidth n + 87 ≤ regularTagWidth n + 87 + j.val
          omega
        have hRight : ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm k))).val < regularTagWidth n + 37 := by
          change regularTagWidth n + (defectRecordIndex.symm (.inr (markedDefectPayloadIndex.symm k))).val < _
          exact Nat.add_lt_add_left (defectRecordIndex.symm _).isLt _
        have he := congrArg Fin.val h
        change ((NativeMarkedKeepLayout.continuation n).record j).val = ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm k))).val at he
        omega⟩

def layout {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) :
    NativeWireGather.Layout (arenaWidth n rounds extra) 90 90 where
  input := (finSumFinEquiv.symm.toEmbedding.trans S.source).trans (arenaTail n rounds extra)
  output := (finSumFinEquiv.symm.toEmbedding.trans (target n)).trans (attemptPlacement n rounds extra i)
  disjoint a b h := arenaTail_off_attempt n rounds extra i (S.source (finSumFinEquiv.symm a))
    ⟨target n (finSumFinEquiv.symm b), h.symm⟩
  route := some

theorem output_cases {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) (j : Fin 90) :
    (∃ q, (S.layout i).output j = attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) ∨
    (∃ q, (S.layout i).output j = attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.continuation n).record q)) := by
  rcases hq : (finSumFinEquiv.symm j : Fin 36 ⊕ Fin 54) with q | q
  · refine Or.inl ⟨markedDefectPayloadIndex.symm q,?_⟩
    change attemptPlacement n rounds extra i (target n (finSumFinEquiv.symm j)) = _
    rw [hq]
    rfl
  · refine Or.inr ⟨q,?_⟩
    change attemptPlacement n rounds extra i (target n (finSumFinEquiv.symm j)) = _
    rw [hq]
    rfl

theorem output_off_outcome {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (j : Fin 90) (w : NativeMarkedOutcome.Wire) :
    (S.layout i).output j ≠ attemptPlacement n rounds extra i (outcome n w) := by
  intro h
  obtain ⟨q,hq⟩ | ⟨q,hq⟩ := S.output_cases i j
  · exact defect_payload_off_outcome n q w ((attemptPlacement n rounds extra i).injective (hq.symm.trans h))
  · exact continuation_record_off_outcome n q w ((attemptPlacement n rounds extra i).injective (hq.symm.trans h))

/-- The diagnosis and continuation transfers address only the local
record banks, so they preserve the whole current extraction chart. -/
theorem output_off_chart {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) (j : Fin 90) :
    (S.layout i).output j ∉ Set.range ((NativeMarkedKeepLayout.defect n).data.trans
      (attemptPlacement n rounds extra i)) := by
  rintro ⟨k,hk⟩
  have he : (NativeMarkedKeepLayout.defect n).data k = target n (finSumFinEquiv.symm j) :=
    (attemptPlacement n rounds extra i).injective hk
  rcases hq : (finSumFinEquiv.symm j : Fin 36 ⊕ Fin 54) with a | a
  · rw [hq] at he
    exact (NativeMarkedKeepLayout.defect n).recordOff _ ⟨k,he⟩
  · rw [hq] at he
    exact (NativeMarkedKeepLayout.continuation n).recordOff a ⟨k,he⟩

/-- A fixed-size reversible transfer installs the exact formatter records
on the two native dispatcher layouts of the current attempt. -/
def circuit {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) : Layered (arenaWidth n rounds extra) :=
  NativeWireGather.circuit (S.layout i)

theorem circuit_size_le {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) :
    numInstr (S.circuit (n := n) i) ≤ 90 := NativeWireGather.circuit_numInstr_le _

/-- The same transfer on arbitrary amplitudes preserves each basis fiber's
weight and moves the old record as an exact reversible basis permutation. -/
theorem circuit_apply {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (ψ : QState (arenaWidth n rounds extra)) (x : Qubits (arenaWidth n rounds extra)) :
    runLayered (S.circuit i) ψ (NativeWireGather.gatherBasis (S.layout i) x) = ψ x := by
  rw [circuit, NativeWireGather.run_circuit, NativeWireGather.gatherBasis_involution]

theorem formatter_keeps_tail {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (x : Qubits (arenaWidth n rounds extra)) (j : Fin extra) :
    NativeWireGather.gatherBasis (S.layout i) x (arenaTail n rounds extra j) = x (arenaTail n rounds extra j) := by
  apply NativeWireGather.gatherBasis_outside
  rintro ⟨k, hk⟩
  apply arenaTail_off_attempt n rounds extra i j
  exact ⟨target n (finSumFinEquiv.symm k), hk⟩

theorem gathered_records {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (x : Qubits (arenaWidth n rounds extra)) (measured : DefectSetting) (cont : MarkedContinuationSetting)
    (hZero : ∀ j, x ((S.layout (n := n) i).output j) = false)
    (hDefect : x ∘ arenaTail n rounds extra ∘ S.defect = markedDefectPayloadBits measured)
    (hCont : x ∘ arenaTail n rounds extra ∘ S.continuation = cont.record) :
    let y := NativeWireGather.gatherBasis (S.layout (n := n) i) x
    (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
        y (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) = defectRecordBit measured (.inr q)) ∧
      (y ∘ attemptPlacement n rounds extra i ∘ (NativeMarkedKeepLayout.continuation n).record = cont.record) := by
  let L := S.layout (n := n) i
  refine ⟨?_, ?_⟩
  · intro q
    let j := finSumFinEquiv (.inl (markedDefectPayloadIndex q) : Fin 36 ⊕ Fin 54)
    have hElem := NativeWireGather.gatherBasis_output L x j
    have hBlank : x (L.output j) = false := hZero j
    rw [hBlank, Bool.false_xor] at hElem
    have hIndex : finSumFinEquiv.symm j = (.inl (markedDefectPayloadIndex q) : Fin 36 ⊕ Fin 54) :=
      Equiv.symm_apply_apply _ _
    have hSrc : L.input j = arenaTail n rounds extra (S.defect (markedDefectPayloadIndex q)) := by
      change arenaTail n rounds extra (S.source (finSumFinEquiv.symm j)) = _
      rw [hIndex]
      rfl
    have hDst : L.output j = attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q)) := by
      change attemptPlacement n rounds extra i (target n (finSumFinEquiv.symm j)) = _
      rw [hIndex]
      change attemptPlacement n rounds extra i
        ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm (markedDefectPayloadIndex q)))) = _
      rw [Equiv.symm_apply_apply]
    have hRead := congrFun hDefect (markedDefectPayloadIndex q)
    change x (arenaTail n rounds extra (S.defect (markedDefectPayloadIndex q))) = _ at hRead
    rw [markedDefectPayloadBits, Equiv.symm_apply_apply] at hRead
    change NativeWireGather.gatherBasis L x (L.output j) = x (L.input j) at hElem
    rwa [hDst, hSrc, hRead] at hElem
  · funext q
    let j := finSumFinEquiv (.inr q : Fin 36 ⊕ Fin 54)
    have hElem := NativeWireGather.gatherBasis_output L x j
    have hBlank : x (L.output j) = false := hZero j
    rw [hBlank, Bool.false_xor] at hElem
    have hIndex : finSumFinEquiv.symm j = (.inr q : Fin 36 ⊕ Fin 54) := Equiv.symm_apply_apply _ _
    have hSrc : L.input j = arenaTail n rounds extra (S.continuation q) := by
      change arenaTail n rounds extra (S.source (finSumFinEquiv.symm j)) = _
      rw [hIndex]
      rfl
    have hDst : L.output j = attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.continuation n).record q) := by
      change attemptPlacement n rounds extra i (target n (finSumFinEquiv.symm j)) = _
      rw [hIndex]
      rfl
    have hRead := congrFun hCont q
    change x (arenaTail n rounds extra (S.continuation q)) = _ at hRead
    change NativeWireGather.gatherBasis L x (L.output j) = x (L.input j) at hElem
    rwa [hDst, hSrc, hRead] at hElem

theorem circuit_basis {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (x : Qubits (arenaWidth n rounds extra)) (measured : DefectSetting) (cont : MarkedContinuationSetting)
    (hZero : ∀ j, x ((S.layout (n := n) i).output j) = false)
    (hDefect : x ∘ arenaTail n rounds extra ∘ S.defect = markedDefectPayloadBits measured)
    (hCont : x ∘ arenaTail n rounds extra ∘ S.continuation = cont.record) :
    ∃ y, runLayered (S.circuit i) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
        y (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) = defectRecordBit measured (.inr q)) ∧
      (y ∘ attemptPlacement n rounds extra i ∘ (NativeMarkedKeepLayout.continuation n).record = cont.record) := by
  obtain ⟨hd, hc⟩ := S.gathered_records i x measured cont hZero hDefect hCont
  exact ⟨_, NativeWireGather.run_basis _ _, hd, hc⟩

end MarkedFormatterPorts

end QSampVerif.HNTest.NativeLabel
