import Theorems.Lem_QSampVerif_RSPMBQCInputModeLaw
import Theorems.Lem_QSampVerif_RSPMBQCSharedReplay
import Theorems.Lem_QSampVerif_MBQCCopyStart
import Theorems.Lem_QSampVerif_RSPFreshScratch

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCPadWord
open scoped Matrix Classical

noncomputable section

/-- The compact register consists of the chronological data bank and its
clean workspace. This is the per-wire input of the honest native tail. -/
def inputKet (plans : List MBQCCopyPlan) (keys : List Key) {n : ℕ} (q : Fin n) : Bool → ℂ :=
  if q.val < mbqcPlanVertices plans then
    let key := keys.getD q.val (0,0)
    let mode := (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD q.val .computational
    padXT key.1 key.2 *ᵥ mode.plain
  else Pi.single false 1

private theorem zeroState_product {n : ℕ} (x : Qubits n) :
    zeroState n x = ∏ q, (Pi.single false (1 : ℂ) : Bool → ℂ) (x q) := by
  by_cases h : x = fun _ => false
  · rw [h]
    simp [zeroState]
  · obtain ⟨q,hq⟩ : ∃ q, x q ≠ false := by simpa only [funext_iff,not_forall] using h
    rw [zeroState,if_neg h,Finset.prod_eq_zero (Finset.mem_univ q) (by simp [Pi.single_eq_of_ne hq])]

/-- The post-Bell keyed data vector and the fresh zero workspace equal
the local physical input expected by the placed copy programs. -/
theorem appendZeroState_inputKet {r : ℕ} [NeZero r] (log : RSPAttemptLog) (plans : List MBQCCopyPlan)
    (hKeep : r*r ≤ log.retained.length) (hM : mbqcPlanVertices plans ≤ r*r) (keyTape : Str) (q : ℕ)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
        ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice) :
    let m := mbqcPlanVertices plans
    appendZeroState (rspMBQCPaddedInput log m keyTape) q =
      TrapCopy.wireProduct (inputKet plans (rspMBQCKeyList log m keyTape)) := by
  let m := mbqcPlanVertices plans
  let keys := rspMBQCKeyList log m keyTape
  let mode (i : Fin m) := (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational
  change appendZeroState (rspMBQCPaddedInput log m keyTape) q = _
  rw [rspMBQCPaddedInput_modes log hKeep hM mode keyTape hModes]
  funext x
  simp only [appendZeroState,TrapCopy.wireProduct,Fin.prod_univ_add,zeroState_product]
  change (∏ i : Fin m, _) * (∏ i : Fin q, _) = _
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have h : (Fin.castAdd q i).val < mbqcPlanVertices plans := i.isLt
    rw [inputKet,if_pos h]
    rfl
  · apply Finset.prod_congr rfl
    intro i _
    have h : ¬ (Fin.natAdd (mbqcPlanVertices plans) i).val < mbqcPlanVertices plans := by simp
    rw [inputKet,if_neg h]
    rfl

theorem bank_data {n : ℕ} (plans : List MBQCCopyPlan) (work : ℕ)
    (hData : mbqcPlanVertices plans ≤ work) (hWork : work + mbqcPlanVertices plans*7 ≤ n)
    (i : Fin (dimensions plans).length) (r : Fin (dimensions plans)[i].1) (c : Fin (dimensions plans)[i].2) :
    let copies := dimensions plans
    let bank := MBQCCopyBanks.bank 0 work copies (Nat.zero_add _ ▸ hData) hWork
    let L : MBQCQuantumGrid copies[i].1 copies[i].2 (MBQCSharedRecords.logWidth copies i) := MBQCQuantumGrid.affine copies[i].1 copies[i].2
    (bank i (L.data (r,c))).val = mbqcPlanVertices (plans.take i.val)+c.val*copies[i].1+r.val ∧
      (bank i (L.data (r,c))).val < mbqcPlanVertices plans := by
  intro copies bank L
  have hi : (L.data (r,c)).val < copies[i].vertices := (MBQCQuantumGrid.vertexEquiv copies[i].1 copies[i].2 (r,c)).isLt
  have hc := (MBQCCopyBanks.count_after copies i).symm ▸
    (show mbqcVertexCount (copies.take (i.val+1)) ≤ mbqcVertexCount copies from by
      simp only [mbqcVertexCount,List.map_take]
      have hSplit := List.take_append_drop (i.val+1) (copies.map MBQCDimensions.vertices)
      conv_rhs => rw [← hSplit,List.sum_append]
      omega)
  have hValue : (bank i (L.data (r,c))).val = mbqcVertexCount (copies.take i.val)+(L.data (r,c)).val := by
    have hv := MBQCCopyBanks.bank_val 0 work copies (show 0+mbqcVertexCount copies ≤ work from Nat.zero_add _ ▸ hData)
      hWork i (L.data (r,c))
    rw [if_pos hi] at hv
    exact hv.trans (congrArg (· + (L.data (r,c)).val) (Nat.zero_add _))
  constructor
  · rw [hValue]
    have hOff : mbqcVertexCount (copies.take i.val) = mbqcPlanVertices (plans.take i.val) := by
      simp only [mbqcVertexCount,mbqcPlanVertices,copies,dimensions,List.map_take]
    rw [hOff]
    change mbqcPlanVertices (plans.take i.val)+(r.val+copies[i].1*c.val) = _
    rw [Nat.mul_comm c.val]
    omega
  · rw [hValue]
    change _ < mbqcVertexCount copies
    omega

/-- The data ket in each physical copy agrees with its own chronological
replay key, and every native outgoing message port starts at zero. -/
theorem local_inputKet {n : ℕ} (plans : List MBQCCopyPlan) (start work : ℕ)
    (hData : mbqcPlanVertices plans ≤ work) (hWork : work + mbqcPlanVertices plans*7 ≤ n)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (full : Transcript)
    (i : Fin (dimensions plans).length) :
    let copies := dimensions plans
    let bank := MBQCCopyBanks.bank 0 work copies (Nat.zero_add _ ▸ hData) hWork
    let L : MBQCQuantumGrid copies[i].1 copies[i].2 (MBQCSharedRecords.logWidth copies i) := MBQCQuantumGrid.affine copies[i].1 copies[i].2
    let B := replay plans start keys mask V x full i
    let ket := inputKet plans keys ∘ bank i
    let pi : Fin plans.length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
    (∀ r c, ket (L.data (r,c)) = padXT (B.initial r.val c.val).1 (B.initial r.val c.val).2 *ᵥ
      (RSPCopyShape.inputMode plans[pi].shape.trapColor r.val c.val).plain) ∧
    ∀ r c j, ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ) := by
  intro copies bank L B ket pi
  constructor
  · intro r c
    obtain ⟨hAt,hV⟩ := bank_data plans work hData hWork i r c
    have hRows : copies[i].1 = plans[pi].shape.rows := by
      change ((plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt).1 = _
      rw [List.getElem_map]
      rfl
    have hCols : copies[i].2 = plans[pi].shape.columns := by
      change ((plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt).2 = _
      rw [List.getElem_map]
      rfl
    have hMode := rspCopyModes_at_plan plans pi (Fin.cast hRows r) (Fin.cast hCols c)
    have hMode' : (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD
        (mbqcPlanVertices (plans.take i.val)+c.val*copies[i].1+r.val) .computational =
        RSPCopyShape.inputMode plans[pi].shape.trapColor r.val c.val := by
      exact (congrArg (fun width => (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD
        (mbqcPlanVertices (plans.take i.val)+c.val*width+r.val) .computational) hRows).trans
        (by simpa only [Fin.val_cast] using hMode)
    have hKey : B.initial r.val c.val = keys.getD (mbqcPlanVertices (plans.take i.val)+c.val*copies[i].1+r.val) (0,0) := by
      change ((copy plans start i).layout.replay (copy plans start i).choice keys mask V x full).initial r.val c.val = _
      rw [copy_info]
      exact congrArg (fun width => keys.getD (mbqcPlanVertices (plans.take i.val)+c.val*width+r.val) (0,0)) hRows.symm
    change inputKet plans keys (bank i (L.data (r,c))) = _
    rw [inputKet,if_pos hV,hAt,hKey,hMode']
  · intro r c j
    have hW : ¬ (L.work ((r,c),j)).val < copies[i].vertices := by
      change ¬ (_ + _) < copies[i].2 * copies[i].1
      omega
    have hOut : ¬ (bank i (L.work ((r,c),j))).val < mbqcPlanVertices plans := by
      have hv := MBQCCopyBanks.bank_val 0 work copies (show 0+mbqcVertexCount copies ≤ work from Nat.zero_add _ ▸ hData)
        hWork i (L.work ((r,c),j))
      rw [if_neg hW] at hv
      change (bank i (L.work ((r,c),j))).val = _ at hv
      omega
    change inputKet plans keys (bank i (L.work ((r,c),j))) = _
    exact if_neg hOut

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
