import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedAfterBell
import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationPadRegroup

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeLabel.MarkedSourcePrepass
open scoped Classical

noncomputable section

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- Invert the literal retained computation labels and private pad bits
for an arbitrary long graph key at every original input slot. -/
def originalRSPGraphSeedTickets {m : ℕ} (mode : Fin m → Bool) (key : Fin m → Key) : Fin m → Ticket :=
  let E := nativeSourceComputationKeyTableRegroup mode
  E.symm (key,Classical.choice inferInstance)

theorem originalRSPGraphSeedTickets_key {m : ℕ} (mode : Fin m → Bool) (key : Fin m → Key) (j : Fin m) :
    let t := originalRSPGraphSeedTickets mode key j
    rspInitialPadKeyOfCoins (nativeSourceComputationTicketLabel (mode j) t) t.2 = key j := by
  intro t
  let E := nativeSourceComputationKeyTableRegroup mode
  let q := originalRSPGraphSeedTickets mode key
  have h := E.apply_symm_apply (key,Classical.choice inferInstance)
  have hTable : (E q).1 = key := congrArg Prod.fst h
  exact congrFun ((nativeSourceComputationKeyTableRegroup_key mode q).symm.trans hTable) j

theorem originalRSPGraphSeedTickets_axisReply {m : ℕ} (mode : Fin m → Bool) (key : Fin m → Key) (j : Fin m) :
    let t := originalRSPGraphSeedTickets mode key j
    let slot : RSPComputationMode := if mode j then .computational else .equatorial
    (slot.axis (bitsEquivFin 2 t.1.1),t.1.2) = nativeSourceComputationKeyAxisReply (mode j) (key j) :=
  nativeSourceComputationKeyTableRegroup_inverseAxisReply mode key (Classical.choice inferInstance) j

private def graphSeedBitIndex (m : ℕ) : Fin m × Fin 4 ≃ Fin (4*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 4))

/-- Place one inverse seed at the original consecutive four positions
for each actual graph input, in the precise verifier tape order. -/
def originalRSPGraphSeedWord {m : ℕ} (q : Fin m → Qubits 4) : Qubits (4*m) :=
  fun j => q ((graphSeedBitIndex m).symm j).1 ((graphSeedBitIndex m).symm j).2

/-- The independent four-bit seeds of the actual graph inputs occupy
the complete original packed tape, in its native chronological order. -/
def originalRSPGraphSeedWordEquiv (m : ℕ) : (Fin m → Qubits 4) ≃ Qubits (4*m) where
  toFun := originalRSPGraphSeedWord
  invFun word j bit := word (graphSeedBitIndex m (j,bit))
  left_inv table := by
    funext j bit
    unfold originalRSPGraphSeedWord
    dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv word := by
    funext i
    change word (graphSeedBitIndex m (((graphSeedBitIndex m).symm i).1,((graphSeedBitIndex m).symm i).2)) = word i
    rw [Prod.eta,Equiv.apply_symm_apply]

theorem originalRSPGraphSeedWord_field {m : ℕ} (q : Fin m → Qubits 4) (i : Fin m) :
    rspInitialPadSeedAt (List.ofFn (originalRSPGraphSeedWord q)) i.val = q i := by
  funext j
  let e := graphSeedBitIndex m
  have hIndex : (e (i,j)).val = 4*i.val+j.val := Nat.add_comm _ _
  change (List.ofFn (originalRSPGraphSeedWord q)).getD (4*i.val+j.val) false = q i j
  rw [← hIndex,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using (e (i,j)).isLt),List.getElem_ofFn]
  change q (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 = q i j
  rw [Equiv.symm_apply_apply]

private theorem originalGraphTapeBit {n : ℕ} (pre post : Str) (q : Qubits n) (i : Fin n) :
    (pre++List.ofFn q++post).getD (pre.length+i.val) false = q i := by
  rw [List.append_assoc,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
  have hi : i.val < (List.ofFn q).length := by simpa only [List.length_ofFn] using i.isLt
  have hAll : i.val < (List.ofFn q++post).length := by simp only [List.length_append]; omega
  rw [List.getD_eq_getElem _ _ hAll,List.getElem_append_left hi,List.getElem_ofFn]

/-- The later tape writes the original graph pad and sweep mask fields,
leaving the whole authenticated private roster after those fields. -/
def originalRSPGraphSeedLater (plans : List MBQCCopyPlan) (mode : Fin (mbqcPlanVertices plans) → Bool)
    (seed : Seed plans) (after : Str) : Str :=
  let tickets := originalRSPGraphSeedTickets mode seed.1
  List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2)) ++ List.ofFn seed.2 ++ after

/-- The inverse seed occupies exactly the two original graph tape
intervals before the unchanged later private roster. -/
theorem originalRSPGraphSeedLater_drop (plans : List MBQCCopyPlan) (mode : Fin (mbqcPlanVertices plans) → Bool)
    (seed : Seed plans) (after : Str) :
    (originalRSPGraphSeedLater plans mode seed after).drop (4*mbqcPlanVertices plans+mbqcPlanVertices plans) = after := by
  let prefixWord := List.ofFn (originalRSPGraphSeedWord (fun j => (originalRSPGraphSeedTickets mode seed.1 j).2))++List.ofFn seed.2
  change (prefixWord++after).drop (4*mbqcPlanVertices plans+mbqcPlanVertices plans) = after
  have hLen : prefixWord.length = 4*mbqcPlanVertices plans+mbqcPlanVertices plans := by
    simp only [prefixWord,List.length_append,List.length_ofFn]
  rw [← hLen,List.drop_append_length]

/-- Decode the actual private graph seed using the original source
first labels, raw graph seed bits, and original edge masks. -/
theorem originalRSPGraphSeed_of_tickets (plans : List MBQCCopyPlan) (mode : Fin (mbqcPlanVertices plans) → Bool)
    (tickets : Fin (mbqcPlanVertices plans) → Ticket) (mask : Fin (mbqcPlanVertices plans) → Bool)
    (pre after : Str) (log : RSPAttemptLog) :
    (∀ j : Fin (mbqcPlanVertices plans), (log.retained.reverse.map rspComputationLabel).getD j.val (.computational false) =
      nativeSourceComputationTicketLabel (mode j) (tickets j)) →
    originalRSPGraphSeed plans log (pre++List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++
      List.ofFn mask++after) pre.length = ((nativeSourceComputationKeyTableRegroup mode tickets).1,mask) := by
  intro hLabels
  let m := mbqcPlanVertices plans
  let key := originalRSPGraphSeedWord (fun j : Fin m => (tickets j).2)
  let tape := pre++List.ofFn key++List.ofFn mask++after
  have hKey : mbqcKeyTape tape pre.length m = List.ofFn key := by
    unfold mbqcKeyTape
    apply congrArg List.ofFn
    funext j
    rw [show tape = pre++List.ofFn key++(List.ofFn mask++after) from List.append_assoc _ _ _]
    exact originalGraphTapeBit pre (List.ofFn mask++after) key j
  have hMask (j : Fin m) : tape.getD (pre.length+4*m+j.val) false = mask j := by
    simpa only [tape,List.length_append,List.length_ofFn] using originalGraphTapeBit (pre++List.ofFn key) after mask j
  apply Prod.ext
  · funext j
    unfold originalRSPGraphSeed
    dsimp only
    rw [hKey,rspMBQCKeyList]
    have hj : j.val < ((List.range m).map (fun i => rspInitialPadKeyOfCoins
        ((log.retained.reverse.map rspComputationLabel).getD i (.computational false))
        (rspInitialPadSeedAt (List.ofFn key) i))).length := by
      simpa only [List.length_map,List.length_range] using j.isLt
    rw [List.getD_eq_getElem _ _ hj,List.getElem_map,List.getElem_range,hLabels]
    have hWord : rspInitialPadSeedAt (List.ofFn key) j.val = (tickets j).2 := originalRSPGraphSeedWord_field _ j
    rw [hWord]
    exact (congrFun (nativeSourceComputationKeyTableRegroup_key mode tickets) j).symm
  · exact funext hMask

/-- A protected source log with the inverse retained computation labels
and the original later bits decodes to exactly the prescribed long
keys and masks. The rest of the original private tape is arbitrary. -/
theorem originalRSPGraphSeed_inverse (plans : List MBQCCopyPlan) (mode : Fin (mbqcPlanVertices plans) → Bool)
    (seed : Seed plans) (pre after : Str) (log : RSPAttemptLog) :
    let tickets := originalRSPGraphSeedTickets mode seed.1
    (∀ j : Fin (mbqcPlanVertices plans), (log.retained.reverse.map rspComputationLabel).getD j.val (.computational false) =
      nativeSourceComputationTicketLabel (mode j) (tickets j)) →
    originalRSPGraphSeed plans log (pre++originalRSPGraphSeedLater plans mode seed after) pre.length = seed := by
  intro tickets hLabels
  have hKey := congrArg Prod.fst ((nativeSourceComputationKeyTableRegroup mode).apply_symm_apply
    (seed.1,Classical.choice inferInstance))
  change (nativeSourceComputationKeyTableRegroup mode tickets).1 = seed.1 at hKey
  simpa only [originalRSPGraphSeedLater,← List.append_assoc,hKey,Prod.eta] using
    originalRSPGraphSeed_of_tickets plans mode tickets seed.2 pre after log hLabels

end

end QSampVerif.HNTest.NativeMeasurement
