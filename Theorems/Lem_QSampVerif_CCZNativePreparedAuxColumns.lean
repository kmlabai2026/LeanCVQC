import Theorems.Lem_QSampVerif_CCZNativePreparedAuxChart
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourColumns
import Theorems.Lem_QSampVerif_ProtocolPreparedBinaryGadget

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 5300000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection PauliBinary
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

abbrev AuxRoster := Σ j : Fin (cczGlobalJobs depth before after).length,
  Fin ((cczGlobalJobs depth before after)[j].realCopies depth)

private abbrev Word (n : ℕ) := Fin n → ZMod 2

def auxRootColumn (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) (x : Qubits ambient) : ℂ :=
  let F := P.fourRosterReplay gates reports hDigits hSlots
  forestColumn F.originalWirePlacement F.preparedLeaf (auxRoot (before := before) (after := after) node a) x

def auxOriginalOrder (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) : Bool :=
  (P.fourRosterReplay gates reports hDigits hSlots).originalJobSecret (auxJob (before := before) (after := after) node a)

private theorem auxRootColumn_basic (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) (x : Qubits ambient)
    (hCCZ : a.kind ≠ .ccz) (hCNOT : a.kind ≠ .cnotPair) :
    P.auxRootColumn gates reports hDigits hSlots node a x =
      flatRootColumn a.kind v depth P.π (P.auxRootBank node a) (P.auxOriginalOrder gates reports hDigits hSlots node a)
        (P.auxRootWord node a x) := by
  exact FourRosterReplay.preparedRoot_onBits (P.fourRosterReplay gates reports hDigits hSlots)
    (auxRoot (before := before) (after := after) node a).1 (auxRoot (before := before) (after := after) node a).2
    a.kind (auxJob_kind node a) hCCZ hCNOT x

private theorem auxRootReport (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) (r : Fin a.kind.logicalWires)
    (x : Qubits ambient) :
    a.kind.resourceReportEquiv v (bitsEquiv _ ((bitsEquiv _).symm (P.auxRootWord node a x))) r =
      P.auxPacketBasis node x (a.nodePacket r) := by
  funext p
  rw [flatRootColumn_vec,P.auxRootWord_packet]
  rfl

/-- A zero auxiliary root loaded from the original Four ledger is the
native zero packet on that job's exact physical address and key. -/
theorem auxRootColumn_zero (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (j : Fin 138) (x : Qubits ambient) :
    let a : CCZPreparedAuxJob := .inl j
    let packet := a.nodePacket (0 : Fin 1)
    P.auxRootColumn gates reports hDigits hSlots node a x =
      cipherBasis v (PreparationTreeKind.reportPerm v P.π) (P.originalPacketPad (.inr (node,packet)) hDigits)
        false (P.auxPacketBasis node x packet) := by
  intro a packet
  have hPacket := P.auxRootPad node a hDigits (0 : Fin 1)
  have hReport := P.auxRootReport node a (0 : Fin 1) x
  have hCCZ : a.kind ≠ .ccz := (by decide : PreparationTreeKind.zero ≠ .ccz)
  have hCNOT : a.kind ≠ .cnotPair := (by decide : PreparationTreeKind.zero ≠ .cnotPair)
  rw [P.auxRootColumn_basic gates reports hDigits hSlots node a x hCCZ hCNOT]
  unfold flatRootColumn
  let pad := distillationReplayKey (PreparationTreeKind.zero.distillationOrientation v)
    (terminalDistillationLeaves (P.auxRootBank node a)) 0 depth
  let bits := (bitsEquiv (PreparationTreeKind.zero.resourceRows v)).symm (P.auxRootWord node a x)
  change (wordPadMatrix pad *ᵥ PreparationTreeKind.zero.plainResourceColumn v _ P.π) bits = _
  rw [PreparationTreeKind.wordPad_plainResourceColumn_zero,PreparationTreeKind.binaryResourcePads_replayed]
  exact congrArg₂ (fun k b => cipherBasis v (PreparationTreeKind.reportPerm v P.π) k false b) hPacket.symm hReport

/-- A plus auxiliary root loaded from the original Four ledger has the
same authenticated native plus amplitude and original row. -/
theorem auxRootColumn_plus (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (j : Fin 24) (x : Qubits ambient) :
    let a : CCZPreparedAuxJob := .inr (.inl j)
    let packet := a.nodePacket (0 : Fin 1)
    P.auxRootColumn gates reports hDigits hSlots node a x =
      encrypt (PreparationTreeKind.reportPerm v P.π) (P.originalPacketPad (.inr (node,packet)) hDigits)
        (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false)) (P.auxPacketBasis node x packet) () := by
  intro a packet
  have hPacket := P.auxRootPad node a hDigits (0 : Fin 1)
  have hReport := P.auxRootReport node a (0 : Fin 1) x
  have hCCZ : a.kind ≠ .ccz := (by decide : PreparationTreeKind.plus ≠ .ccz)
  have hCNOT : a.kind ≠ .cnotPair := (by decide : PreparationTreeKind.plus ≠ .cnotPair)
  rw [P.auxRootColumn_basic gates reports hDigits hSlots node a x hCCZ hCNOT]
  unfold flatRootColumn
  let pad := distillationReplayKey (PreparationTreeKind.plus.distillationOrientation v)
    (terminalDistillationLeaves (P.auxRootBank node a)) 0 depth
  let bits := (bitsEquiv (PreparationTreeKind.plus.resourceRows v)).symm (P.auxRootWord node a x)
  change (wordPadMatrix pad *ᵥ PreparationTreeKind.plus.plainResourceColumn v _ P.π) bits = _
  rw [PreparationTreeKind.wordPad_plainResourceColumn_plus,PreparationTreeKind.binaryResourcePads_replayed]
  exact congrArg₂ (fun k b => encrypt (PreparationTreeKind.reportPerm v P.π) k
    (encodeWithTraps v (fun q (_ : Unit) => QAlgorithms.hadamard q false)) b ()) hPacket.symm hReport

/-- The two original authenticated H endpoints remain one prepared
Bell resource with the exact native replay keys. -/
theorem auxRootColumn_hadamard (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (j : Fin 67) (x : Qubits ambient) :
    let a : CCZPreparedAuxJob := .inr (.inr (.inl j))
    let packet (r : Fin 2) := a.nodePacket r
    P.auxRootColumn gates reports hDigits hSlots node a x =
      encryptedHadamardResource v (PreparationTreeKind.reportPerm v P.π)
        (P.originalPacketPad (.inr (node,packet 0)) hDigits) (P.originalPacketPad (.inr (node,packet 1)) hDigits)
        (P.auxPacketBasis node x (packet 0)) (P.auxPacketBasis node x (packet 1)) := by
  intro a packet
  have hKey (r : Fin 2) := P.auxRootPad node a hDigits r
  have hReport (r : Fin 2) := P.auxRootReport node a r x
  have hCCZ : a.kind ≠ .ccz := (by decide : PreparationTreeKind.hadamard ≠ .ccz)
  have hCNOT : a.kind ≠ .cnotPair := (by decide : PreparationTreeKind.hadamard ≠ .cnotPair)
  rw [P.auxRootColumn_basic gates reports hDigits hSlots node a x hCCZ hCNOT]
  unfold flatRootColumn
  let pad := distillationReplayKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (terminalDistillationLeaves (P.auxRootBank node a)) 0 depth
  let bits := (bitsEquiv (PreparationTreeKind.hadamard.resourceRows v)).symm (P.auxRootWord node a x)
  change (wordPadMatrix pad *ᵥ PreparationTreeKind.hadamard.plainResourceColumn v _ P.π) bits = _
  rw [PreparationTreeKind.wordPad_plainResourceColumn_hadamard,PreparationTreeKind.binaryResourcePads_replayed]
  let key : RegisterKeys v 2 := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (P.auxRootBank node a) 0 depth
  let word : RegisterBasis v 2 := PreparationTreeKind.hadamard.resourceReportEquiv v (bitsEquiv _ bits)
  have hk (r : Fin 2) : key r = P.originalPacketPad (.inr (node,packet r)) hDigits := (hKey r).symm
  have hw (r : Fin 2) : word r = P.auxPacketBasis node x (packet r) := hReport r
  change encryptedHadamardResource v (PreparationTreeKind.reportPerm v P.π) (key 0) (key 1) (word 0) (word 1) = _
  rw [hk 0,hk 1,hw 0,hw 1]

private theorem decoratedRootColumn_cast {a : PreparationTreeKind} (h : a = .cnotPair)
    (π : Equiv.Perm (Fin (3*7^v))) (bank : List (Str × List Str)) (order : Bool) (word : Qubits (a.resourceRows v)) :
    (wordPadMatrix (distillationReplayKey (a.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth) *ᵥ
      a.plainResourceColumn v order π)
        (FourRosterReplay.terminalPullback v (congrArg (fun k => k.resourceRows v) h.symm) ((bitsEquiv _).symm word)) =
    (wordPadMatrix (distillationReplayKey (PreparationTreeKind.cnotPair.distillationOrientation v)
      (terminalDistillationLeaves bank) 0 depth) *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order π)
      ((gadgetTerminalLayer v).pullback ((bitsEquiv (PreparationTreeKind.cnotPair.resourceRows v)).symm
        (fun r => word (Fin.cast (congrArg (fun k => k.resourceRows v) h.symm) r)))) := by
  subst a
  rfl

/-- Both routed CNOT alternatives in an original node come from the same
actual Four resource. The physical terminal dressing and native packet
keys are included in the two independent authenticated member columns. -/
theorem auxRootColumn_cnotPair (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (j : Fin 42) (x : Qubits ambient) :
    let a : CCZPreparedAuxJob := .inr (.inr (.inr j))
    let packet (e : GadgetEndpoint 2) := a.nodePacket (PreparationTreeKind.cnotGadgetEndpoints e)
    let order := P.auxOriginalOrder gates reports hDigits hSlots node a
    P.auxRootColumn gates reports hDigits hSlots node a x =
      ∏ m : Bool, indexedCipherColumn (PreparationTreeKind.reportPerm v P.π)
        (fun e : GadgetMemberEndpoint 2 => P.originalPacketPad (.inr (node,packet ((m,e.1),e.2))) hDigits)
        (decoratedRoutedMember (m ^^ order) 0 1)
        (fun e => P.auxPacketBasis node x (packet ((m,e.1),e.2))) := by
  intro a packet order
  let F := P.fourRosterReplay gates reports hDigits hSlots
  let addr := auxRoot (before := before) (after := after) node a
  let hKind : (cczGlobalJobs depth before after)[addr.1] = .cnotPair := auxJob_kind node a
  let bank := P.auxRootBank node a
  let word : Qubits (PreparationTreeKind.cnotPair.resourceRows v) := P.auxRootWord node a x
  let basePad := distillationReplayKey (PreparationTreeKind.cnotPair.distillationOrientation v)
    (terminalDistillationLeaves bank) 0 depth
  let flat := (bitsEquiv (PreparationTreeKind.cnotPair.resourceRows v)).symm word
  have hColumn : P.auxRootColumn gates reports hDigits hSlots node a x =
      (wordPadMatrix basePad *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order P.π)
        ((gadgetTerminalLayer v).pullback flat) := by
    unfold auxRootColumn forestColumn FourRosterReplay.preparedLeaf
    dsimp only
    have hNo : (cczGlobalJobs depth before after)[addr.1] ≠ .ccz := fun h => by rw [hKind] at h; nomatch h
    rw [dif_pos hKind,if_neg hNo,if_neg hNo]
    exact decoratedRootColumn_cast hKind P.π bank order _
  rw [hColumn,PreparationTreeKind.wordPad_plainResourceColumn_decoratedPair]
  apply Finset.prod_congr rfl
  intro m _
  apply congrArg₂ (fun pads r => indexedCipherColumn (PreparationTreeKind.reportPerm v P.π)
    pads (decoratedRoutedMember (m ^^ order) 0 1) r)
  · funext e
    let r := PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2)
    have h := P.auxRootPad node a hDigits r
    rw [PreparationTreeKind.binaryResourcePads_replayed]
    exact h.symm
  · funext e p
    have hWord : bitsEquiv (PreparationTreeKind.cnotPair.resourceRows v) flat = word :=
      (bitsEquiv (PreparationTreeKind.cnotPair.resourceRows v)).apply_symm_apply word
    rw [hWord]
    change packetBit (P.auxRootWord node a x (a.kind.flattenedResource v
      (PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2),p))) = _
    let r : Fin a.kind.logicalWires := PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2)
    exact congrArg packetBit (P.auxRootWord_packet node a r p x)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
