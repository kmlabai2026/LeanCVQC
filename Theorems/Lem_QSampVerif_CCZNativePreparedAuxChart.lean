import Theorems.Lem_QSampVerif_CCZNativeTreeOriginalLeafBank
import Theorems.Lem_QSampVerif_CCZNativeTreeRosterDisjoint

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 5250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

/-- The original independently prepared auxiliary jobs of one node,
before selecting a packet from a multi-packet resource. -/
abbrev CCZPreparedAuxJob := Fin 138 ⊕ (Fin 24 ⊕ (Fin 67 ⊕ Fin 42))

namespace CCZPreparedAuxJob

def kind : CCZPreparedAuxJob → PreparationTreeKind
  | .inl _ => .zero
  | .inr (.inl _) => .plus
  | .inr (.inr (.inl _)) => .hadamard
  | .inr (.inr (.inr _)) => .cnotPair

def packet : (a : CCZPreparedAuxJob) → Fin a.kind.logicalWires → CCZPreparedAuxPacket
  | .inl i, _ => .inl i
  | .inr (.inl i), _ => .inr (.inl i)
  | .inr (.inr (.inl i)), r => .inr (.inr (.inl (i,r)))
  | .inr (.inr (.inr i)), r => .inr (.inr (.inr (i,PreparationTreeKind.cnotGadgetEndpoints.symm r)))

def first (a : CCZPreparedAuxJob) : Fin a.kind.logicalWires :=
  ⟨0,by rcases a with a | (a | (a | a)) <;> decide +revert⟩

theorem packet_kind (a : CCZPreparedAuxJob) (r : Fin a.kind.logicalWires) : (a.packet r).kind = a.kind := by
  rcases a with a | (a | (a | a)) <;> rfl

theorem packet_row (a : CCZPreparedAuxJob) (r : Fin a.kind.logicalWires) : (a.packet r).packet.val = r.val := by
  rcases a with a | (a | (a | a))
  · have hr : r.val < 1 := r.isLt
    change 0 = r.val
    omega
  · have hr : r.val < 1 := r.isLt
    change 0 = r.val
    omega
  · rfl
  · exact congrArg Fin.val (Equiv.apply_symm_apply PreparationTreeKind.cnotGadgetEndpoints r)

theorem packet_sameJob (a : CCZPreparedAuxJob) (r : Fin a.kind.logicalWires) :
    (a.packet r).job = (a.packet a.first).job := by
  rcases a with a | (a | (a | a)) <;> rfl

def index (a : CCZPreparedAuxJob) : Fin cczDistillationNodeJobs.length :=
  (a.packet a.first).job

def nodePacket (a : CCZPreparedAuxJob) (r : Fin a.kind.logicalWires) : CCZNodeAuxPacket :=
  cczPreparedAuxPacketEquiv.symm (a.packet r)

theorem nodePacket_chart (a : CCZPreparedAuxJob) (r : Fin a.kind.logicalWires) :
    cczPreparedAuxPacketEquiv (a.nodePacket r) = a.packet r := cczPreparedAuxPacketEquiv.apply_symm_apply _

end CCZPreparedAuxJob

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

def auxJob (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) : Fin (cczGlobalJobs depth before after).length :=
  cczGlobalAuxJob before after node (a.packet a.first)

theorem auxJob_kind (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
    (cczGlobalJobs depth before after)[auxJob (before := before) (after := after) node a] = a.kind :=
  (cczGlobalAuxJob_kind before after node (a.packet a.first)).trans (a.packet_kind a.first)

theorem auxJob_packet (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) (r : Fin a.kind.logicalWires) :
    cczGlobalAuxJob before after node (a.packet r) = auxJob (before := before) (after := after) node a := by
  apply Fin.ext
  rw [auxJob,cczGlobalAuxJob_val,cczGlobalAuxJob_val,a.packet_sameJob r]

def auxRoot (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
    Σ j : Fin (cczGlobalJobs depth before after).length, Fin ((cczGlobalJobs depth before after)[j].realCopies depth) :=
  ⟨auxJob (before := before) (after := after) node a,⟨0,by rw [auxJob_kind (before := before) (after := after) node a]; rcases a with a | (a | (a | a)) <;> exact Nat.pow_pos (by decide +revert)⟩⟩

def auxRootWord (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) (x : Qubits ambient) :
    Qubits (a.kind.resourceRows v) :=
  let addr := auxRoot (before := before) (after := after) node a
  fun q => x (P.globalRosterWires ⟨addr.1,addr.2,Fin.cast (congrArg (fun k => k.resourceRows v) (auxJob_kind (before := before) (after := after) node a).symm) q⟩)

theorem auxRootWord_packet (node : CCZTreeNode depth) (a : CCZPreparedAuxJob)
    (r : Fin a.kind.logicalWires) (p : Positions v) (x : Qubits ambient) :
    P.auxRootWord node a x (a.kind.flattenedResource v (r,p)) =
      x (P.place (.inr (node,a.nodePacket r),finProdFinEquiv p)) := by
  apply congrArg (x ∘ P.globalRosterWires)
  change (⟨(auxRoot (before := before) (after := after) node a).1,(auxRoot (before := before) (after := after) node a).2,_⟩ :
    PreparedRosterAddress v depth (cczGlobalJobs depth before after)) =
      cczTreePreparedAddress v depth before after (.inr (node,a.nodePacket r),finProdFinEquiv p)
  have hj : (auxRoot (before := before) (after := after) node a).1 =
      (cczTreePreparedAddress v depth before after (.inr (node,a.nodePacket r),finProdFinEquiv p)).1 := by
    change auxJob (before := before) (after := after) node a = cczGlobalAuxJob before after node (cczPreparedAuxPacketEquiv (a.nodePacket r))
    rw [a.nodePacket_chart,auxJob_packet (before := before) (after := after) node a r]
  apply Sigma.ext hj
  have hTransport {j k : Fin (cczGlobalJobs depth before after).length} (h : j = k)
      (c : Fin ((cczGlobalJobs depth before after)[j].realCopies depth) × Fin ((cczGlobalJobs depth before after)[j].resourceRows v))
      (d : Fin ((cczGlobalJobs depth before after)[k].realCopies depth) × Fin ((cczGlobalJobs depth before after)[k].resourceRows v))
      (hLeaf : c.1.val = d.1.val) (hRow : c.2.val = d.2.val) : HEq c d := by
    subst k
    exact heq_of_eq (Prod.ext (Fin.ext hLeaf) (Fin.ext hRow))
  apply hTransport hj
  · rfl
  · change (finProdFinEquiv p).val+(3*7^v)*r.val =
      (finProdFinEquiv p).val+(3*7^v)*(cczPreparedAuxPacketEquiv (a.nodePacket r)).packet.val
    rw [a.nodePacket_chart,a.packet_row]

/-- The original terminal records of a single auxiliary job, in the
same order used for the replayed Four root before the native node. -/
def auxRootBank (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) : List (Str × List Str) :=
  let job := auxJob (before := before) (after := after) node a
  (preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit job).distillationBank P.keys

private theorem keyAt_packet_cast {jobs : List PreparationTreeKind} {j k : Fin jobs.length}
    (h : j = k) (bank : Fin jobs.length → List (Str × List Str))
    (r : Fin jobs[j].logicalWires) (q : Fin jobs[k].logicalWires) (hRow : r.val = q.val) :
    nativePreparedPacketKeys jobs[j] v (bank j) 0 depth r =
      nativePreparedPacketKeys jobs[k] v (bank k) 0 depth q := by
  subst k
  rw [Fin.ext hRow]

private theorem nativePreparedPacketKeys_kind {a b : PreparationTreeKind} (h : a = b)
    (bank : List (Str × List Str)) (r : Fin b.logicalWires) :
    nativePreparedPacketKeys a v bank 0 depth (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r) =
      nativePreparedPacketKeys b v bank 0 depth r := by
  subst b
  rfl

/-- Recovery of each physical packet's key agrees with replaying the
same original job once, including the decorated two-member key table. -/
theorem auxRootPad (node : CCZTreeNode depth) (a : CCZPreparedAuxJob)
    (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) (r : Fin a.kind.logicalWires) :
    P.originalPacketPad (.inr (node,a.nodePacket r)) hDigits =
      nativePreparedPacketKeys a.kind v (P.auxRootBank node a) 0 depth r := by
  let jobs := cczGlobalJobs depth before after
  let packet := cczPreparedAuxPacketEquiv (a.nodePacket r)
  let selected := cczGlobalAuxJob before after node packet
  let j := auxJob (before := before) (after := after) node a
  let localKind := cczGlobalAuxJob_kind before after node packet
  let kind := auxJob_kind (before := before) (after := after) node a
  let bank (j : Fin jobs.length) := (preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit j).distillationBank P.keys
  let p := Fin.cast (congrArg PreparationTreeKind.logicalWires localKind.symm) packet.packet
  let q := Fin.cast (congrArg PreparationTreeKind.logicalWires kind.symm) r
  have hJob : selected = j := by
    unfold selected packet
    rw [a.nodePacket_chart]
    exact auxJob_packet (before := before) (after := after) node a r
  have hRow : p.val = q.val := by
    change packet.packet.val = r.val
    unfold packet
    rw [a.nodePacket_chart,a.packet_row]
  change nativePreparedPacketKeys jobs[selected] v (bank selected) 0 depth p = _
  exact (keyAt_packet_cast hJob bank p q hRow).trans (nativePreparedPacketKeys_kind kind (bank j) r)

end CCZGlobalPreparationLayout

end

end QSampVerif.TriorthogonalCCZ
