import Theorems.Lem_QSampVerif_CCZNativeRoundSemantics
import Theorems.Lem_QSampVerif_NativeBellPhysical

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Matrix

/-- The terminal physical measurement of one injection group. -/
inductive CCZUsePhysicalRead where
  | bell (pairs : ℕ)
  | direct (basis : MeasurementBasis)

abbrev CCZUsePhysicalRead.packetCount : CCZUsePhysicalRead → ℕ
  | .bell pairs => pairs*2
  | .direct _ => 1

def CCZUsePhysicalRead.eval {width ambient : ℕ} (read : CCZUsePhysicalRead)
    (place : Fin read.packetCount × Fin width ↪ Fin ambient) : EvalCircuit :=
  match read with
  | .bell _ => nativeBellReadEval place
  | .direct basis => nativePacketReadEval basis place

set_option linter.defProp false in
def CCZUsePhysicalRead.eval_wires {width ambient : ℕ} (read : CCZUsePhysicalRead)
    (place : Fin read.packetCount × Fin width ↪ Fin ambient) : (read.eval place).N = ambient := by
  cases read <;> rfl

/-- The first two groups combine a ciphertext prelude and a measurement.
The first group has two extra disjoint CNOTs and the second uses the first
measured packet as a control. Every other group is a read by itself. -/
structure CCZUseReadSplit (s : Fin 10) where
  read : CCZUsePhysicalRead
  rows : Fin read.packetCount ↪ Fin (cczUseReadRoleCount s)
  prelude : List (Fin 2 ↪ Fin (cczUseReadRoleCount s))

def cczUseReadSplit (s : Fin 10) : CCZUseReadSplit s := by
  refine Fin.cases ?_ (fun a => ?_) s
  · exact ⟨.bell 1,Fin.castLEEmb (by decide),
      ([useAddressPair (2 : Fin 6) 3 (by decide),useAddressPair (4 : Fin 6) 5 (by decide)] : List (Fin 2 ↪ Fin 6))⟩
  refine Fin.cases ?_ (fun a => ?_) a
  · exact ⟨.direct .x,Fin.castLEEmb (by decide),([useAddressPair (0 : Fin 2) 1 (by decide)] : List (Fin 2 ↪ Fin 2))⟩
  refine Fin.cases ⟨.bell 1,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.bell 8,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.bell 1,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.direct .z,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.bell 8,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.direct .z,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.bell 8,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  exact Fin.cases ⟨.bell 1,Function.Embedding.refl _,[]⟩ (fun a => a.elim0) a

def CCZUseReadSplit.selected {s : Fin 10} {width ambient : ℕ} (c : CCZUseReadSplit s)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) : Fin c.read.packetCount × Fin width ↪ Fin ambient :=
  (c.rows.prodMap (Function.Embedding.refl _)).trans place

def CCZUseReadSplit.beforeCircuit {s : Fin 10} {width ambient : ℕ} (c : CCZUseReadSplit s)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) : Layered ambient :=
  (packetCliffordEval (c.prelude.map PacketGate.cnot) [] place).circ

def CCZUseReadSplit.finalEval {s : Fin 10} {width ambient : ℕ} (c : CCZUseReadSplit s)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) : EvalCircuit :=
  c.read.eval (c.selected place)

def EvalCircuit.restrictWires {ambient : ℕ} (E : EvalCircuit) (h : E.N = ambient) :
    Layered ambient × List (Fin ambient) := h ▸ (E.circ,E.outW)

theorem EvalCircuit.restrictWires_congr {ambient : ℕ} {E F : EvalCircuit}
    (hE : E.N = ambient) (hF : F.N = ambient) (h : E = F) :
    EvalCircuit.restrictWires E hE = EvalCircuit.restrictWires F hF := by
  cases h
  rfl

/-- Equal placed commands give equal literal reports on the same physical
basis assignment, with both dependent wire counts interpreted at ambient. -/
theorem EvalCircuit.evalReport_congr {ambient : ℕ} {E F : EvalCircuit}
    (hE : E.N = ambient) (hF : F.N = ambient) (h : E = F) (reports : ℕ) (x : Qubits ambient) :
    HonestSourceEval.evalReport E reports (hE.symm ▸ x) = HonestSourceEval.evalReport F reports (hF.symm ▸ x) := by
  cases h
  rfl

private theorem splitCircuit_zero {width ambient : ℕ} (place : Fin 6 × Fin width ↪ Fin ambient) :
    let c := cczUseReadSplit 0
    let ⟨after,raw⟩ := EvalCircuit.restrictWires (c.finalEval place) (c.read.eval_wires (c.selected place))
    packetCliffordEval (cczUseReadGateWord 0) (cczUseReadWord 0) place =
      ⟨ambient,c.beforeCircuit place ++ after,raw⟩ := by
  intro c
  let sel : Fin 2 × Fin width ↪ Fin ambient := c.selected place
  let L := packetCliffordEval (cczUseReadGateWord 0) (cczUseReadWord 0) place
  let H := nativeBellReadEval (pairs := 1) sel
  change EvalCircuit.mk ambient L.circ L.outW =
    ⟨ambient,c.beforeCircuit place ++ (show Layered ambient from H.circ),H.outW⟩
  congr 1
  let ops : List (PacketGate 6) := cczUseReadGateWord 0
  let reads : List (Fin 6) := cczUseReadWord 0
  let before : List (PacketGate 6) := c.prelude.map PacketGate.cnot
  let endOps : List (PacketGate 6) := [.cnot (useAddressPair (0 : Fin 6) 1 (by decide)),.hadamard (0 : Fin 6)]
  change (packetCliffordEval ops reads place).circ =
    (show Layered ambient from (packetCliffordEval before [] place).circ) ++
      (show Layered ambient from (packetCliffordEval (nativeBellReadGateWord 1) (List.finRange 2) sel).circ)
  simp only [packetCliffordEval_circuit]
  have hw : ops = before ++ endOps := rfl
  rw [hw,List.flatMap_append]
  rfl

private theorem splitCircuit_one {width ambient : ℕ} (place : Fin 2 × Fin width ↪ Fin ambient) :
    let c := cczUseReadSplit 1
    let ⟨after,raw⟩ := EvalCircuit.restrictWires (c.finalEval place) (c.read.eval_wires (c.selected place))
    packetCliffordEval (cczUseReadGateWord 1) (cczUseReadWord 1) place =
      ⟨ambient,c.beforeCircuit place ++ after,raw⟩ := by
  intro c
  let sel : Fin 1 × Fin width ↪ Fin ambient := c.selected place
  let L := packetCliffordEval (cczUseReadGateWord 1) (cczUseReadWord 1) place
  let H := nativePacketReadEval .x sel
  change EvalCircuit.mk ambient L.circ L.outW =
    ⟨ambient,c.beforeCircuit place ++ (show Layered ambient from H.circ),H.outW⟩
  congr 1
  let ops : List (PacketGate 2) := cczUseReadGateWord 1
  let reads : List (Fin 2) := cczUseReadWord 1
  let before : List (PacketGate 2) := c.prelude.map PacketGate.cnot
  let endOps : List (PacketGate 2) := [.hadamard (0 : Fin 2)]
  change (packetCliffordEval ops reads place).circ =
    (show Layered ambient from (packetCliffordEval before [] place).circ) ++
      (show Layered ambient from (packetCliffordEval (nativeReadPacketGateWord .x) [0] sel).circ)
  simp only [packetCliffordEval_circuit]
  have hw : ops = before ++ endOps := rfl
  rw [hw,List.flatMap_append]
  rfl

/-- Every original injection group is its stated ciphertext prelude followed
by the exact local read, with the actual readout list unchanged. -/
theorem cczUseEval_eq_split {width ambient : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) :
    let c := cczUseReadSplit s
    let ⟨after,raw⟩ := EvalCircuit.restrictWires (c.finalEval place) (c.read.eval_wires (c.selected place))
    packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place =
      ⟨ambient,c.beforeCircuit place ++ after,raw⟩ := by
  fin_cases s
  · exact splitCircuit_zero place
  · exact splitCircuit_one place
  all_goals rfl

/-- Execute the prelude on the same ambient ciphertext, and apply the
remaining read without touching any excluded coordinates. -/
theorem cczUseEval_run_before_after {width ambient : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) (ψ : QState ambient) :
    let c := cczUseReadSplit s
    let after := (EvalCircuit.restrictWires (c.finalEval place) (c.read.eval_wires (c.selected place))).1
    runLayered (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place).circ ψ =
      runLayered after (runLayered (c.beforeCircuit place) ψ) := by
  intro c after
  have h := cczUseEval_eq_split s place
  change packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place = ⟨ambient,c.beforeCircuit place ++ after,_⟩ at h
  have hc := congrArg Prod.fst (EvalCircuit.restrictWires_congr (ambient := ambient) rfl rfl h)
  change (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place).circ = c.beforeCircuit place ++ after at hc
  rw [hc]
  change runLayered (c.beforeCircuit place ++ after) ψ = _
  exact List.foldl_append ..

/-- The prelude in the split is itself the placed physical CNOT word. -/
theorem cczUseEval_before_run {v ambient : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v (cczUseReadRoleCount s) → AmbientPacketReference place → ℂ) :
    let c := cczUseReadSplit s
    runLayered (c.beforeCircuit place) (ambientPacketState place φ) =
      ambientPacketState place (runAddressedCnotCipher id c.prelude φ) := by
  intro c
  exact packetCnotWordEval_run place c.prelude [] φ

/-- The placed physical measurement in its original report basis, with the
entangled state expressed in the complete ambient chart of the selected rows. -/
noncomputable def CCZUsePhysicalRead.amplitude {v ambient : ℕ} (read : CCZUsePhysicalRead)
    (place : Fin read.packetCount × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) : ℂ :=
  match read with
  | .bell p =>
    let a := ambientPacketBasis place x
    let φ (w : Fin p → BellRecord v) (r : AmbientPacketReference place) :=
      ψ ((ambientPacketBasis place).symm ((bellPacketBasis v p).symm w,r))
    (bellReadMatrix v p (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) *ᵥ (φ · a.2)) (bellPacketBasis v p a.1)
  | .direct b =>
    let a := ambientPacketBasis place x
    let φ (w : Report v) (r : AmbientPacketReference place) := ψ ((ambientPacketBasis place).symm (fun _ => w,r))
    (physicalPacketBasisMatrix v b *ᵥ (φ · a.2)) (a.1 0)

theorem CCZUsePhysicalRead.run_eq_amplitude {v ambient : ℕ} (read : CCZUsePhysicalRead)
    (place : Fin read.packetCount × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) :
    runLayered (EvalCircuit.restrictWires (read.eval place) (read.eval_wires place)).1 ψ x = read.amplitude place ψ x := by
  cases read with
  | bell p =>
    change Fin (p*2) × Fin (3*7^v) ↪ Fin ambient at place
    let φ (w : Fin p → BellRecord v) (r : AmbientPacketReference place) :=
      ψ ((ambientPacketBasis place).symm ((bellPacketBasis v p).symm w,r))
    have h : ambientPacketState place (fun a => φ (bellPacketBasis v p a)) = ψ := by
      unfold φ
      simp only [Equiv.symm_apply_apply]
      exact ambientPacketState_complete place ψ
    exact (congrArg (fun z : QState ambient => runLayered (nativeBellReadEval (pairs := p) place).circ z x) h.symm).trans
      (nativeBellReadEval_matrix place φ x)
  | direct basis =>
    change Fin 1 × Fin (3*7^v) ↪ Fin ambient at place
    let φ (w : Report v) (r : AmbientPacketReference place) := ψ ((ambientPacketBasis place).symm (fun _ => w,r))
    have h : ambientPacketState place (fun a => φ (a 0)) = ψ := by
      have hOne (a : RegisterBasis v 1) : (fun _ => a 0) = a := funext fun j => congrArg a (Subsingleton.elim 0 j)
      unfold φ
      simp only [hOne]
      exact ambientPacketState_complete place ψ
    exact (congrArg (fun z : QState ambient => runLayered (nativePacketReadEval basis place).circ z x) h.symm).trans
      ((nativePacketReadEval_amplitude basis place φ x).trans
      (physicalPacketBasisMatrix_apply v basis φ ((ambientPacketBasis place x).1 0) (ambientPacketBasis place x).2).symm)

/-- The actual injection command is the appropriate Bell or direct physical
matrix on the cipher state after the actual prelude. This holds at all ten
cuts and at all 14 placements of each cut. -/
theorem cczUseEval_amplitude {v ambient : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) :
    let c := cczUseReadSplit s
    runLayered (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place).circ ψ x =
      c.read.amplitude (c.selected place) (runLayered (c.beforeCircuit place) ψ) x := by
  intro c
  exact (congrFun (cczUseEval_run_before_after s place ψ) x).trans
    (c.read.run_eq_amplitude (c.selected place) (runLayered (c.beforeCircuit place) ψ) x)

/-- The measured family at each compiler cut agrees with the family in the
native chronological analysis. -/
def cczUseGroupPhysicalRead : NativeUseGroup → CCZUsePhysicalRead
  | .hadamard _ => .bell 1
  | .controlled _ => .bell 8
  | .direct call => .direct (nativeDirectBasis call)

theorem cczUseReadSplit_group (s : Fin 10) :
    (cczUseReadSplit s).read = cczUseGroupPhysicalRead (nativeUseLayerGroup s) := by
  fin_cases s <;> rfl

/-- On the accepted original physical placement, each issued use command is
the actual prelude followed by the physical branch matrix on the working
packet and its jointly retained reference. -/
theorem CCZGlobalPreparationLayout.roundEval_use_physical {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds) (i : Fin 14) (s : Fin 10) (hk : cczDistillationRoundAt k = .use i s)
    (ψ : QState ambient) (x : Qubits ambient) :
    let place := P.useReadPlace node member split tracks i s
    let c := cczUseReadSplit s
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place
    P.roundEval split tracks node member k = E ∧
      runLayered E.circ ψ x = c.read.amplitude (c.selected place) (runLayered (c.beforeCircuit place) ψ) x := by
  intro place c E
  exact ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,cczUseEval_amplitude s place ψ x⟩

end QSampVerif.TriorthogonalCCZ
