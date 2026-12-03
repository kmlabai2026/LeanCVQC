import Theorems.Lem_QSampVerif_CCZNativeUseBankSemantics

set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 2800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

private theorem packetCipher_reference {Ref Ref' : Type*} {v n : ℕ}
    (gates : List (CipherPacketGate n)) (f : RegisterBasis v n → Ref → ℂ) (q : Ref' → Ref) :
    runPacketCipher gates (fun a r => f a (q r)) = fun a r => runPacketCipher gates f a (q r) := by
  induction gates generalizing f with
  | nil => rfl
  | cons G gs ih =>
    simp only [runPacketCipher,List.foldl_cons]
    have hg : applyPacketGate G (fun a r => f a (q r)) = fun a r => applyPacketGate G f a (q r) := by
      cases G <;> rfl
    rw [hg]
    exact ih (applyPacketGate G f)

namespace CCZGlobalPreparationLayout

private theorem useBankProjectedPrefix_reference {Ref Ref' : Type*} {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (raw : UseBankReports v) (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ)
    (q : Ref' → Ref) (endAt : Fin 11) :
    useBankProjectedPrefix node member split tracks i raw (fun a r => φ a (q r)) endAt =
      fun a r => useBankProjectedPrefix node member split tracks i raw φ endAt a (q r) := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useBankProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    unfold useBankProjectedStep
    rw [packetCipher_reference]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

/-- Replace one original invocation's basis coordinates while retaining all
previous raw outcomes, future resource banks, and unused physical wires. -/
noncomputable def replaceUseBank (i : Fin 14) (x : Qubits ambient)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) : Qubits ambient :=
  let q := ambientPacketBasis (P.useBankPlace node member i)
  q.symm (a,(q x).2)

theorem replaceUseBank_other (i j : Fin 14) (h : i ≠ j) (x : Qubits ambient)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    (ambientPacketBasis (P.useBankPlace node member j) (P.replaceUseBank node member i x a)).1 =
      (ambientPacketBasis (P.useBankPlace node member j) x).1 := by
  let q := P.useBankPlace node member i
  let r := P.useBankPlace node member j
  let y := P.replaceUseBank node member i x a
  have hy : ambientPacketBasis q y = (a,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  funext k p
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  have hr (p : Fin (Fintype.card UseBankPacket) × Fin (3*7^v)) : r p ∈ P.useBankWires node member j :=
    P.useBankPlace_mem node member j p
  have hq (p : Fin (Fintype.card UseBankPacket) × Fin (3*7^v)) : q p ∈ P.useBankWires node member i :=
    P.useBankPlace_mem node member i p
  let w : {w : Fin ambient // w ∉ Set.range q} := ⟨r (k,finProdFinEquiv p),fun ⟨b,hb⟩ =>
    (Set.disjoint_left.mp (P.useBankWires_disjoint node member h)) (hb ▸ hq b) (hr _)⟩
  have hRef := congrFun (congrArg Prod.snd hy) w
  exact congrArg packetBit hRef

/-- The ten projected commands in one bank commute with taking any fixed
physical spectator slice, including an entangled input with arbitrary
amplitudes on those coordinates. -/
theorem useProjectedPrefix_slice (i : Fin 14) (raw : UseBankReports v) (ψ : QState ambient)
    (x : Qubits ambient) (endAt : Fin 11) :
    P.useProjectedPrefix node member split tracks i raw ψ endAt x =
      useBankProjectedPrefix node member split tracks i raw
        (fun a (_ : Unit) => ψ (P.replaceUseBank node member i x a)) endAt
          (ambientPacketBasis (P.useBankPlace node member i) x).1 () := by
  let place := P.useBankPlace node member i
  let chart := ambientPacketBasis place
  let f (a : RegisterBasis v (Fintype.card UseBankPacket)) (r : AmbientPacketReference place) := ψ (chart.symm (a,r))
  have hin : ψ = ambientPacketState place f := (ambientPacketState_complete place ψ).symm
  have h := congrFun (P.useProjectedPrefix_bank node member split tracks i raw f endAt) x
  change P.useProjectedPrefix node member split tracks i raw (ambientPacketState place f) endAt x =
    useBankProjectedPrefix node member split tracks i raw f endAt (chart x).1 (chart x).2 at h
  calc
    _ = P.useProjectedPrefix node member split tracks i raw (ambientPacketState place f) endAt x := by rw [← hin]
    _ = useBankProjectedPrefix node member split tracks i raw f endAt (chart x).1 (chart x).2 := h
    _ = _ := ?_
  have hReference := useBankProjectedPrefix_reference node member split tracks i raw f (fun _ : Unit => (chart x).2) endAt
  exact (congrFun (congrFun hReference (chart x).1) ()).symm

/-- The public node clock address of the actual injection command. -/
def useNodeRound (i : Fin 14) (s : Fin 10) : Fin cczDistillationNodeRounds :=
  ⟨1+(finProdFinEquiv (i,s)).val,by
    have h := (finProdFinEquiv (i,s)).isLt
    unfold cczDistillationNodeRounds
    omega⟩

/-- The original node-clock command at one injection read, projected onto
its literal raw report. -/
noncomputable def projectNodeUse (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10)
    (ψ : QState ambient) : QState ambient :=
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let h : E.N = ambient := P.roundEval_wires split tracks node member (useNodeRound i s)
  fun x => if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v))
    (h.symm ▸ x)) r = raw i s r then
      runLayered (EvalCircuit.restrictWires E h).1 ψ x else 0

private theorem projectNodeUse_eq (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10) (ψ : QState ambient) :
    P.projectNodeUse node member split tracks raw i s ψ = P.useProjectedCommand node member split tracks i (raw i) s ψ := by
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let F := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  have he : E = F := by
    unfold E CCZGlobalPreparationLayout.roundEval
    rw [show cczDistillationRoundAt (useNodeRound i s) = .use i s from cczDistillationRoundAt_use i s]
    rfl
  have hE : E.N = ambient := P.roundEval_wires split tracks node member (useNodeRound i s)
  have hF : F.N = ambient := rfl
  have hGate : (EvalCircuit.restrictWires E hE).1 = (F.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr hE hF he)
  funext x
  let width := (cczUseReadWord s).length*(3*7^v)
  have hRead : HonestSourceEval.evalReport E width (hE.symm ▸ x) = HonestSourceEval.evalReport F width x :=
    EvalCircuit.evalReport_congr hE hF he width x
  change (if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E width (hE.symm ▸ x)) r = raw i s r then
    @runLayered ambient (EvalCircuit.restrictWires E hE).1 ψ x else 0) =
      (if ∀ r, nativeRawPacket (HonestSourceEval.evalReport F width x) r = raw i s r then
        @runLayered ambient F.circ ψ x else 0)
  rw [hRead,hGate]

/-- The node-clock product of all 140 native injection commands, ordered by
child and then by its ten original reads. -/
noncomputable def projectNodeUseLayer (raw : Fin 14 → UseBankReports v) (ψ : QState ambient) : QState ambient :=
  (List.finRange 14).foldl (fun φ i =>
    Fin.induction φ (fun s χ => P.projectNodeUse node member split tracks raw i s χ) (10 : Fin 11)) ψ

/-- Full physical injection layer on arbitrary entangled amplitudes as a
chronological product of independent whole-bank slices, with every
unmeasured and previously recorded coordinate retained. -/
theorem projectNodeUseLayer_slice (raw : Fin 14 → UseBankReports v) (ψ : QState ambient) :
    P.projectNodeUseLayer node member split tracks raw ψ =
      (List.finRange 14).foldl (fun φ i x =>
        useBankProjectedPrefix node member split tracks i (raw i)
          (fun a (_ : Unit) => φ (P.replaceUseBank node member i x a)) 10
            (ambientPacketBasis (P.useBankPlace node member i) x).1 ()) ψ := by
  unfold projectNodeUseLayer
  congr 1
  funext φ i x
  have h : ∀ j : Fin 11, Fin.induction φ (fun s χ => P.projectNodeUse node member split tracks raw i s χ) j =
      P.useProjectedPrefix node member split tracks i (raw i) φ j := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ s ih =>
      simp only [useProjectedPrefix,Fin.induction_succ] at ih ⊢
      rw [ih,P.projectNodeUse_eq node member split tracks raw i s]
  rw [h]
  exact P.useProjectedPrefix_slice node member split tracks i (raw i) φ x 10

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
