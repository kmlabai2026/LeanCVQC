import Theorems.Lem_QSampVerif_CCZNativeUseBankSeparation

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

private def PacketGate.relocate {n m : ℕ} (e : Fin n ↪ Fin m) (g : PacketGate n) : PacketGate m :=
  ⟨g.width,g.operands.trans e,g.instruction⟩

private def CipherPacketGate.relocate {n m : ℕ} (e : Fin n ↪ Fin m) : CipherPacketGate n → CipherPacketGate m
  | .cnot g => .cnot (g.trans e)
  | .hadamard i => .hadamard (e i)

private theorem relocate_placed {n m : ℕ} (e : Fin n ↪ Fin m) (g : CipherPacketGate n) :
    (g.relocate e).placed = PacketGate.relocate e g.placed := by
  cases g <;> rfl

private theorem packetCliffordEval_relocate {n m width ambient : ℕ} (e : Fin n ↪ Fin m)
    (q : Fin m × Fin width ↪ Fin ambient) (ops : List (PacketGate n)) (reads : List (Fin n)) :
    packetCliffordEval ops reads ((e.prodMap (Function.Embedding.refl _)).trans q) =
      packetCliffordEval (ops.map (PacketGate.relocate e)) (reads.map e) q := by
  simp only [packetCliffordEval,List.flatMap_map]
  rfl

/-- Lift the original grouped cipher gates to an arbitrary wider bank. -/
def cczUseCipherWordPlaced {m : ℕ} (s : Fin 10) (e : Fin (cczUseReadRoleCount s) ↪ Fin m) :
    List (CipherPacketGate m) :=
  (cczUseCipherWord s).map (CipherPacketGate.relocate e)

theorem cczUseEval_relabel {m width ambient : ℕ} (s : Fin 10) (e : Fin (cczUseReadRoleCount s) ↪ Fin m)
    (q : Fin m × Fin width ↪ Fin ambient) :
    packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) ((e.prodMap (Function.Embedding.refl _)).trans q) =
      packetCliffordEval ((cczUseCipherWordPlaced s e).map CipherPacketGate.placed) ((cczUseReadWord s).map e) q := by
  rw [packetCliffordEval_relocate]
  congr 1
  unfold cczUseCipherWordPlaced
  rw [List.map_map,← cczUseCipherWord_placed s,List.map_map]
  apply List.map_congr_left
  intro g _
  exact (relocate_placed e g).symm

private noncomputable def bankPacketNumber : UseBankPacket ≃ Fin (Fintype.card UseBankPacket) := Fintype.equivFin _

/-- Coordinates of original incoming and auxiliary packets in the full
invocation bank. -/
noncomputable abbrev useBankPacketIndex : UseBankPacket ≃ Fin (Fintype.card UseBankPacket) := bankPacketNumber

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- The full physical chart of a single invocation, keeping both controlled
member banks and all future resources in its original physical coordinates. -/
noncomputable def useBankPlace : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets
    (bankPacketNumber.symm.toEmbedding.trans ⟨node.useBankPacket member i,fun a b h => by
      have hh : (i,a) = (i,b) := node.useBankPacket_injective member h
      exact congrArg Prod.snd hh⟩) P.place

theorem useBankPlace_mem (p : Fin (Fintype.card UseBankPacket) × Fin (3*7^v)) :
    P.useBankPlace node member i p ∈ P.useBankWires node member i :=
  ⟨(bankPacketNumber.symm p.1,p.2),rfl⟩

theorem useBankPlace_packet (a : UseBankPacket) (j : Fin (3*7^v)) :
    P.useBankPlace node member i (useBankPacketIndex a,j) = P.place (node.useBankPacket member i a,j) := by
  change P.place (node.useBankPacket member i (bankPacketNumber.symm (bankPacketNumber a)),j) = _
  rw [Equiv.symm_apply_apply]

/-- The full bank is fixed once its child outputs have been chosen. Current
member choices select gate and read operands within that same bank. -/
theorem useBankPlace_agrees (m' : CCZPublicMembers depth)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → member u = m' u) :
    P.useBankPlace node member i = P.useBankPlace node m' i := by
  apply Function.Embedding.ext
  rintro ⟨q,j⟩
  let p := bankPacketNumber.symm q
  change P.place (node.useBankPacket member i p,j) = P.place (node.useBankPacket m' i p,j)
  have h : node.useBankPacket member i p = node.useBankPacket m' i p := by
    cases p with
    | inl r => exact DFunLike.congr_fun (node.useInputPacket_agrees member m' i hEarlier) r
    | inr a => rfl
  rw [h]

noncomputable def useReadBankWires (s : Fin 10) : Fin (cczUseReadRoleCount s) ↪ Fin (Fintype.card UseBankPacket) :=
  (node.useReadBankRole member split tracks i s).trans bankPacketNumber.toEmbedding

theorem useReadPlace_eq_bank (s : Fin 10) : P.useReadPlace node member split tracks i s =
    (((useReadBankWires node member split tracks i s).prodMap (Function.Embedding.refl _)).trans
      (P.useBankPlace node member i)) := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change P.place (node.readRole member split tracks i s r,j) =
    P.place (node.useBankPacket member i (bankPacketNumber.symm (bankPacketNumber
      (node.useReadBankRole member split tracks i s r))),j)
  rw [Equiv.symm_apply_apply,node.useReadBankRole_eq]

/-- The compiler's read word, lifted to the fixed original bank chart. -/
noncomputable def useBankCipherWord (s : Fin 10) : List (CipherPacketGate (Fintype.card UseBankPacket)) :=
  cczUseCipherWordPlaced s (useReadBankWires node member split tracks i s)

theorem useEval_eq_bankEval (s : Fin 10) :
    packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s) =
      packetCliffordEval ((useBankCipherWord node member split tracks i s).map CipherPacketGate.placed)
        ((cczUseReadWord s).map (useReadBankWires node member split tracks i s)) (P.useBankPlace node member i) := by
  rw [P.useReadPlace_eq_bank node member split tracks i s]
  exact cczUseEval_relabel s (useReadBankWires node member split tracks i s) (P.useBankPlace node member i)

/-- The clock's actual invocation command agrees with its full-bank circuit. -/
theorem roundEval_use_eq_bankEval (s : Fin 10) (k : Fin cczDistillationNodeRounds)
    (h : cczDistillationRoundAt k = .use i s) :
    P.roundEval split tracks node member k =
      packetCliffordEval ((useBankCipherWord node member split tracks i s).map CipherPacketGate.placed)
        ((cczUseReadWord s).map (useReadBankWires node member split tracks i s)) (P.useBankPlace node member i) := by
  rw [CCZGlobalPreparationLayout.roundEval,h]
  exact P.useEval_eq_bankEval node member split tracks i s

/-- Each actual grouped injection command acts on the same complete
original bank. Other invocations and unused wires are arbitrary coherent
spectators, including when the current controlled member changes. -/
theorem useEval_bank_run (s : Fin 10)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference (P.useBankPlace node member i) → ℂ) :
    let q := P.useBankPlace node member i
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
    runLayered E.circ (ambientPacketState q φ) =
      ambientPacketState q (runPacketCipher (useBankCipherWord node member split tracks i s) φ) := by
  intro q E
  let F := packetCliffordEval ((useBankCipherWord node member split tracks i s).map CipherPacketGate.placed)
    ((cczUseReadWord s).map (useReadBankWires node member split tracks i s)) q
  have hE : E = F := P.useEval_eq_bankEval node member split tracks i s
  have he := EvalCircuit.restrictWires_congr (ambient := ambient) rfl rfl hE
  let ec : Layered ambient := E.circ
  let fc : Layered ambient := F.circ
  have hC : ec = fc := congrArg Prod.fst he
  change runLayered ec (ambientPacketState q φ) = _
  rw [hC]
  exact packetCliffordEval_run q _ _ φ

/-- The actual raw read of a packet is the same bank-basis coordinate. -/
theorem useEval_bank_report (s : Fin 10) (x : Qubits ambient) (r : Fin (cczUseReadWord s).length) :
    let place := P.useReadPlace node member split tracks i s
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place
    nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
      (ambientPacketBasis (P.useBankPlace node member i) x).1
        (useReadBankWires node member split tracks i s ((cczUseReadWord s).get r)) := by
  intro place E
  rw [packetCliffordEval_rawPacket]
  funext p
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  exact congrArg (fun j => packetBit (x j)) (congrFun (congrArg DFunLike.coe
    (P.useReadPlace_eq_bank node member split tracks i s)) ((cczUseReadWord s).get r,finProdFinEquiv p))

/-- A physical raw packet table for each of the ten original cuts. -/
abbrev UseBankReports (v : ℕ) := ∀ s : Fin 10, Fin (cczUseReadWord s).length → Report v

noncomputable def useProjectedCommand (raw : UseBankReports v) (s : Fin 10) (ψ : QState ambient) : QState ambient :=
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  fun x => if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
    runLayered E.circ ψ x else 0

noncomputable def useBankProjectedStep {Ref : Type*} (raw : UseBankReports v) (s : Fin 10)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ :=
  fun a t => if ∀ r, a (useReadBankWires node member split tracks i s ((cczUseReadWord s).get r)) = raw s r then
    runPacketCipher (useBankCipherWord node member split tracks i s) φ a t else 0

/-- Selecting the original bits in the actual command is precisely the same
projector on the whole-bank chart. -/
theorem useProjectedCommand_bank (raw : UseBankReports v) (s : Fin 10)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference (P.useBankPlace node member i) → ℂ) :
    let q := P.useBankPlace node member i
    P.useProjectedCommand node member split tracks i raw s (ambientPacketState q φ) =
      ambientPacketState q (useBankProjectedStep node member split tracks i raw s φ) := by
  intro q
  funext x
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let layers : Layered ambient := E.circ
  have hGate : runLayered layers (ambientPacketState q φ) =
      ambientPacketState q (runPacketCipher (useBankCipherWord node member split tracks i s) φ) :=
    P.useEval_bank_run node member split tracks i s φ
  have hRead (r : Fin (cczUseReadWord s).length) :
      nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
        (ambientPacketBasis q x).1 (useReadBankWires node member split tracks i s ((cczUseReadWord s).get r)) :=
    P.useEval_bank_report node member split tracks i s x r
  change (if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
    runLayered layers (ambientPacketState q φ) x else 0) = _
  simp only [hGate,hRead]
  rfl

/-- Compose the ten packet measurements on the original public schedule. -/
noncomputable def useProjectedPrefix (raw : UseBankReports v) (ψ : QState ambient) (n : Fin 11) : QState ambient :=
  Fin.induction ψ (fun s f => P.useProjectedCommand node member split tracks i raw s f) n

noncomputable def useBankProjectedPrefix {Ref : Type*} (raw : UseBankReports v)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) (n : Fin 11) : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ :=
  Fin.induction φ (fun s f => useBankProjectedStep node member split tracks i raw s f) n

/-- A complete original invocation, with every actual raw word retained,
is the chronological product of its ten physical whole-bank operators. -/
theorem useProjectedPrefix_bank (raw : UseBankReports v)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference (P.useBankPlace node member i) → ℂ)
    (n : Fin 11) :
    let q := P.useBankPlace node member i
    P.useProjectedPrefix node member split tracks i raw (ambientPacketState q φ) n =
      ambientPacketState q (useBankProjectedPrefix node member split tracks i raw φ n) := by
  intro q
  induction n using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useProjectedPrefix,useBankProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    exact P.useProjectedCommand_bank node member split tracks i raw s _

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
