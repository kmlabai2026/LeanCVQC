import Theorems.Lem_QSampVerif_CCZNativePlacedUseLayer

set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity CCZInjection TrapCode Distillation

private def localBankResolve (i : Fin 14) : UseBankPacket → CCZResolvedUsePacket
  | .inl r => .inl r
  | .inr (.inl (g,s)) => .inr (CCZNodeAuxPacket.useH i g s)
  | .inr (.inr (.inl (g,e))) => .inr (CCZNodeAuxPacket.gadget i g e)
  | .inr (.inr (.inr (g,s))) => .inr (CCZNodeAuxPacket.lower i g s)

/-- Interpret any relative bank packet as an original invocation role. -/
abbrev nativeLocalBankResolve (i : Fin 14) : UseBankPacket → CCZResolvedUsePacket := localBankResolve i

private def localBankOfResolved : CCZResolvedUsePacket → UseBankPacket
  | .inl r => .inl r
  | .inr (.inr (.inr (.inr (.inl (g,s))))) =>
      match CCZNodeAuxPacket.hadamardRoster.symm g with
      | .inl (_,h) => .inr (.inl (h,s))
      | .inr _ => .inl 0
  | .inr (.inr (.inr (.inr (.inr (.inl (_,g,e)))))) => .inr (.inr (.inl (g,e)))
  | .inr (.inr (.inr (.inr (.inr (.inr (_,g,r)))))) => .inr (.inr (.inr (g,r)))
  | _ => .inl 0

private theorem localBankOfResolved_hadamard (i : Fin 14) (g : Fin 4) (s : Fin 2) :
    localBankOfResolved (.inr (CCZNodeAuxPacket.useH i g s)) = .inr (.inl (g,s)) := by
  change (match CCZNodeAuxPacket.hadamardRoster.symm (CCZNodeAuxPacket.hadamardRoster (.inl (i,g))) with
    | .inl (_,h) => (Sum.inr (.inl (h,s)) : UseBankPacket)
    | .inr _ => (Sum.inl 0 : UseBankPacket)) = _
  rw [Equiv.symm_apply_apply]

theorem nativeLocalBankResolve_injective (i : Fin 14) : Function.Injective (nativeLocalBankResolve i) := by
  have hInverse : Function.LeftInverse localBankOfResolved (nativeLocalBankResolve i) := by
    rintro (r | (⟨g,s⟩ | (⟨g,e⟩ | ⟨g,r⟩)))
    · rfl
    · exact localBankOfResolved_hadamard i g s
    · rfl
    · rfl
  exact hInverse.injective

private theorem localBankResolve_readRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    localBankResolve i (localBankOfResolved (resolveUsePacket m (cczUseReadRole split tracks i s r))) =
      resolveUsePacket m (cczUseReadRole split tracks i s r) := by
  apply cczUseReadRole_cases split tracks m i (fun q => localBankResolve i (localBankOfResolved q) = q)
  · intro r
    rfl
  · intro g e
    rw [localBankOfResolved_hadamard]
    rfl
  · intro g e
    rfl
  · intro g e
    rfl

/-- A local invocation command depends on its six live inputs and current
public member selection. No tree node or prover geometry is needed for
its relative packet addressing. -/
def nativeLocalUseRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10) : Fin (cczUseReadRoleCount s) ↪ UseBankPacket where
  toFun r := localBankOfResolved (resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks i s r))
  inj' := by
    intro a b h
    have ha := localBankResolve_readRole split tracks (fun _ => selected) i s a
    have hb := localBankResolve_readRole split tracks (fun _ => selected) i s b
    have hh := ha.symm.trans ((congrArg (localBankResolve i) h).trans hb)
    exact cczUseReadRole_injective split tracks (fun _ => selected) i s hh

theorem nativeLocalUseRole_resolve (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    nativeLocalBankResolve i (nativeLocalUseRole split tracks selected i s r) =
      resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks i s r) :=
  localBankResolve_readRole split tracks (fun _ => selected) i s r

noncomputable def nativeLocalUseWires (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10) :
    Fin (cczUseReadRoleCount s) ↪ Fin (Fintype.card UseBankPacket) :=
  (nativeLocalUseRole split tracks selected i s).trans useBankPacketIndex.toEmbedding

namespace CCZTreeNode

/-- The original Section 10 bank uses exactly the same relative operands
as the tree-independent injection command. -/
theorem useReadBankRole_local {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    node.useReadBankRole member split tracks i s = nativeLocalUseRole split tracks (member node i) i s := by
  apply Function.Embedding.ext
  intro r
  let m := member node
  let p : UseBankPacket := nativeLocalUseRole split tracks (m i) i s r
  have hResolve : node.useBankPacket member i p = node.resolveUseAddress member i (localBankResolve i p) := by
    rcases p with a | (a | (a | a)) <;> rfl
  have hRole := localBankResolve_readRole split tracks (fun _ => m i) i s r
  have hAgree := cczUseReadRole_agrees split tracks (fun _ => m i) m i s (fun _ _ => rfl) r
  change localBankResolve i p = _ at hRole
  rw [hRole,hAgree] at hResolve
  have hEq : node.useBankPacket member i (node.useReadBankRole member split tracks i s r) =
      node.useBankPacket member i p := (node.useReadBankRole_eq member split tracks i s r).trans hResolve.symm
  have hPair : (i,node.useReadBankRole member split tracks i s r) = (i,p) := node.useBankPacket_injective member hEq
  exact congrArg Prod.snd hPair

end CCZTreeNode

/-- Place the same original grouped injection command in any full bank,
including a bank formed from already live Section 11 target data. -/
noncomputable def nativeLocalUseEval {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) : EvalCircuit :=
  let q := ((nativeLocalUseWires split tracks selected i s).prodMap (Function.Embedding.refl _)).trans place
  packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q

/-- One literal projected command on an arbitrary embedding of the full
physical invocation bank. -/
noncomputable def nativeLocalUseProjected {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) : QState ambient :=
  let e := nativeLocalUseWires split tracks selected i s
  let q := (e.prodMap (Function.Embedding.refl _)).trans place
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q
  fun x => if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
    runLayered E.circ ψ x else 0

/-- Local packet-coordinate update for the same command, preserving the
full reference type and all previously measured basis coordinates. -/
noncomputable def nativeLocalUseBankStep {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v) (s : Fin 10)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ :=
  let e := nativeLocalUseWires split tracks selected i s
  fun a r => if ∀ j, a (e ((cczUseReadWord s).get j)) = raw s j then
    runPacketCipher (cczUseCipherWordPlaced s e) φ a r else 0

/-- The original projected command on any physical placement equals the
canonical local operator on the embedded bank and arbitrary reference. -/
theorem nativeLocalUseProjected_run {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference place → ℂ) :
    nativeLocalUseProjected split tracks selected i raw s place (ambientPacketState place φ) =
      ambientPacketState place (nativeLocalUseBankStep split tracks selected i raw s φ) := by
  let e := nativeLocalUseWires split tracks selected i s
  let q := (e.prodMap (Function.Embedding.refl _)).trans place
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q
  let F := packetCliffordEval ((cczUseCipherWordPlaced s e).map CipherPacketGate.placed) ((cczUseReadWord s).map e) place
  have hCast : (E.circ : Layered ambient) = (F.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl)
      (cczUseEval_relabel s e place))
  have hRun : @runLayered ambient F.circ (ambientPacketState place φ) =
      ambientPacketState place (runPacketCipher (cczUseCipherWordPlaced s e) φ) :=
    packetCliffordEval_run place _ _ φ
  funext x
  have hReport (r : Fin (cczUseReadWord s).length) :
      nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
        (ambientPacketBasis place x).1 (e ((cczUseReadWord s).get r)) := by
    rw [show nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
      (ambientPacketBasis q x).1 ((cczUseReadWord s).get r) from packetCliffordEval_rawPacket q _ _ x r]
    funext p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    rfl
  change (if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
    @runLayered ambient E.circ (ambientPacketState place φ) x else 0) = _
  rw [hCast,hRun]
  simp only [hReport]
  rfl

/-- The ten original physical groups on any placed invocation bank. -/
noncomputable def nativeLocalUsePrefix {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (s : Fin 11) : QState ambient :=
  Fin.induction ψ (fun j φ => nativeLocalUseProjected split tracks selected i raw j place φ) s

noncomputable def nativeLocalBankPrefix {Ref : Type*} {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) (s : Fin 11) : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ :=
  Fin.induction φ (fun j f => nativeLocalUseBankStep split tracks selected i raw j f) s

/-- The whole physical local injection acts fiberwise by one common
tree-independent bank operator, including on entangled data. -/
theorem nativeLocalUsePrefix_run {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference place → ℂ) (s : Fin 11) :
    nativeLocalUsePrefix split tracks selected i raw place (ambientPacketState place φ) s =
      ambientPacketState place (nativeLocalBankPrefix split tracks selected i raw φ s) := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [nativeLocalUsePrefix,nativeLocalBankPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    exact nativeLocalUseProjected_run split tracks selected i raw s place _

namespace CCZGlobalPreparationLayout

/-- Literal node-clock command in the canonical local bank operator. -/
theorem roundEval_use_eq_local {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    P.roundEval split tracks node member (useNodeRound i s) =
      nativeLocalUseEval split tracks (member node i) i s (P.useBankPlace node member i) := by
  have hRound : cczDistillationRoundAt (useNodeRound i s) = .use i s := cczDistillationRoundAt_use i s
  rw [CCZGlobalPreparationLayout.roundEval,hRound]
  change packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s) = _
  rw [P.useReadPlace_eq_bank node member split tracks i s]
  unfold nativeLocalUseEval nativeLocalUseWires useReadBankWires
  rw [node.useReadBankRole_local member split tracks i s]

/-- The concrete Section 10 factorization uses the same per-bank map as a
physical Section 11 invocation with that relative packet layout. -/
theorem useBankProjectedPrefix_eq_local {Ref : Type*} {v depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (raw : UseBankReports v) (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) (s : Fin 11) :
    useBankProjectedPrefix node member split tracks i raw φ s =
      nativeLocalBankPrefix split tracks (member node i) i raw φ s := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useBankProjectedPrefix,nativeLocalBankPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    unfold useBankProjectedStep nativeLocalUseBankStep useBankCipherWord useReadBankWires nativeLocalUseWires
    rw [node.useReadBankRole_local member split tracks i s]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
