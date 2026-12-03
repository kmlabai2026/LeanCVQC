import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeSeed
import Theorems.Lem_QSampVerif_ProtocolTargetFrozenCCZResource
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPrepareRequest

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation PauliBinary
open HNTest.NativeMeasurement
open scoped Classical BigOperators Matrix

attribute [local irreducible] Fintype.equivFin

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private abbrev Jobs := cczGlobalJobs depth before after

private abbrev Root := Σ j : Fin (Jobs (depth := depth) (before := before) (after := after)).length,
  Fin ((Jobs (depth := depth) (before := before) (after := after))[j].realCopies depth)

private def firstAuxRoot (p : TargetCCZAuxPacket) : Root (depth := depth) (before := before) (after := after) :=
  let j := targetCCZGlobalUseAuxJob depth before after p
  ⟨j,⟨0,by rw [targetCCZGlobalUseAuxJob_kind]; cases p <;> simp only [TargetCCZAuxPacket.kind,
    PreparationTreeKind.realCopies,PreparationTreeKind.arity] <;> positivity⟩⟩

private def targetAuxBank (j : Fin (cczGlobalJobs depth before after).length) : List (Str × List Str) :=
  (preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit j).distillationBank P.keys

private def targetAuxPacketPad (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (p : TargetCCZAuxPacket) :
    Pad (Positions v) :=
  let o := A.keyOrigin p
  nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row

private theorem targetAuxPacketPad_eq (A : TargetCCZAuxiliaryBank v before.length depth P.roster)
    (p : TargetCCZAuxPacket) (j : Fin (cczGlobalJobs depth before after).length)
    (hJob : targetCCZGlobalUseAuxJob depth before after p = j) :
    P.targetAuxPacketPad A p = nativePreparedPacketKeys p.kind v (P.targetAuxBank j) 0 depth p.row := by
  have hBank : (A.keyOrigin p).bank = P.targetAuxBank (targetCCZGlobalUseAuxJob depth before after p) := by
    let q := targetCCZGlobalUseAuxJob depth before after p
    let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit q
    have h := preparationRosterLeafPlacement_at v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit q
    have hRead : P.roster[before.length+p.jobOffset]? = some (distillationKeyRecords (L.distillationBank P.keys)) :=
      h.trans (congrArg some (L.distillationBank_encode P.keys).symm)
    have hCode : P.roster[before.length+p.jobOffset]? = some (distillationKeyRecords (A.keyOrigin p).bank) :=
      (List.getElem?_eq_getElem (A.jobFits p)).trans (congrArg some (A.original p))
    exact targetDistillationKeyRecords_injective (Option.some.inj (hCode.symm.trans hRead))
  change nativePreparedPacketKeys p.kind v (A.keyOrigin p).bank 0 depth p.row = _
  rw [hBank,hJob]

private def targetAuxWord (p : TargetCCZAuxPacket) (x : Qubits ambient) : Qubits (p.kind.resourceRows v) :=
  let a := firstAuxRoot (depth := depth) (before := before) (after := after) p
  let h := targetCCZGlobalUseAuxJob_kind depth before after p
  fun q => x (P.globalRosterWires ⟨a.1,a.2,Fin.cast (congrArg (fun k => k.resourceRows v) h.symm) q⟩)

private theorem targetAuxWord_sameJob (p q : TargetCCZAuxPacket)
    (hJob : targetCCZGlobalUseAuxJob depth before after p = targetCCZGlobalUseAuxJob depth before after q)
    (hKind : p.kind = q.kind) (x : Qubits ambient) (r : Fin (p.kind.resourceRows v)) :
    P.targetAuxWord p x r = P.targetAuxWord q x (Fin.cast (congrArg (fun k => k.resourceRows v) hKind) r) := by
  apply congrArg (x ∘ P.globalRosterWires)
  apply Sigma.ext hJob
  let a := firstAuxRoot (depth := depth) (before := before) (after := after) p
  let b := firstAuxRoot (depth := depth) (before := before) (after := after) q
  have hPair {i j : Fin (cczGlobalJobs depth before after).length} (h : i = j)
      (u : Fin ((cczGlobalJobs depth before after)[i].realCopies depth) × Fin ((cczGlobalJobs depth before after)[i].resourceRows v))
      (w : Fin ((cczGlobalJobs depth before after)[j].realCopies depth) × Fin ((cczGlobalJobs depth before after)[j].resourceRows v))
      (hLeaf : u.1.val = w.1.val) (hRow : u.2.val = w.2.val) : HEq u w := by
    subst j
    exact heq_of_eq (Prod.ext (Fin.ext hLeaf) (Fin.ext hRow))
  exact hPair hJob _ _ rfl rfl

private def targetAuxBasis (p : TargetCCZAuxPacket) (x : Qubits ambient) : Report v :=
  fun u => packetBit (x (P.targetUseFreshPlacement (p,finProdFinEquiv u)))

private theorem targetAuxWord_packet (p : TargetCCZAuxPacket) (x : Qubits ambient) (u : Positions v) :
    packetBit (P.targetAuxWord p x (p.kind.flattenedResource v (p.row,u))) = P.targetAuxBasis p x u := by
  apply congrArg (packetBit ∘ x ∘ P.globalRosterWires)
  apply Sigma.ext rfl
  apply heq_of_eq
  exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

private theorem firstAuxColumn_ordinary (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p : TargetCCZAuxPacket) (hNot : p.kind ≠ .cnotPair) (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let a := firstAuxRoot (depth := depth) (before := before) (after := after) p
    forestColumn F.originalWirePlacement F.preparedLeaf a x =
      flatRootColumn p.kind v depth P.π (P.targetAuxBank a.1) (F.originalJobSecret a.1) (P.targetAuxWord p x) := by
  intro F a
  have hNotCCZ : p.kind ≠ .ccz := by cases p <;> simp [TargetCCZAuxPacket.kind]
  exact F.preparedRoot_onBits a.1 a.2 p.kind (targetCCZGlobalUseAuxJob_kind depth before after p) hNotCCZ hNot x

private theorem firstAuxColumn_zero (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (g : Fin 3) (s : Fin 2) (x : Qubits ambient) :
    let p := TargetCCZAuxPacket.lower g s
    let a := firstAuxRoot (depth := depth) (before := before) (after := after) p
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestColumn F.originalWirePlacement F.preparedLeaf a x =
      cipherBasis v (PreparationTreeKind.reportPerm v P.π) (P.targetAuxPacketPad A p) false (P.targetAuxBasis p x) := by
  intro p a F
  rw [P.firstAuxColumn_ordinary gates reports hDigits hSlots p
    (by change PreparationTreeKind.zero ≠ .cnotPair; decide) x]
  let bank := P.targetAuxBank a.1
  let pad := distillationReplayKey (PreparationTreeKind.zero.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth
  let w : Qubits (PreparationTreeKind.zero.resourceRows v) := P.targetAuxWord p x
  let bits := (bitsEquiv _).symm w
  change (wordPadMatrix pad *ᵥ PreparationTreeKind.zero.plainResourceColumn v _ P.π) bits = _
  rw [PreparationTreeKind.wordPad_plainResourceColumn_zero,PreparationTreeKind.binaryResourcePads_replayed]
  have hPad := P.targetAuxPacketPad_eq A p a.1 rfl
  have hBasis : PreparationTreeKind.zero.resourceReportEquiv v (bitsEquiv _ bits) p.row = P.targetAuxBasis p x := by
    funext u
    exact (flatRootColumn_vec (kind := .zero) v w p.row u).trans (P.targetAuxWord_packet p x u)
  exact congrArg₂ (fun key r => cipherBasis v (PreparationTreeKind.reportPerm v P.π) key false r) hPad.symm hBasis

private theorem firstAuxColumn_hadamard (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (g : Fin 4) (x : Qubits ambient) :
    let packet := TargetCCZAuxPacket.hadamard g
    let a := firstAuxRoot (depth := depth) (before := before) (after := after) (packet 0)
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestColumn F.originalWirePlacement F.preparedLeaf a x =
      encryptedHadamardResource v (PreparationTreeKind.reportPerm v P.π)
        (P.targetAuxPacketPad A (packet 0)) (P.targetAuxPacketPad A (packet 1))
        (P.targetAuxBasis (packet 0) x) (P.targetAuxBasis (packet 1) x) := by
  intro packet a F
  rw [P.firstAuxColumn_ordinary gates reports hDigits hSlots (packet 0)
    (by change PreparationTreeKind.hadamard ≠ .cnotPair; decide) x]
  let bank := P.targetAuxBank a.1
  let pad := distillationReplayKey (PreparationTreeKind.hadamard.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth
  let w : Qubits (PreparationTreeKind.hadamard.resourceRows v) := P.targetAuxWord (packet 0) x
  let bits := (bitsEquiv _).symm w
  change (wordPadMatrix pad *ᵥ PreparationTreeKind.hadamard.plainResourceColumn v _ P.π) bits = _
  rw [PreparationTreeKind.wordPad_plainResourceColumn_hadamard,PreparationTreeKind.binaryResourcePads_replayed]
  let key : RegisterKeys v 2 := nativePreparedPacketKeys .hadamard v bank 0 depth
  let basis : RegisterBasis v 2 := PreparationTreeKind.hadamard.resourceReportEquiv v (bitsEquiv _ bits)
  have hPad (r : Fin 2) : key r = P.targetAuxPacketPad A (packet r) :=
    (P.targetAuxPacketPad_eq A (packet r) a.1 rfl).symm
  have hBasis (r : Fin 2) : basis r = P.targetAuxBasis (packet r) x := by
    funext u
    refine (flatRootColumn_vec (kind := .hadamard) v w r u).trans ?_
    exact (congrArg packetBit (P.targetAuxWord_sameJob (packet 0) (packet r) rfl rfl x
      (PreparationTreeKind.hadamard.flattenedResource v (r,u)))).trans (P.targetAuxWord_packet (packet r) x u)
  change encryptedHadamardResource v (PreparationTreeKind.reportPerm v P.π) (key 0) (key 1) (basis 0) (basis 1) = _
  rw [hPad 0,hPad 1,hBasis 0,hBasis 1]

private theorem firstAuxColumn_gadget (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (g : Fin 3) (x : Qubits ambient) :
    let packet := TargetCCZAuxPacket.gadget g
    let origin := packet ((false,0),0)
    let a := firstAuxRoot (depth := depth) (before := before) (after := after) origin
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let order := F.originalJobSecret a.1
    forestColumn F.originalWirePlacement F.preparedLeaf a x =
      ∏ m : Bool, indexedCipherColumn (PreparationTreeKind.reportPerm v P.π)
        (fun e : GadgetMemberEndpoint 2 => P.targetAuxPacketPad A (packet ((m,e.1),e.2)))
        (decoratedRoutedMember (m ^^ order) 0 1)
        (fun e => P.targetAuxBasis (packet ((m,e.1),e.2)) x) := by
  intro packet origin a F order
  let hKind : (cczGlobalJobs depth before after)[a.1] = .cnotPair := targetCCZGlobalUseAuxJob_kind depth before after origin
  let bank := P.targetAuxBank a.1
  let word : Qubits (PreparationTreeKind.cnotPair.resourceRows v) := P.targetAuxWord origin x
  let pad := distillationReplayKey (PreparationTreeKind.cnotPair.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth
  let bits := (bitsEquiv _).symm word
  have hColumn : forestColumn F.originalWirePlacement F.preparedLeaf a x =
      (wordPadMatrix pad *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order P.π)
        ((gadgetTerminalLayer v).pullback bits) := by
    unfold forestColumn FourRosterReplay.preparedLeaf
    dsimp only
    have hNo : (cczGlobalJobs depth before after)[a.1] ≠ .ccz := fun h => by rw [hKind] at h; nomatch h
    rw [dif_pos hKind,if_neg hNo,if_neg hNo]
    exact decoratedRootColumn_cast hKind P.π bank order _
  rw [hColumn,PreparationTreeKind.wordPad_plainResourceColumn_decoratedPair]
  apply Finset.prod_congr rfl
  intro m _
  apply congrArg₂ (fun pads r => indexedCipherColumn (PreparationTreeKind.reportPerm v P.π)
    pads (decoratedRoutedMember (m ^^ order) 0 1) r)
  · funext e
    rw [PreparationTreeKind.binaryResourcePads_replayed]
    exact (P.targetAuxPacketPad_eq A (packet ((m,e.1),e.2)) a.1 rfl).symm
  · funext e u
    have hWord : bitsEquiv (PreparationTreeKind.cnotPair.resourceRows v) bits = word :=
      (bitsEquiv (PreparationTreeKind.cnotPair.resourceRows v)).apply_symm_apply word
    rw [hWord]
    let q := packet ((m,e.1),e.2)
    change packetBit (P.targetAuxWord origin x (PreparationTreeKind.cnotPair.flattenedResource v (q.row,u))) = _
    exact (congrArg packetBit (P.targetAuxWord_sameJob origin q rfl rfl x
      (PreparationTreeKind.cnotPair.flattenedResource v (q.row,u)))).trans (P.targetAuxWord_packet q x u)

private abbrev TargetUseJob := Fin 4 ⊕ (Fin 3 ⊕ (Fin 3 × Fin 2))

private def representative : TargetUseJob → TargetCCZAuxPacket
  | .inl g => .hadamard g 0
  | .inr (.inl g) => .gadget g ((false,0),0)
  | .inr (.inr (g,s)) => .lower g s

private def evaluationAuxRoot : TargetUseJob ↪ Root (depth := depth) (before := before) (after := after) where
  toFun j := firstAuxRoot (representative j)
  inj' := by
    intro j k h
    have hh : (representative j).jobOffset = (representative k).jobOffset :=
      Nat.add_left_cancel (congrArg (fun a : Root => a.1.val) h)
    rcases j with a | (a | ⟨g,s⟩) <;> rcases k with b | (b | ⟨g',s'⟩)
    all_goals simp only [representative,TargetCCZAuxPacket.jobOffset] at hh
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := a.isLt; have := b.isLt; omega
    · have := a.isLt; omega
    · have := a.isLt; have := b.isLt; omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
    · have := a.isLt; omega
    · have := b.isLt; omega
    · have := b.isLt; omega
    · have := s.isLt; have := s'.isLt
      have hg : g = g' := Fin.ext (by omega)
      have hs : s = s' := Fin.ext (by omega)
      exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext hg hs)

private theorem evaluationAux_finset :
    let kept (a : Root (depth := depth) (before := before) (after := after)) :=
      FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
    @Finset.filter _ kept (fun a => Classical.propDecidable (kept a)) Finset.univ = Finset.univ.map evaluationAuxRoot := by
  intro kept
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · rintro ⟨hLeaf,hFirst,hLast⟩
    let i := a.1.val-before.length
    have hLength : cczEvaluationJobs.length = 14 := rfl
    have hi : 1 ≤ i ∧ i < 14 := by unfold i; omega
    have hIndex : ∃ j : TargetUseJob, (representative j).jobOffset = i := by
      by_cases hH : i < 5
      · exact ⟨.inl ⟨i-1,by omega⟩,by change 1+(i-1) = i; omega⟩
      by_cases hG : i < 8
      · exact ⟨.inr (.inl ⟨i-5,by omega⟩),by change 5+(i-5) = i; omega⟩
      · let g : Fin 3 := ⟨(i-8)/2,by omega⟩
        let s : Fin 2 := ⟨(i-8)%2,by omega⟩
        exact ⟨.inr (.inr (g,s)),by change 8+2*((i-8)/2)+(i-8)%2 = i; omega⟩
    obtain ⟨j,hj⟩ := hIndex
    let p := representative j
    have hj' : (evaluationAuxRoot j).1 = a.1 := Fin.ext (by
      change before.length+p.jobOffset = a.1.val
      change p.jobOffset = i at hj
      have : before.length ≤ a.1.val := hFirst.le
      rw [hj]
      exact Nat.add_sub_of_le this)
    have hKind : (cczGlobalJobs depth before after)[a.1] = p.kind :=
      (congrArg (cczGlobalJobs depth before after).get hj'.symm).trans
        (targetCCZGlobalUseAuxJob_kind depth before after p)
    have hNot : p.kind ≠ .ccz := by cases p <;> simp [TargetCCZAuxPacket.kind]
    have hRoot := hLeaf.resolve_left (fun h => hNot (hKind.symm.trans h))
    refine ⟨j,Sigma.ext hj' ?_⟩
    have hEq {b c : Fin (cczGlobalJobs depth before after).length} (h : b = c)
        (l : Fin ((cczGlobalJobs depth before after)[b].realCopies depth))
        (r : Fin ((cczGlobalJobs depth before after)[c].realCopies depth)) (e : l.val = r.val) : HEq l r := by
      subst c
      exact heq_of_eq (Fin.ext e)
    exact hEq hj' _ _ hRoot.symm
  · rintro ⟨j,rfl⟩
    refine ⟨Or.inr rfl,?_,?_⟩
    · change before.length < before.length+(representative j).jobOffset
      rcases j with a | (a | ⟨g,s⟩) <;> simp only [representative,TargetCCZAuxPacket.jobOffset] <;> omega
    · have h := (List.getElem?_eq_some_iff.mp (representative j).rosterKind).choose
      change before.length+(representative j).jobOffset < before.length+cczEvaluationJobs.length
      exact Nat.add_lt_add_left h _

private theorem targetFreshAux_factors (A : TargetCCZAuxiliaryBank v before.length depth P.roster)
    (order : Fin 3 → Bool) (x : Qubits ambient) :
    let π := PreparationTreeKind.reportPerm v P.π
    targetCCZFreshResource π order (P.targetAuxPacketPad A) P.targetUseFreshPlacement x =
      (∏ g : Fin 4, encryptedHadamardResource v π (P.targetAuxPacketPad A (.hadamard g 0))
        (P.targetAuxPacketPad A (.hadamard g 1)) (P.targetAuxBasis (.hadamard g 0) x) (P.targetAuxBasis (.hadamard g 1) x)) *
      (∏ g : Fin 3, (∏ m : Bool, indexedCipherColumn π
        (fun e : GadgetMemberEndpoint 2 => P.targetAuxPacketPad A (.gadget g ((m,e.1),e.2)))
        (decoratedRoutedMember (m ^^ order g) 0 1)
        (fun e => P.targetAuxBasis (.gadget g ((m,e.1),e.2)) x)) *
        ∏ s : Fin 2, cipherBasis v π (P.targetAuxPacketPad A (.lower g s)) false (P.targetAuxBasis (.lower g s) x)) := by
  intro π
  let part (g : Fin 3) (b : Bool) := indexedCipherColumn π
    (fun e : GadgetMemberEndpoint 2 => P.targetAuxPacketPad A (.gadget g ((b ^^ order g,e.1),e.2)))
    (decoratedRoutedMember b 0 1)
    (fun e => P.targetAuxBasis (.gadget g ((b ^^ order g,e.1),e.2)) x)
  let keys : UseBankPacket → Pad (Positions v) := Sum.elim (fun _ => ⟨0,0⟩)
    (P.targetAuxPacketPad A ∘ targetCCZFreshAuxRole order)
  let b : RegisterBasis v (Fintype.card UseBankPacket) := Sum.elim (fun _ => 0)
    (fun p => P.targetAuxBasis (targetCCZFreshAuxRole order p) x) ∘ useBankPacketIndex.symm
  have hKeys (g : Fin 3) (m : Bool) : keys ∘ targetUseMemberPacket g m =
      fun e : GadgetMemberEndpoint 2 => P.targetAuxPacketPad A (.gadget g ((m ^^ order g,e.1),e.2)) := by
    funext e
    rfl
  have hBits (g : Fin 3) (m : Bool) : b ∘ useBankPacketIndex ∘ targetUseMemberPacket g m =
      fun e : GadgetMemberEndpoint 2 => P.targetAuxBasis (.gadget g ((m ^^ order g,e.1),e.2)) x := by
    funext e
    unfold b
    simp only [Function.comp_apply,Equiv.symm_apply_apply,targetUseMemberPacket]
    rfl
  have hHad (g : Fin 4) (r : Fin 2) : b (useBankPacketIndex (.inr (.inl (g,r)))) = P.targetAuxBasis (.hadamard g r) x := by
    unfold b
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  have hLower (g : Fin 3) (s : Fin 2) : b (useBankPacketIndex (targetUseLowerPacket g s)) = P.targetAuxBasis (.lower g s) x := by
    unfold b
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  have hRoute (g : Fin 3) : (∏ m : Bool, part g m) = ∏ m : Bool, indexedCipherColumn π
      (fun e : GadgetMemberEndpoint 2 => P.targetAuxPacketPad A (.gadget g ((m,e.1),e.2)))
      (decoratedRoutedMember (m ^^ order g) 0 1)
      (fun e => P.targetAuxBasis (.gadget g ((m,e.1),e.2)) x) := by
    have hUndo (m : Bool) : ((m ^^ order g) ^^ order g) = m := by
      simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    let E : Bool ≃ Bool := ⟨(fun m => m ^^ order g),(fun m => m ^^ order g),hUndo,hUndo⟩
    calc
      _ = ∏ m : Bool, part g (E m) := (Equiv.prod_comp E (part g)).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro m _
        change part g (m ^^ order g) = _
        simp only [part,hUndo]
  change targetCCZPreparedAuxColumn π keys b = _
  unfold targetCCZPreparedAuxColumn
  simp only [hKeys,hBits,hHad,hLower]
  change (∏ g : Fin 4, encryptedHadamardResource v π (P.targetAuxPacketPad A (.hadamard g 0))
    (P.targetAuxPacketPad A (.hadamard g 1)) (P.targetAuxBasis (.hadamard g 0) x) (P.targetAuxBasis (.hadamard g 1) x)) *
      (∏ g : Fin 3, (∏ m : Bool, part g m) * ∏ s : Fin 2,
        cipherBasis v π (P.targetAuxPacketPad A (.lower g s)) false (P.targetAuxBasis (.lower g s) x)) = _
  simp only [hRoute]

/-- The thirteen future auxiliary jobs in the original CCZ interval are
exactly the fixed native resource consumed by the target actor. Their
keys and physical wires come from those same selected Four roots. -/
theorem selectedCCZInterval_targetAux (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (order : Fin 3 → Bool)
    (hOrder : ∀ g, order g = (P.fourRosterReplay gates reports hDigits hSlots).originalJobSecret
      (targetCCZGlobalUseAuxJob depth before after (.gadget g ((false,0),0)))) (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement
      (fun a => FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length)
      F.preparedLeaf x =
      targetCCZFreshResource (PreparationTreeKind.reportPerm v P.π) order (P.targetAuxPacketPad A) P.targetUseFreshPlacement x := by
  intro F
  let keep (a : Root (depth := depth) (before := before) (after := after)) :=
    FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
  let selected := @Finset.filter _ keep (fun a => Classical.propDecidable (keep a)) Finset.univ
  let chosen : TargetUseJob ↪ Root (depth := depth) (before := before) (after := after) := evaluationAuxRoot
  have hSelected : selected = Finset.univ.map chosen :=
    evaluationAux_finset (depth := depth) (before := before) (after := after)
  change (∏ a ∈ selected, forestColumn F.originalWirePlacement F.preparedLeaf a x) = _
  rw [hSelected,Finset.prod_map,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
  rw [P.targetFreshAux_factors]
  simp only [chosen,evaluationAuxRoot,Function.Embedding.coeFn_mk,representative]
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl (fun g _ => P.firstAuxColumn_hadamard gates reports hDigits hSlots A g x)
  congr 1
  · exact Finset.prod_congr rfl (fun g _ => by
      rw [hOrder g]
      exact P.firstAuxColumn_gadget gates reports hDigits hSlots A g x)
  · exact Finset.prod_congr rfl (fun g _ => Finset.prod_congr rfl
      (fun s _ => P.firstAuxColumn_zero gates reports hDigits hSlots A g s x))

/-- The order table consumed by the target verifier reads the same
original word as the surviving physical Four gadget root. -/
theorem targetSecretOrder_eq_originalJobSecret (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (g : Fin 3) :
    let orders := FourRosterReplay.secrets P.tapes
    targetCCZSecretOrder before.length orders g = (P.fourRosterReplay gates reports hDigits hSlots).originalJobSecret
      (targetCCZGlobalUseAuxJob depth before after (.gadget g ((false,0),0))) := by
  intro orders
  let j := targetCCZGlobalUseAuxJob depth before after (.gadget g ((false,0),0))
  have h : j.val < orders.length := by
    change j.val < (P.tapes.map (fun w => w.getD 0 false)).length
    rw [List.length_map,← P.tapes_length]
    exact j.isLt
  change orders.getD j.val false = orders[j.val]
  exact List.getD_eq_getElem _ _ h

/-- Replace the frozen target resource by the completed original CCZ
root and the untouched selected Four columns in its own interval. -/
theorem targetFrozenCCZResource_eq_originalAux (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hDepth : 0 < depth) (node : ℕ) (state : NativeCCZKeyState v)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (x : Qubits ambient) :
    let π := PreparationTreeKind.reportPerm v P.π
    let order := targetCCZSecretOrder before.length (FourRosterReplay.secrets P.tapes)
    let magic := targetCCZRootPlacement P hDepth node state
    let key := state.live magic (targetCCZRootOrigin P hDepth node state hDigits)
    let F := P.fourRosterReplay gates reports hDigits hSlots
    targetFrozenCCZResource P hDepth hDigits node state π order A x =
      authenticatedMagicColumn π key (ambientPacketBasis magic x).1 *
        forestSelectedProduct F.originalWirePlacement
          (fun a => FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length)
          F.preparedLeaf x := by
  intro π order magic key F
  have hAux := P.selectedCCZInterval_targetAux gates reports hDigits hSlots A order
    (P.targetSecretOrder_eq_originalJobSecret gates reports hDigits hSlots) x
  change authenticatedMagicColumn π key (ambientPacketBasis magic x).1 *
      targetCCZFreshResource π order (P.targetAuxPacketPad A) P.targetUseFreshPlacement x = _
  exact congrArg (authenticatedMagicColumn π key (ambientPacketBasis magic x).1 * ·) hAux.symm

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
