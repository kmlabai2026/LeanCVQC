import Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedPacketProduct
import Theorems.Lem_QSampVerif_CCZNativePreparedAuxColumns
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreparedMembers
import Theorems.Lem_QSampVerif_ProtocolPreparedBinaryResource

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

private noncomputable def originalAuxLogicalColumn (v : ℕ) (kind : PreparationTreeKind) (order : Bool)
    (x : RegisterBasis v kind.logicalWires) : ℂ :=
  encodeRegister v kind.logicalWires (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun b (_ : Unit) => runLayer (kind.logicalWord order) (zeroState kind.logicalWires) b) x ()

private theorem originalAuxLogicalColumn_weight (v : ℕ) (kind : PreparationTreeKind) (order : Bool) :
    nativePlainMass (originalAuxLogicalColumn v kind order) = 1 := by
  unfold nativePlainMass originalAuxLogicalColumn
  rw [encodeRegister_total_weight]
  exact (runLayered_preserves_born_weight [kind.logicalWord order] (zeroState kind.logicalWires)).trans
    (bornWeight_zeroState _)

private def originalAuxCNOTChart :
    (Σ _ : Bool, GadgetMemberEndpoint 2) ≃ Fin PreparationTreeKind.cnotPair.logicalWires :=
  let E : (Σ _ : Bool, GadgetMemberEndpoint 2) ≃ GadgetEndpoint 2 :=
    ⟨fun a => ((a.1,a.2.1),a.2.2),fun a => ⟨a.1.1,(a.1.2,a.2)⟩,fun _ => rfl,fun _ => rfl⟩
  E.trans PreparationTreeKind.cnotGadgetEndpoints

private theorem originalAuxCNOTChart_at (m : Bool) (r : GadgetMemberEndpoint 2) :
    originalAuxCNOTChart ⟨m,r⟩ = PreparationTreeKind.cnotGadgetEndpoints ((m,r.1),r.2) := rfl

private noncomputable def originalAuxMemberColumn (v : ℕ) (order m : Bool)
    (x : GadgetMemberEndpoint 2 → Report v) : ℂ :=
  indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) (decoratedRoutedMember (m ^^ order) 0 1) x

/-- Before its original packet keys are applied, the future auxiliary
column is the actual normalized prepared resource with its original
job order. The CNOT job uses the two original decorated alternatives. -/
noncomputable def originalAuxRootBareColumn (v : ℕ) (order : Bool) :
    (a : CCZPreparedAuxJob) → RegisterBasis v a.kind.logicalWires → ℂ
  | .inl _, x => originalAuxLogicalColumn v .zero order x
  | .inr (.inl _), x => originalAuxLogicalColumn v .plus order x
  | .inr (.inr (.inl _)), x => originalAuxLogicalColumn v .hadamard order x
  | .inr (.inr (.inr _)), x =>
      ∏ m : Bool, originalAuxMemberColumn v order m (fun r => x (originalAuxCNOTChart ⟨m,r⟩))

theorem originalAuxRootBareColumn_weight (v : ℕ) (order : Bool) (a : CCZPreparedAuxJob) :
    nativePlainMass (originalAuxRootBareColumn v order a) = 1 := by
  rcases a with a | (a | (a | a))
  · exact originalAuxLogicalColumn_weight v .zero order
  · exact originalAuxLogicalColumn_weight v .plus order
  · exact originalAuxLogicalColumn_weight v .hadamard order
  · let E := originalAuxCNOTChart.symm.arrowCongr (Equiv.refl (Report v))
    let ψ (x : (Σ _ : Bool, GadgetMemberEndpoint 2) → Report v) :=
      ∏ m : Bool, originalAuxMemberColumn v order m (fun r => x ⟨m,r⟩)
    calc
      _ = nativePlainMass ψ := E.sum_comp (fun x => ‖ψ x‖ ^ 2)
      _ = ∏ m : Bool, nativePlainMass (originalAuxMemberColumn v order m) :=
        originalCCZPacketProduct_weight (originalAuxMemberColumn v order)
      _ = 1 := Finset.prod_eq_one (fun m _ =>
        targetUseMemberColumn_weight (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) (m ^^ order))

private theorem originalAuxCNOTColumn_pad {v : ℕ} (π : Equiv.Perm (Positions v)) (j : Fin 42)
    (order : Bool) (k : RegisterKeys v PreparationTreeKind.cnotPair.logicalWires)
    (x : RegisterBasis v PreparationTreeKind.cnotPair.logicalWires) :
    (packetBankPadMatrix π k *ᵥ originalAuxRootBareColumn v order (.inr (.inr (.inr j)))) x =
      ∏ m : Bool, indexedCipherColumn π
        (fun r : GadgetMemberEndpoint 2 => k (originalAuxCNOTChart ⟨m,r⟩))
        (decoratedRoutedMember (m ^^ order) 0 1) (fun r => x (originalAuxCNOTChart ⟨m,r⟩)) := by
  let E := originalAuxCNOTChart
  let clear : RegisterBasis v PreparationTreeKind.cnotPair.logicalWires → ℂ :=
    originalAuxRootBareColumn v order (.inr (.inr (.inr j)))
  let ψ (a : (Σ _ : Bool, GadgetMemberEndpoint 2) → Report v) :=
    ∏ m : Bool, originalAuxMemberColumn v order m (fun r => a ⟨m,r⟩)
  have hBare : (fun a : (Σ _ : Bool, GadgetMemberEndpoint 2) → Report v =>
      clear (a ∘ E.symm)) = ψ := by
    funext a
    unfold clear originalAuxRootBareColumn ψ
    apply Finset.prod_congr rfl
    intro m _
    apply congrArg (originalAuxMemberColumn v order m)
    funext r
    exact congrArg a (E.symm_apply_apply ⟨m,r⟩)
  change (packetBankPadMatrix π k *ᵥ clear) x = _
  rw [packetBankPadMatrix_at_equiv E π k clear x,hBare,originalCCZPacketProduct_pad]
  apply Finset.prod_congr rfl
  intro m _
  rw [packetBankPadMatrix_mulVec,indexedCipherColumn_removePads]
  rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Each original prepared future resource appears with its own exact
surviving original Four keys on the actual packet positions. -/
theorem originalAuxRootColumn_packetPad
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) (x : Qubits ambient) :
    let order := P.auxOriginalOrder gates reports hDigits hSlots node a
    let k (r : Fin a.kind.logicalWires) := P.originalPacketPad (.inr (node,a.nodePacket r)) hDigits
    let y (r : Fin a.kind.logicalWires) := P.auxPacketBasis node x (a.nodePacket r)
    P.auxRootColumn gates reports hDigits hSlots node a x =
      (packetBankPadMatrix (PreparationTreeKind.reportPerm v P.π) k *ᵥ originalAuxRootBareColumn v order a) y := by
  intro order k y
  by_cases hC : a.kind = .cnotPair
  · have hJob : ∃ j : Fin 42, a = .inr (.inr (.inr j)) := by
      rcases a with a | (a | (a | a))
      · change PreparationTreeKind.zero = .cnotPair at hC
        cases hC
      · change PreparationTreeKind.plus = .cnotPair at hC
        cases hC
      · change PreparationTreeKind.hadamard = .cnotPair at hC
        cases hC
      · exact ⟨a,rfl⟩
    obtain ⟨j,rfl⟩ := hJob
    exact (P.auxRootColumn_cnotPair gates reports hDigits hSlots node j x).trans
      (originalAuxCNOTColumn_pad (PreparationTreeKind.reportPerm v P.π) j order k y).symm
  · have hCCZ : a.kind ≠ .ccz := by
      intro h
      rcases a with a | (a | (a | a)) <;> cases h
    let bank := P.auxRootBank node a
    let p := distillationReplayKey (a.kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth
    let w := (bitsEquiv (a.kind.resourceRows v)).symm (P.auxRootWord node a x)
    let π := PreparationTreeKind.reportPerm v P.π
    have hRoot : P.auxRootColumn gates reports hDigits hSlots node a x =
        (wordPadMatrix p *ᵥ a.kind.plainResourceColumn v order P.π) w := by
      rw [P.auxRootColumn_basic gates reports hDigits hSlots node a x hCCZ hC]
      rfl
    have hRead : a.kind.resourceReportEquiv v (bitsEquiv _ w) = y := by
      exact funext (fun r => P.auxRootReport node a r x)
    have hPad : a.kind.binaryResourcePads v p = k := by
      have hNative : nativePreparedPacketKeys a.kind v bank 0 depth =
          distillationReplayPacketKey (a.kind.distillationOrientation v) bank 0 depth := by
        rcases a with a | (a | (a | a))
        · rfl
        · rfl
        · rfl
        · exact False.elim (hC rfl)
      rw [PreparationTreeKind.binaryResourcePads_replayed,← hNative]
      exact funext (fun r => (P.auxRootPad node a hDigits r).symm)
    have hClear : originalAuxRootBareColumn v order a = originalAuxLogicalColumn v a.kind order := by
      rcases a with a | (a | (a | a))
      · rfl
      · rfl
      · rfl
      · exact False.elim (hC rfl)
    rw [hRoot,PreparationTreeKind.wordPad_plainResourceColumn,hRead,hPad,hClear]
    rw [packetBankPadMatrix_mulVec]
    change _ = applyRegisterPads π k (fun b (_ : Unit) => originalAuxLogicalColumn v a.kind order b) y ()
    exact (applyRegisterPads_encodeRegister _ _ _ _ _).symm

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
