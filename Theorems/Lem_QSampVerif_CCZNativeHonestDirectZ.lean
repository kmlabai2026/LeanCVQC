import Theorems.Lem_QSampVerif_CCZNativeUseWorking
import Theorems.Lem_QSampVerif_CCZNativePhysicalReadSplit
import Theorems.Lem_QSampVerif_AuthenticatedLastRead

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- The two computational-basis reads in the original injection word. -/
def nativeUseZCut (z : Fin 2) : Fin 10 := ![5,7] z

theorem nativeUseZ_count (z : Fin 2) :
    nativeUseWorkingCount (nativeUseZCut z).succ + 1 = nativeUseWorkingCount (nativeUseZCut z).castSucc := by
  fin_cases z <;> rfl

namespace CCZTreeNode

/-- A direct Z read removes the last working packet and leaves each original
address in the shorter working prefix untouched. -/
theorem useWorkingBank_directZ_next {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (z : Fin 2) (j : Fin (nativeUseWorkingCount (nativeUseZCut z).succ)) :
    node.useWorkingBank member i (nativeUseZCut z).castSucc (j.castSucc.cast (nativeUseZ_count z)) =
      node.useWorkingBank member i (nativeUseZCut z).succ j := by
  fin_cases z
  · change Fin 4 at j
    fin_cases j <;> rfl
  · change Fin 3 at j
    fin_cases j <;> rfl

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (z : Fin 2)

/-- The original direct Z command reads the last live packet in full. -/
noncomputable def useDirectZPlace : Fin 1 × Fin (3*7^v) ↪ Fin ambient where
  toFun p := P.useWorkingPlace node member i (nativeUseZCut z).castSucc
    ((Fin.last (nativeUseWorkingCount (nativeUseZCut z).succ)).cast (nativeUseZ_count z),p.2)
  inj' := fun _ _ h => Prod.ext (Subsingleton.elim _ _)
    (congrArg (Prod.snd : Fin (nativeUseWorkingCount (nativeUseZCut z).castSucc) × Fin (3*7^v) → Fin (3*7^v))
      ((P.useWorkingPlace node member i (nativeUseZCut z).castSucc).injective h))

private theorem useDirectZ_eval :
    packetCliffordEval (cczUseReadGateWord (nativeUseZCut z)) (cczUseReadWord (nativeUseZCut z))
      (P.useReadPlace node member split tracks i (nativeUseZCut z)) =
        nativePacketReadEval .z (P.useDirectZPlace node member i z) := by
  fin_cases z <;> rfl

private theorem useDirectZ_snoc (x : Qubits ambient) :
    (ambientPacketBasis (P.useWorkingPlace node member i (nativeUseZCut z).castSucc) x).1 ∘
      (finCongr (nativeUseZ_count z)) =
      Fin.snoc (ambientPacketBasis (P.useWorkingPlace node member i (nativeUseZCut z).succ) x).1
        ((ambientPacketBasis (P.useDirectZPlace node member i z) x).1 0) := by
  funext j p
  refine Fin.lastCases ?_ (fun r => ?_) j
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc,Function.comp_apply,ambientPacketBasis_used,ambientPacketBasis_used]
    unfold useWorkingPlace CCZTreeNode.placePackets
    change packetBit (x (P.place (node.useWorkingBank member i (nativeUseZCut z).castSucc
      (r.castSucc.cast (nativeUseZ_count z)),finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (nativeUseZCut z).succ r,finProdFinEquiv p)))
    rw [node.useWorkingBank_directZ_next member i z]

/-- Each original Z command has its strict raw-report branch factor in
front of the authenticated logical trailing-packet read. Other physical
coordinates can contribute arbitrary reference amplitudes. -/
theorem useDirectZCommand_honestFactor {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseZCut z).succ+1))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseZCut z).succ+1) → Ref → ℂ) (x : Qubits ambient) :
    let s := nativeUseZCut z
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
    let b := nativeRawPacket (HonestSourceEval.evalReport E (1*(3*7^v)) x) (0 : Fin 1)
    let a := (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1
    runLayered E.circ (fun y => encodeRegister v _ π keys ψ
      ((ambientPacketBasis (P.useWorkingPlace node member i s.castSucc) y).1 ∘ finCongr (nativeUseZ_count z)) (memory y)) x =
    match decodeRawZ (strictDecZ (Steane.checks v)) π (keys (Fin.last _)) b with
    | none => 0
    | some label => zBranchScale v (keys (Fin.last _)) b *
        encodeRegister v _ π (fun j => keys j.castSucc) (logicalReadLast .z label ψ) a (memory x) := by
  intro s E b a
  let R := P.useDirectZPlace node member i z
  let F := nativePacketReadEval .z R
  have he : E = F := P.useDirectZ_eval node member split tracks i z
  have hCircuit : (E.circ : Layered ambient) = [] := by
    have h := congrArg Prod.fst (EvalCircuit.restrictWires_congr (ambient := ambient)
      (show E.N = ambient from rfl) (show F.N = ambient from rfl) he)
    exact h
  have hb : b = (ambientPacketBasis R x).1 0 := by
    have hReport : HonestSourceEval.evalReport E (1*(3*7^v)) x = HonestSourceEval.evalReport F (1*(3*7^v)) x :=
      EvalCircuit.evalReport_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl) he _ x
    have h := packetCliffordEval_rawPacket_of_length R [] [0] (show ([0] : List (Fin 1)).length = 1 from rfl) x (0 : Fin 1)
    exact (congrArg (fun w => nativeRawPacket w (0 : Fin 1)) hReport).trans h
  rw [hCircuit]
  change encodeRegister v _ π keys ψ ((ambientPacketBasis (P.useWorkingPlace node member i s.castSucc) x).1 ∘
    finCongr (nativeUseZ_count z)) (memory x) = _
  rw [P.useDirectZ_snoc node member i z,← hb]
  exact (physicalReadLast_eq_basisAmplitude .z b (encodeRegister v _ π keys ψ) a (memory x)).symm.trans
    (physicalReadLast_z π keys ψ b a (memory x))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
