import Theorems.Lem_QSampVerif_CCZNativeHonestControlledUse
import Theorems.Lem_QSampVerif_CCZNativePlacedUseLayer

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose

private def nativeUseDirectCut (j : Fin 3) : Fin 10 := ![1,5,7] j

private def hadamardUseReportIndex (g : Fin 4) : Fin 2 ≃ Fin (cczUseReadWord (cczUseOpenHadamard g)).length :=
  finCongr (by fin_cases g <;> rfl)

private def controlledUseReportIndex (g : Fin 3) : Fin 8 × Bool ≃ Fin (cczUseReadWord (cczUseControlCut g)).length :=
  (((Equiv.refl (Fin 8)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (by fin_cases g <;> rfl))

private def directUseReportIndex (j : Fin 3) : Fin (cczUseReadWord (nativeUseDirectCut j)).length :=
  ⟨0,by fin_cases j <;> decide⟩

/-- Read each original grouped raw packet word in the fixed native verifier
record order, without changing any of its actual physical coordinates. -/
def useBankRawRecord {v : ℕ} (raw : CCZGlobalPreparationLayout.UseBankReports v) : UseRawRecord v :=
  (fun g => (raw (cczUseOpenHadamard g) (hadamardUseReportIndex g 0),
    raw (cczUseOpenHadamard g) (hadamardUseReportIndex g 1)),
   fun g p => (raw (cczUseControlCut g) (controlledUseReportIndex g (p,false)),
     raw (cczUseControlCut g) (controlledUseReportIndex g (p,true))),
   fun j => raw (nativeUseDirectCut j) (directUseReportIndex j))

/-- The two lower tracks of the actually selected controlled member remain
as basis labels in its full physical bank. -/
def useBankLowerSlot (selected : Fin 3 → Bool) (g : Fin 3) (r : Fin 2) : UseBankPacket :=
  .inr (.inr (.inl (g,((selected g,false,true,r),1))))

noncomputable def useBankLowerReport {v : ℕ} (selected : Fin 3 → Bool)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) (g : Fin 3) (r : Fin 2) : Report v :=
  a (useBankPacketIndex (useBankLowerSlot selected g r))

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3)

/-- The lower output report in the controlled Bell coefficient is read
from the original packet coordinate saved by the whole-bank branch. -/
theorem useControlledSpectators_lower {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (x : Qubits ambient) (r : Fin 2) :
    (P.useControlledSpectators node member split tracks i g memory
      (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2).1 (tracks.symm (true,r)) =
      useBankLowerReport (member node i) (ambientPacketBasis (P.useBankPlace node member i) x).1 g r := by
  funext p
  unfold useBankLowerReport
  rw [ambientPacketBasis_used,P.useBankPlace_packet]
  change packetBit (x (P.place (useControlledOutputPacket node member tracks i g (tracks.symm (true,r)),finProdFinEquiv p))) =
    packetBit (x (P.place (node.useBankPacket member i (useBankLowerSlot (member node i) g r),finProdFinEquiv p)))
  unfold useControlledOutputPacket
  rw [tracks.apply_symm_apply]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
