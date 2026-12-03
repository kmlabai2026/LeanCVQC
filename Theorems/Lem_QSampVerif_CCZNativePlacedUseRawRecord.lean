import Theorems.Lem_QSampVerif_CCZNativeHonestControlledUse
import Theorems.Lem_QSampVerif_CCZNativePlacedUseLayer
import Theorems.Lem_QSampVerif_CCZUseHonestNormalization

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose
open scoped BigOperators Classical

private def nativeUseDirectCut (j : Fin 3) : Fin 10 := ![1,5,7] j

private def hadamardUseReportIndex (g : Fin 4) : Fin 2 ≃ Fin (cczUseReadWord (cczUseOpenHadamard g)).length :=
  finCongr (by fin_cases g <;> rfl)

private def controlledUseReportIndex (g : Fin 3) : Fin 8 × Bool ≃ Fin (cczUseReadWord (cczUseControlCut g)).length :=
  (((Equiv.refl (Fin 8)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (by fin_cases g <;> rfl))

abbrev nativeControlledUseReportIndex (g : Fin 3) := controlledUseReportIndex g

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

private def rawRecordUseBankReports {v : ℕ} (raw : UseRawRecord v) : CCZGlobalPreparationLayout.UseBankReports v := by
  let H (g : Fin 4) (r : Fin 2) := ![(raw.1 g).1,(raw.1 g).2] r
  let G (g : Fin 3) (r : Fin (cczUseReadWord (cczUseControlCut g)).length) :=
    let p := (controlledUseReportIndex g).symm r
    if p.2 then (raw.2.1 g p.1).2 else (raw.2.1 g p.1).1
  intro s
  refine Fin.cases (H 0) (fun t => ?_) s
  refine Fin.cases (fun _ => raw.2.2 0) (fun t => ?_) t
  refine Fin.cases (H 1) (fun t => ?_) t
  refine Fin.cases (G 0) (fun t => ?_) t
  refine Fin.cases (H 2) (fun t => ?_) t
  refine Fin.cases (fun _ => raw.2.2 1) (fun t => ?_) t
  refine Fin.cases (G 1) (fun t => ?_) t
  refine Fin.cases (fun _ => raw.2.2 2) (fun t => ?_) t
  refine Fin.cases (G 2) (fun t => ?_) t
  exact Fin.cases (H 3) (fun t => t.elim0) t

/-- Each native packet report appears once in the regrouped strict raw
record, including the interleaved X and Z words of all eight Bell pairs. -/
def useBankRawRecordEquiv (v : ℕ) : CCZGlobalPreparationLayout.UseBankReports v ≃ UseRawRecord v where
  toFun := useBankRawRecord
  invFun := rawRecordUseBankReports
  left_inv raw := by
    funext s j
    fin_cases s
    all_goals
      first | change Fin 1 at j | change Fin 2 at j | change Fin 16 at j
      fin_cases j <;> rfl
  right_inv raw := by
    apply Prod.ext
    · funext g
      fin_cases g <;> rfl
    · apply Prod.ext
      · funext g p
        fin_cases g <;> fin_cases p <;> rfl
      · funext j
        fin_cases j <;> rfl

/-- The original physical report tables and lower-track indices have the
normalized honest branch weights of the chronological strict decoder. -/
theorem useBankNativeAcceptedCoeff_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) :
    (∑ raw : CCZGlobalPreparationLayout.UseBankReports v × (Fin 3 → Fin 2 → Report v),
      ‖nativeAcceptedCoeff split tracks π aux initial (useBankRawRecord raw.1) raw.2‖ ^ 2) = 1 := by
  let e := (useBankRawRecordEquiv v).prodCongr (Equiv.refl (Fin 3 → Fin 2 → Report v))
  exact (Equiv.sum_comp e (fun x => ‖nativeAcceptedCoeff split tracks π aux initial x.1 x.2‖ ^ 2)).trans
    (nativeAcceptedCoeff_total split tracks π aux initial)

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
