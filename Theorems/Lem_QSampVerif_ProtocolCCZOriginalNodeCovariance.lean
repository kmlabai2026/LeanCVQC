import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadFibre
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeSend
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlSuffix

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

namespace CCZGlobalPreparationLayout

theorem originalCCZSelectedNodeFields_eq_of_jobs {v depth ambient : ℕ}
    {before after before' after' : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (hJob : cczGlobalJobs depth before after = cczGlobalJobs depth before' after')
    (hPos : before.length = before'.length) (hPlace : P.place = Q.place)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ)
    (prover : Prover) (a : Path prover start Rounds) (left right : Transcript) (hLength : left.length = right.length) :
    NativePacketPathFields.adaptive prover (P.originalCCZSelectedNodeNext node member split tracks start gates reports cap)
      start Rounds a left =
    NativePacketPathFields.adaptive prover (Q.originalCCZSelectedNodeNext node member split tracks start gates reports cap)
      start Rounds a right := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJob hPos
  exact P.originalCCZSelectedNodeFields_eq_of_place Q hPlace node member split tracks start gates reports cap prover a left right hLength

end CCZGlobalPreparationLayout

namespace NativeCCZRun.SuffixGeometryOn

variable {v depth ambient : ℕ} {R T : NativeCCZRun v depth ambient} {past : ℕ}

theorem otherRoot_beforeLength (h : R.SuffixGeometryOn T (past*Rounds)) (j : Roots R) :
    (R.rootAt j).before.length = (T.rootAt (h.otherRoot j)).before.length := by
  let k := h.otherRoot j
  rw [(R.rootAt j).prefixLength,(T.rootAt k).prefixLength]
  exact Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans
    ((congrArg (fun jobs => (cczRootJobIndices jobs)[j.val]?) h.jobs).trans (List.getElem?_eq_getElem k.isLt)))

end NativeCCZRun.SuffixGeometryOn

namespace OriginalCCZNodeRealization

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}

private theorem fields_cast {l r : ℕ} (h : l = r) (P : Prover)
    (left right : (n : ℕ) → Transcript → Str)
    (t u : Transcript) (a : Path P l Rounds) (z : Path P r Rounds) (he : HEq a z)
    (hFields : NativePacketPathFields.adaptive P (left l) l Rounds a t =
      NativePacketPathFields.adaptive P (right l) l Rounds a u) :
    NativePacketPathFields.adaptive P (left l) l Rounds a t =
      NativePacketPathFields.adaptive P (right r) r Rounds z u := by
  subst r
  rw [← eq_of_heq he]
  exact hFields

/-- The original ciphertext fields of a native node read only the
disclosed physical geometry, fixed clock and common original reply. -/
theorem publicFields_eq_of_geometry (w z : OriginalCCZNodeRealization v depth ambient lam C P V x start gates reports split tracks)
    (hPos : (w.run.rootAt w.root).before.length = (z.run.rootAt z.root).before.length)
    (hPlace : w.nativeLayout.place = z.nativeLayout.place)
    (hNode : w.node = z.node) (hMember : w.member w.root = z.member z.root)
    (hClock : w.clock = z.clock) (hRaw : HEq w.raw z.raw) :
    w.publicFields = z.publicFields := by
  have hJob := (w.run.rootAt w.root).jobsEq.symm.trans (w.jobs.trans (z.jobs.symm.trans (z.run.rootAt z.root).jobsEq))
  have hLength := w.length.trans (hClock.trans z.length.symm)
  have h := w.nativeLayout.originalCCZSelectedNodeFields_eq_of_jobs z.nativeLayout hJob hPos hPlace
    w.node (w.member w.root) split tracks w.clock gates reports (V.msgBound x) P w.raw w.prior z.prior hLength
  unfold publicFields
  apply congrArg (fun F => originalNodeFieldSuffix F 0)
  apply fields_cast hClock P
    (fun k => w.nativeLayout.originalCCZSelectedNodeNext w.node (w.member w.root) split tracks k gates reports (V.msgBound x))
    (fun k => z.nativeLayout.originalCCZSelectedNodeNext z.node (z.member z.root) split tracks k gates reports (V.msgBound x))
    w.prior z.prior w.raw z.raw hRaw
  let g n m := NativePacketPathFields.adaptive P
    (z.nativeLayout.originalCCZSelectedNodeNext n m split tracks w.clock gates reports (V.msgBound x))
    w.clock Rounds w.raw z.prior
  exact h.trans (congrArg₂ g hNode hMember)

end OriginalCCZNodeRealization

end QSampVerif.TriorthogonalCCZ
