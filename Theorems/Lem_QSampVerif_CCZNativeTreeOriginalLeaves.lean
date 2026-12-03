import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderStep
import Theorems.Lem_QSampVerif_ProtocolPreparationLogicalSeeds
import Theorems.Lem_QSampVerif_ProtocolSelectedRosterOutput

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation MBQCPadWord NativeFixedTranscript
open HNTest.RSPMBQCSharedReplay PreparationTreeKind

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The selected leaf's authenticated register addressed through the
original resource-row layout of the preparation plan. -/
noncomputable def originalCCZLeafWires (leaf : Fin (14^depth)) :
    Fin (PreparationTreeKind.ccz.resourceRows v) ↪ Fin ambient where
  toFun r := let a := (PreparationTreeKind.ccz.flattenedResource v).symm r
    P.place (.inl (leaf,a.1),finProdFinEquiv a.2)
  inj' := by
    intro r s he
    let e := PreparationTreeKind.ccz.flattenedResource v
    have hp := P.place.injective he
    apply e.symm.injective
    exact Prod.ext
      (congrArg Prod.snd (Sum.inl.inj (congrArg Prod.fst hp)))
      (finProdFinEquiv.injective (congrArg Prod.snd hp))

theorem originalCCZLeafWires_at (leaf : Fin (14^depth)) (r : Fin 3) (p : Positions v) :
    P.originalCCZLeafWires leaf (PreparationTreeKind.ccz.flattenedResource v (r,p)) =
      P.place (.inl (leaf,r),finProdFinEquiv p) := by
  let e := PreparationTreeKind.ccz.flattenedResource v
  change P.place (.inl (leaf,(e.symm (e (r,p))).1),finProdFinEquiv (e.symm (e (r,p))).2) = _
  rw [Equiv.symm_apply_apply]

def originalCCZRosterLeaf (leaf : Fin (14^depth)) : PreparationRosterLeaf depth (cczGlobalJobs depth before after) :=
  let job := cczGlobalLeafJob depth before after
  let h := cczGlobalLeafJob_kind depth before after
  ⟨job,Fin.cast (congrArg (fun k => k.realCopies depth) h.symm) leaf⟩

/-- This is the copy index used by the accepted joint MBQC output
theorem, including the verifier's actual selection order. -/
noncomputable def originalCCZCopyIndex (leaf : Fin (14^depth)) : Fin (dimensions P.plans).length :=
  preparationRosterCopyEmbedding v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
      (originalCCZRosterLeaf (before:=before) (after:=after) leaf)

theorem originalCCZLeafWires_roster (leaf : Fin (14^depth))
    (r : Fin (PreparationTreeKind.ccz.resourceRows v)) :
    let addr := originalCCZRosterLeaf (before:=before) (after:=after) leaf
    let h := cczGlobalLeafJob_kind depth before after
    P.originalCCZLeafWires leaf r =
      preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
        (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
        ⟨addr.1,addr.2,Fin.cast (congrArg (fun k => k.resourceRows v) h.symm) r⟩ := by
  intro addr h
  obtain ⟨⟨j,p⟩,rfl⟩ := (PreparationTreeKind.ccz.flattenedResource v).surjective r
  exact (P.originalCCZLeafWires_at leaf j p).trans rfl

noncomputable def originalCCZLeafReplayKeys (initialKeys : List MBQCPadWord.Key) (mask : Str)
    (V : ClassicalVerifier) (input : Str) (reports : Transcript) (leaf : Fin (14^depth)) :
    Fin (PreparationTreeKind.ccz.physicalWires v+2) → RealCopyWireKey :=
  let j := P.originalCCZCopyIndex leaf
  fun r => (replay P.plans P.sourceRounds initialKeys mask V input reports j).outputKey (dimensions P.plans)[j].2 r.val

noncomputable def originalCCZLeafPads (initialKeys : List MBQCPadWord.Key) (mask : Str)
    (V : ClassicalVerifier) (input : Str) (reports : Transcript) (leaf : Fin (14^depth)) : RegisterKeys v 3 :=
  PreparationTreeKind.ccz.terminalRegisterPads v (P.originalCCZLeafReplayKeys initialKeys mask V input reports leaf)

/-- The physically selected CCZ leaf component of the joint MBQC state is
exactly the input magic column of the public bottom-up tree. Its keys come
from the original selected copy's terminal transcript. -/
theorem originalCCZLeafReplay_factor (initialKeys : List MBQCPadWord.Key) (mask : Str)
    (V : ClassicalVerifier) (input : Str) (reports : Transcript) (leaf : Fin (14^depth)) (order : Bool)
    (x : Qubits ambient) :
    PreparationTreeKind.ccz.terminalResourceState v order P.π
      (P.originalCCZLeafReplayKeys initialKeys mask V input reports leaf) (x ∘ P.originalCCZLeafWires leaf) =
      authenticatedMagicColumn (reportPerm v P.π) (P.originalCCZLeafPads initialKeys mask V input reports leaf)
        (fun r => P.decoderPacketReport x (.inl (leaf,r))) := by
  let b := PreparationTreeKind.ccz.resourceReportEquiv v (x ∘ P.originalCCZLeafWires leaf)
  have h : b = fun r => P.decoderPacketReport x (.inl (leaf,r)) := by
    funext r p
    change packetBit (x (P.originalCCZLeafWires leaf (PreparationTreeKind.ccz.flattenedResource v (r,p)))) = _
    exact congrArg (fun j : Fin ambient => packetBit (x j)) (P.originalCCZLeafWires_at leaf r p)
  let k := P.originalCCZLeafPads initialKeys mask V input reports leaf
  exact (PreparationTreeKind.terminalResourceState_ccz v order P.π
    (P.originalCCZLeafReplayKeys initialKeys mask V input reports leaf) (x ∘ P.originalCCZLeafWires leaf)).trans
      (congrArg (authenticatedMagicColumn (reportPerm v P.π) k) h)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
