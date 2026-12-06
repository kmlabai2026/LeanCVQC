import Theorems.Lem_QSampVerif_CCZNativeTreeForestScope
import Theorems.Lem_QSampVerif_ProtocolPreparedBinaryResource
import Theorems.Lem_QSampVerif_CCZNativeTreeRootDensity
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalPacketKeys
import Theorems.Lem_QSampVerif_CCZNativeTreePreparedAux

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 930000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem nativeCCZPadding_eq (kind : PreparationTreeKind) (hk : kind = .ccz) (v : ℕ)
    (bank : List (Str × List Str)) (first : ℕ) :
    kind.binaryResourcePads v (terminalDistillationLeaves bank first) = nativePreparedPacketKeys kind v bank first 0 := by
  subst kind
  let pattern := PreparationTreeKind.ccz.distillationOrientation v
  change _ = distillationReplayPacketKey pattern bank first 0
  rw [← PreparationTreeKind.binaryResourcePads_replayed .ccz v bank first 0,distillationReplayKey_leaf]

private theorem preparedCCZ_pktWord (kind : PreparationTreeKind) (hk : kind = .ccz) (v : ℕ)
    (bank : List (Str × List Str)) (first : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (kind.resourceRows v)) :
    (wordPadMatrix (terminalDistillationLeaves bank first) *ᵥ kind.plainResourceColumn v order π) ((bitsEquiv _).symm x) =
      authenticatedMagicColumn (PreparationTreeKind.reportPerm v π)
        (fun r : Fin 3 => nativePreparedPacketKeys kind v bank first 0 (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r))
        (fun r : Fin 3 => (kind.resourceReportEquiv v x) (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r)) := by
  subst kind
  rw [PreparationTreeKind.wordPad_plainResourceColumn_ccz,Equiv.apply_symm_apply,nativeCCZPadding_eq .ccz rfl]
  rfl

private theorem flattenedResource_cast {a b : PreparationTreeKind} (h : a = b) (v : ℕ)
    (r : Fin b.logicalWires) (p : Positions v) :
    a.flattenedResource v (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r,p) =
      Fin.cast (congrArg (fun k => k.resourceRows v) h.symm) (b.flattenedResource v (r,p)) := by
  subst b
  rfl

/-- A selected CCZ leaf's original roster word is the same finite
register as its three authenticated packet reports. -/
def originalCCZLeafRegisterEquiv (kind : PreparationTreeKind) (hk : kind = .ccz) (v : ℕ) :
    (Fin (kind.resourceRows v) → ZMod 2) ≃ RegisterBasis v 3 := by
  subst kind
  exact (bitsEquiv _).trans (PreparationTreeKind.ccz.resourceReportEquiv v)

private theorem originalCCZLeafRegisterEquiv_word (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (x : Qubits (kind.resourceRows v)) (r : Fin 3) :
    originalCCZLeafRegisterEquiv kind hk v ((bitsEquiv _).symm x) r =
      kind.resourceReportEquiv v x (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) := by
  subst kind
  change PreparationTreeKind.ccz.resourceReportEquiv v ((bitsEquiv _) ((bitsEquiv _).symm x)) r = _
  rw [Equiv.apply_symm_apply]
  exact congrArg (PreparationTreeKind.ccz.resourceReportEquiv v x) (Fin.ext rfl)

private abbrev RosterColumns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

/-- Express any selected CCZ leaf column in the original Section 10
three-packet chart. This preserves arbitrary complex amplitudes. -/
def originalCCZLeafPacketColumn (columns : RosterColumns v depth (cczGlobalJobs depth before after))
    (leaf : Fin (14^depth)) : RegisterBasis v 3 → ℂ :=
  let addr := originalCCZRosterLeaf (before := before) (after := after) leaf
  let h := cczGlobalLeafJob_kind depth before after
  columns addr.1 addr.2 ∘ (originalCCZLeafRegisterEquiv _ h v).symm

private theorem originalCCZLeafRosterReport (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : Fin (14^depth)) (x : Qubits ambient) (r : Fin 3) :
    let R := P.fourRosterReplay gates reports hDigits hSlots
    let addr := originalCCZRosterLeaf (before := before) (after := after) leaf
    let k := (cczGlobalJobs depth before after)[addr.1]
    let hk := cczGlobalLeafJob_kind depth before after
    let bit (q : Fin (k.resourceRows v)) := x (R.originalWirePlacement ⟨addr.1,(addr.2,q)⟩)
    k.resourceReportEquiv v bit (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) =
      P.decoderPacketReport x (.inl (leaf,r)) := by
  intro R addr k hk bit
  funext p
  change packetBit (x (R.originalWirePlacement ⟨addr.1,(addr.2,k.flattenedResource v
    (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r,p))⟩)) =
    packetBit (x (P.place (.inl (leaf,r),finProdFinEquiv p)))
  apply congrArg (packetBit ∘ x)
  have hw := congrArg (fun q : Fin (k.resourceRows v) => R.originalWirePlacement ⟨addr.1,(addr.2,q)⟩)
    (flattenedResource_cast hk v r p)
  exact hw.trans ((P.originalCCZLeafWires_roster leaf (PreparationTreeKind.ccz.flattenedResource v (r,p))).symm.trans
    (P.originalCCZLeafWires_at leaf r p))

/-- Reexpress an arbitrary CCZ input on the original roster using the
same three authenticated reports read by the Section 10 evaluator. -/
theorem originalCCZLeafPacketColumn_placed (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : RosterColumns v depth (cczGlobalJobs depth before after))
    (leaf : Fin (14^depth)) (x : Qubits ambient) :
    let R := P.fourRosterReplay gates reports hDigits hSlots
    forestColumn R.originalWirePlacement columns (originalCCZRosterLeaf (before := before) (after := after) leaf) x =
      originalCCZLeafPacketColumn columns leaf (fun r => P.decoderPacketReport x (.inl (leaf,r))) := by
  intro R
  let addr := originalCCZRosterLeaf (before := before) (after := after) leaf
  let hk := cczGlobalLeafJob_kind depth before after
  let E := originalCCZLeafRegisterEquiv _ hk v
  let bit (q : Fin ((cczGlobalJobs depth before after)[addr.1].resourceRows v)) :=
    x (R.originalWirePlacement ⟨addr.1,(addr.2,q)⟩)
  let word := (bitsEquiv _).symm bit
  have hReport : E word = fun r => P.decoderPacketReport x (.inl (leaf,r)) := by
    funext r
    exact (originalCCZLeafRegisterEquiv_word _ hk v bit r).trans
      (P.originalCCZLeafRosterReport gates reports hDigits hSlots leaf x r)
  have hWord := (E.symm_apply_apply word).symm.trans (congrArg E.symm hReport)
  exact congrArg (columns addr.1 addr.2) hWord

/-- The selected original CCZ leaf is the native magic input with the
same terminal pad obtained from the accepted global nested roster. -/
theorem preparedForest_cczLeaf (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : Fin (14^depth)) (x : Qubits ambient) :
    let R := P.fourRosterReplay gates reports hDigits hSlots
    forestColumn R.originalWirePlacement R.preparedLeaf (originalCCZRosterLeaf (before := before) (after := after) leaf) x =
      authenticatedMagicColumn (PreparationTreeKind.reportPerm v P.π)
        (fun r => P.originalPacketPad (.inl (leaf,r)) hDigits)
        (fun r => P.decoderPacketReport x (.inl (leaf,r))) := by
  intro R
  let jobs := cczGlobalJobs depth before after
  let j := cczGlobalLeafJob depth before after
  let k := jobs[j]
  let hk : k = .ccz := cczGlobalLeafJob_kind depth before after
  let l : Fin (k.realCopies depth) := (originalCCZRosterLeaf (before := before) (after := after) leaf).2
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit j
  let bank := L.distillationBank P.keys
  let bit (q : Fin (k.resourceRows v)) := x (R.originalWirePlacement ⟨j,(l,q)⟩)
  have hWord := preparedCCZ_pktWord k hk v bank leaf.val (R.originalJobSecret j) P.π bit
  have hReport (r : Fin 3) : k.resourceReportEquiv v bit (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) =
      P.decoderPacketReport x (.inl (leaf,r)) :=
    P.originalCCZLeafRosterReport gates reports hDigits hSlots leaf x r
  change R.preparedLeaf j l ((bitsEquiv _).symm bit) = _
  have hFirst := congrFun (R.preparedLeaf_ccz j l hk) ((bitsEquiv _).symm bit)
  have hKeys : (fun r : Fin 3 => nativePreparedPacketKeys k v bank leaf.val 0
      (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r)) =
      fun r => P.originalPacketPad (.inl (leaf,r)) hDigits := rfl
  exact hFirst.trans (hWord.trans (congrArg₂ (authenticatedMagicColumn (PreparationTreeKind.reportPerm v P.π))
    hKeys (funext hReport)))

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
