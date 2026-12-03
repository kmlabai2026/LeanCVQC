import Theorems.Lem_QSampVerif_CCZNativeTreeOriginalLeaves
import Theorems.Lem_QSampVerif_CCZNativeTreePreparedAux
import Theorems.Lem_QSampVerif_ProtocolTerminalKeyReplay

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript MBQCPadWord
open HNTest.RSPMBQCSharedReplay PreparationTreeKind

private theorem preparedHeightZeroPad (kind : PreparationTreeKind) (hk : kind = .ccz) (v : ℕ)
    (bank : List (Str × List Str)) (first : ℕ) (r : Fin kind.logicalWires) :
    nativePreparedPacketKeys kind v bank first 0 r =
      ⟨fun p => (terminalDistillationLeaves bank first).1 (kind.flattenedResource v (r,p)),
        fun p => (terminalDistillationLeaves bank first).2 (kind.flattenedResource v (r,p))⟩ := by
  subst kind
  let pattern : Fin (3*(3*7^v)) → Bool := PreparationTreeKind.ccz.distillationOrientation v
  let f (k : (Fin (3*(3*7^v)) → ZMod 2) × (Fin (3*(3*7^v)) → ZMod 2)) : Pad (Positions v) :=
    ⟨fun p => k.1 (PreparationTreeKind.ccz.flattenedResource v (r,p)),
      fun p => k.2 (PreparationTreeKind.ccz.flattenedResource v (r,p))⟩
  exact congrArg f (distillationReplayKey_leaf pattern (terminalDistillationLeaves bank) first)

private theorem pad_fields {A : Type*} {p q : Pad A} (hx : p.x = q.x) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  simp_all

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The keys derived by the actual accepted-roster lookup of an original
CCZ leaf are exactly the terminal two Pauli bits on that selected copy,
with no four-ary recursion on a CCZ input leaf. -/
theorem originalCCZLeaf_pad_of_terminalRecords (initialKeys : List MBQCPadWord.Key) (mask : Str)
    (V : ClassicalVerifier) (input : Str) (reports : Transcript) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hRecords : P.keys = (List.range (P.copies.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt (P.sourceRounds+mbqcPlanEdgeRounds P.plans) P.copies initialKeys mask V input reports))
    (leaf : Fin (14^depth)) (r : Fin 3) :
    P.originalPacketPad (.inl (leaf,r)) hDigits = P.originalCCZLeafPads initialKeys mask V input reports leaf r := by
  let jobs := cczGlobalJobs depth before after
  let job := cczGlobalLeafJob depth before after
  let kind := jobs[job]
  have hKind : kind = .ccz := cczGlobalLeafJob_kind depth before after
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  let s := (originalCCZRosterLeaf (before:=before) (after:=after) leaf).2
  let hLen := preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  let a : Fin L.selected.length := Fin.cast hLen.symm s
  let row := Fin.cast (congrArg PreparationTreeKind.logicalWires hKind.symm) r
  have hVal : a.val = leaf.val := rfl
  have hCopy : L.compactCopyIndex a = P.originalCCZCopyIndex leaf := rfl
  change nativePreparedPacketKeys kind v (L.distillationBank P.keys) leaf.val 0 row =
    P.originalCCZLeafPads initialKeys mask V input reports leaf r
  rw [preparedHeightZeroPad kind hKind,hRecords,← hVal]
  apply pad_fields <;> funext p
  · have he := L.distillationBank_terminalKey initialKeys mask V input reports a (kind.flattenedResource v (row,p))
    have hx := congrArg Prod.fst he
    change (terminalDistillationLeaves
      (L.distillationBank ((List.range (P.copies.map MBQCVerifierCopy.terminalRounds).sum).map
        (mbqcTerminalKeyAt (P.sourceRounds+mbqcPlanEdgeRounds P.plans) P.copies initialKeys mask V input reports))) a.val).1
      (kind.flattenedResource v (row,p)) = _
    refine hx.trans ?_
    change ((replay P.plans P.sourceRounds initialKeys mask V input reports (L.compactCopyIndex a)).outputKey
      (dimensions P.plans)[L.compactCopyIndex a].2 (kind.flattenedResource v (row,p)).val).1 =
      ((replay P.plans P.sourceRounds initialKeys mask V input reports (P.originalCCZCopyIndex leaf)).outputKey
        (dimensions P.plans)[P.originalCCZCopyIndex leaf].2 (PreparationTreeKind.ccz.resourceRow v r p).val).1
    rw [hCopy]
    rfl
  · have he := L.distillationBank_terminalKey initialKeys mask V input reports a (kind.flattenedResource v (row,p))
    have hz := congrArg Prod.snd he
    change (terminalDistillationLeaves
      (L.distillationBank ((List.range (P.copies.map MBQCVerifierCopy.terminalRounds).sum).map
        (mbqcTerminalKeyAt (P.sourceRounds+mbqcPlanEdgeRounds P.plans) P.copies initialKeys mask V input reports))) a.val).2
      (kind.flattenedResource v (row,p)) = _
    refine hz.trans ?_
    let k (i : Fin (dimensions P.plans).length) (j : ℕ) :=
      (replay P.plans P.sourceRounds initialKeys mask V input reports i).outputKey (dimensions P.plans)[i].2 j
    change downgradePhase (k (L.compactCopyIndex a) (kind.flattenedResource v (row,p)).val).1
      (k (L.compactCopyIndex a) (kind.flattenedResource v (row,p)).val).2 =
      downgradePhase (k (P.originalCCZCopyIndex leaf) (PreparationTreeKind.ccz.resourceRow v r p).val).1
        (k (P.originalCCZCopyIndex leaf) (PreparationTreeKind.ccz.resourceRow v r p).val).2
    rw [hCopy]
    rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
