import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictRecords

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 19000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v)) (order : Fin 14 → Fin 3 → Bool)
variable (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3)

/-- Read the decoded controls of each original invocation from its raw
word and the live child keys. -/
def originalNodeDecodedCandidates (raw : Fin 14 → UseBankReports v) : Fin 14 → UseDecodedRecord :=
  fun i => originalUseDecodedCandidate split tracks π i (order i) K (originalNodeUseInput K child i) (raw i)

/-- The selected members of the current node are determined by its raw
words and that node's own private orders. -/
def originalNodeDerivedMembers (raw : Fin 14 → UseBankReports v) : Fin 14 → Fin 3 → Bool :=
  fun i => orderedNativeUseMembers (useDecodedBit (originalNodeDecodedCandidates split tracks π order K child raw i).2.2) (order i)

theorem originalNodeDerivedMembers_at (raw : Fin 14 → UseBankReports v) (i : Fin 14) :
    originalNodeDerivedMembers split tracks π order K child raw i =
      orderedNativeUseMembers (useDecodedBit (originalNodeDecodedCandidates split tracks π order K child raw i).2.2) (order i) := rfl

/-- Configure the syndrome using only raw decisions already made within
this node. No later node needs to supply member decisions. -/
def originalNodeDerivedSyndrome (node : CCZTreeNode depth) (raw : Fin 14 → UseBankReports v) : RegisterKeys v 78 :=
  originalNodeSyndromeKeys node (fun _ => originalNodeDerivedMembers split tracks π order K child raw)
    split tracks π K child (originalNodeDecodedCandidates split tracks π order K child raw)

/-- Check the strict physical node outcome using the original prepared
keys and the live inputs, with every intermediate decision derived. -/
def OriginalNodeStrictReplayAt (node : CCZTreeNode depth) (raw : OriginalNodeRecords v) : Prop :=
  OriginalStrictNodeReport split tracks π order K (originalNodeUseInput K child)
    (originalNodeDerivedSyndrome split tracks π order K child node) (fun _ _ => originalNodeDecoderKeys K) raw

/-- The deterministic retained record for an accepted original node. -/
def originalNodeStrictResult (node : CCZTreeNode depth) (raw : OriginalNodeRecords v) :
    Option ((Fin 14 → Fin 3 → Bool) × RegisterKeys v 42 × ℂ) :=
  if OriginalNodeStrictReplayAt split tracks π order K child node raw then
    (decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeDerivedSyndrome split tracks π order K child node raw.1)))) 11).map
      (fun result => (originalNodeDerivedMembers split tracks π order K child raw.1,result.1,result.2))
  else none

theorem originalNodeStrictResult_isSome (node : CCZTreeNode depth) (raw : OriginalNodeRecords v) :
    (originalNodeStrictResult split tracks π order K child node raw).isSome = true ↔
      OriginalNodeStrictReplayAt split tracks π order K child node raw := by
  unfold originalNodeStrictResult
  split
  · rename_i pass
    simp only [Option.isSome_map]
    exact ⟨fun _ => pass,fun _ => pass.2.2⟩
  · rename_i fail
    simp [fail]

theorem originalNodeStrictResult_member (node : CCZTreeNode depth) (raw : OriginalNodeRecords v)
    (result : (Fin 14 → Fin 3 → Bool) × RegisterKeys v 42 × ℂ)
    (h : originalNodeStrictResult split tracks π order K child node raw = some result) :
    result.1 = originalNodeDerivedMembers split tracks π order K child raw.1 := by
  unfold originalNodeStrictResult at h
  split at h
  · obtain ⟨z,_,he⟩ := Option.map_eq_some_iff.mp h
    have hMembers := congrArg (fun d : (Fin 14 → Fin 3 → Bool) × RegisterKeys v 42 × ℂ => d.1) he
    exact hMembers.symm
  · contradiction

theorem originalNodeStrictReplay_mass (node : CCZTreeNode depth) :
    (∑ raw, if OriginalNodeStrictReplayAt split tracks π order K child node raw then
      originalNodeRecordWeight split tracks π order K (originalNodeUseInput K child)
        (originalNodeDerivedSyndrome split tracks π order K child node) (fun _ _ => originalNodeDecoderKeys K) raw
      else 0) = 1 :=
  originalNodeRecordWeight_strict_total split tracks π order K (originalNodeUseInput K child)
    (originalNodeDerivedSyndrome split tracks π order K child node) (fun _ _ => originalNodeDecoderKeys K)

attribute [local irreducible] originalUseDecodedCandidate

theorem originalNodeSyndromeKeys_eq_derived (node : CCZTreeNode depth) (raw : Fin 14 → UseBankReports v)
    (members : CCZPublicMembers depth)
    (hMember : members node = originalNodeDerivedMembers split tracks π order K child raw) :
    originalNodeSyndromeKeys node members split tracks π K child
      (originalNodeDecodedCandidates split tracks π order K child raw) =
      originalNodeDerivedSyndrome split tracks π order K child node raw := by
  unfold originalNodeDerivedSyndrome originalNodeSyndromeKeys originalNodeUsePads
  rw [hMember]

theorem originalNodeStrictResult_resolved (node : CCZTreeNode depth) (raw : OriginalNodeRecords v)
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (members : CCZPublicMembers depth)
    (hMember : members node = originalNodeDerivedMembers split tracks π order K child raw.1)
    (final : RegisterKeys v 42) (scalar : ℂ)
    (hDecode : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node members split tracks π K child
          (originalNodeDecodedCandidates split tracks π order K child raw.1))))) 11 = some (final,scalar)) :
    originalNodeStrictResult split tracks π order K child node raw = some (members node,final,scalar) := by
  have hS := originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 members hMember
  unfold originalNodeStrictResult
  rw [if_pos hStrict,← hS,hDecode,Option.map_some,hMember]

/-- Once a raw outcome passes, its canonical replay has the same
chronological inputs and outputs under any public member table agreeing
with the node's decoded decisions. -/
theorem originalNodeStrictReplay_data (node : CCZTreeNode depth) (raw : OriginalNodeRecords v)
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (members : CCZPublicMembers depth)
    (hMember : members node = originalNodeDerivedMembers split tracks π order K child raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    let syndrome := originalNodeSyndromeKeys node members split tracks π K child decoded
    (∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)) ∧
    zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys syndrome)) raw.2.1 ∧
    ∃ (final : RegisterKeys v 42) (scalar : ℂ),
      decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndrome))) 11 = some (final,scalar) := by
  intro decoded syndrome
  obtain ⟨hUse,hSyn,hDecoder⟩ := hStrict
  have hSame : syndrome = originalNodeDerivedSyndrome split tracks π order K child node raw.1 :=
    originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 members hMember
  have hDecodes (i : Fin 14) : OriginalUseDecoded split tracks π i (order i) K
      (originalNodeUseInput K child i) (raw.1 i) (decoded i) :=
    originalUseDecodedCandidate_strict split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (hUse i)
  refine ⟨hDecodes,?_,?_⟩
  · rw [hSame]
    exact hSyn
  · rw [hSame]
    let output : Option (RegisterKeys v 42 × ℂ) := decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeDerivedSyndrome split tracks π order K child node raw.1)))) 11
    have hSome : output.isSome = true := hDecoder
    change ∃ (final : RegisterKeys v 42) (scalar : ℂ), output = some (final,scalar)
    cases hOutput : output with
    | none => rw [hOutput] at hSome; contradiction
    | some z => exact ⟨z.1,z.2,rfl⟩

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
