import Theorems.Lem_QSampVerif_ProtocolTargetCCZReadProgram
import Theorems.Lem_QSampVerif_ProtocolTargetCCZKeyOrigins
import Theorems.Lem_QSampVerif_ProtocolCCZUseStatePatch
import Theorems.Lem_QSampVerif_CCZNativeUseUpdatePlacement

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- The relative origin conversion is exact for every actual patch
recipient in the native chronological chart. -/
theorem targetCCZWriteRole_roundtrip (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10) (r : Fin (cczUseUpdateChoices tracks 0 s).length) :
    let p := resolveUsePacket (fun _ => member) (cczUseUpdateChoices tracks 0 s)[r]
    Sum.map id (TargetCCZAuxPacket.toUseAddress ∘ TargetCCZAuxPacket.fromUseAddress) p = p := by
  refine cczUseUpdateRole_cases tracks (fun _ => member) 0
    (fun p => Sum.map id (TargetCCZAuxPacket.toUseAddress ∘ TargetCCZAuxPacket.fromUseAddress) p = p)
    ?_ ?_ ?_ s r
  · intro r
    rfl
  · intro g e
    exact congrArg Sum.inr (congrArg TargetCCZAuxPacket.toUseAddress
      (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g e)))
  · intro g e
    rfl

/-- The native patch chart selects distinct addressed packets of this
target invocation. -/
def targetCCZWriteAddress (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool) (s : Fin 10) :
    Fin (cczUseUpdateChoices tracks 0 s).length ↪ (Fin 6 ⊕ TargetCCZAuxPacket) where
  toFun r := Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseUpdateChoices tracks 0 s)[r])
  inj' := by
    intro x y h
    apply cczUseUpdateRole_injective tracks (fun _ => member) 0 s
    have he := congrArg (Sum.map (@id (Fin 6)) TargetCCZAuxPacket.toUseAddress) h
    change Sum.map id TargetCCZAuxPacket.toUseAddress
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseUpdateChoices tracks 0 s)[x])) =
      Sum.map id TargetCCZAuxPacket.toUseAddress
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseUpdateChoices tracks 0 s)[y])) at he
    rw [Sum.map_map,Sum.map_map,Function.id_comp,
      targetCCZWriteRole_roundtrip tracks member s x,targetCCZWriteRole_roundtrip tracks member s y] at he
    exact he

def targetCCZWritePlacement {width ambient : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10)
    (placement : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin width ↪ Fin ambient) :
    Fin (cczUseUpdateChoices tracks 0 s).length × Fin width ↪ Fin ambient :=
  ((targetCCZWriteAddress tracks member s).prodMap (Function.Embedding.refl _)).trans placement

/-- Resolve a target injection's exact read and update charts to the
common physical verifier format. The measured rows, update destinations,
and original key identifiers all come from the same accepted roster. -/
theorem targetCCZPlacedRoles_polytime {reads writes : ℕ} (readPlan : Fin reads → CCZUsePacketChoice)
    (writePlan : Fin writes → CCZUsePacketChoice) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
        (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (write : Fin writes × Fin (3*7^v) ↪ Fin ambient)
        (readKeys : Fin reads → Str) (writeKeys : Fin writes → Str),
        (∀ r, targetCCZUsePacketRecord R member incoming (readPlan r) =
          tup [wireList (List.ofFn fun j => read (r,j)),readKeys r]) →
        (∀ r, targetCCZUsePacketRecord R member incoming (writePlan r) =
          tup [wireList (List.ofFn fun j => write (r,j)),writeKeys r]) →
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming),
          tup (List.ofFn fun r => (fallback r).code)]) =
          cczPlacedKeyContext read (fun r => targetCCZUseKeyOrigin R fallback member (readPlan r))
            write (fun r => targetCCZUseKeyOrigin R fallback member (writePlan r)) := by
  obtain ⟨readPackets,hReadPackets,hr⟩ := targetCCZReadPacketsFromRoles_polytime readPlan
  obtain ⟨writePackets,hWritePackets,hw⟩ := targetCCZReadPacketsFromRoles_polytime writePlan
  obtain ⟨readIds,hReadIds,hri⟩ := targetCCZUseKeyOrigins_polytime readPlan
  obtain ⟨writeIds,hWriteIds,hwi⟩ := targetCCZUseKeyOrigins_polytime writePlan
  obtain ⟨addresses,hAddresses,ha⟩ := targetPacketRecordAddresses_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let packetArgs (w : Str) := tup [field 0 w,field 1 w,field 2 w]
  have hPacketArgs : PolyTimeComputable packetArgs := by
    apply tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let header (w : Str) := tup [field 2 (field 0 w),field 1 (field 0 w)]
  have hHeader : PolyTimeComputable header := ((hField 2).comp (hField 0)).tup2 ((hField 1).comp (hField 0))
  let keyArgs (w : Str) := tup [header w,field 1 w,field 3 w]
  have hKeyArgs : PolyTimeComputable keyArgs := by
    apply tuple_polytime [header,field 1,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hHeader | exact hField _
  let fs := [addresses ∘ readPackets ∘ packetArgs,readIds ∘ keyArgs,
    addresses ∘ writePackets ∘ packetArgs,writeIds ∘ keyArgs]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hAddresses.comp (hReadPackets.comp hPacketArgs)
    · exact hReadIds.comp hKeyArgs
    · exact hAddresses.comp (hWritePackets.comp hPacketArgs)
    · exact hWriteIds.comp hKeyArgs
  intro v base height ambient roster R member incoming fallback read write readKeys writeKeys hRead hWrite
  let metaFields : Fin 4 → Str := ![unary (3*7^v),unary (4^height),unary base,tup roster]
  let members := tup (List.ofFn fun g => unary (member g).toNat)
  let a : Fin 4 → Str := ![tup (List.ofFn metaFields),members,tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hKeyArgs' : keyArgs w = tup [tup [unary base,unary (4^height)],members,a 3] := by
    change tup [tup [field 2 (field 0 w),field 1 (field 0 w)],field 1 w,field 3 w] = _
    rw [show field 0 w = tup (List.ofFn metaFields) from hA 0,hF 2 metaFields,hF 1 metaFields,hA 1,hA 3]
    rfl
  have hPacketArgs' : packetArgs w = tup [a 0,members,tup (List.ofFn incoming)] := by
    change tup [field 0 w,field 1 w,field 2 w] = _
    rw [hA,hA,hA]
    rfl
  have hRead' : addresses (readPackets (packetArgs w)) = packetRows read := by
    have h' := hr R member incoming
    change readPackets (tup [a 0,members,tup (List.ofFn incoming)]) = _ at h'
    rw [hPacketArgs',h']
    simp only [hRead]
    let pairs := List.ofFn fun r : Fin reads => (wireList (List.ofFn fun j => read (r,j)),readKeys r)
    simpa only [pairs,List.map_ofFn,Function.comp_def,packetRows] using ha pairs
  have hWrite' : addresses (writePackets (packetArgs w)) = packetRows write := by
    have h' := hw R member incoming
    change writePackets (tup [a 0,members,tup (List.ofFn incoming)]) = _ at h'
    rw [hPacketArgs',h']
    simp only [hWrite]
    let pairs := List.ofFn fun r : Fin writes => (wireList (List.ofFn fun j => write (r,j)),writeKeys r)
    simpa only [pairs,List.map_ofFn,Function.comp_def,packetRows] using ha pairs
  change tup [addresses (readPackets (packetArgs w)),readIds (keyArgs w),
    addresses (writePackets (packetArgs w)),writeIds (keyArgs w)] = _
  rw [hRead',hWrite',hKeyArgs']
  have hri' := hri R fallback member
  have hwi' := hwi R fallback member
  change readIds (tup [tup [unary base,unary (4^height)],members,a 3]) = _ at hri'
  change writeIds (tup [tup [unary base,unary (4^height)],members,a 3]) = _ at hwi'
  rw [hri',hwi']
  rfl

/-- Use the literal Section 11 cut and its actual native patch
recipients, including the separate Pauli correction recipient. -/
theorem targetCCZPlacedContextAt_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
        (read : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
        (write : Fin (cczUseUpdateChoices tracks 0 s).length × Fin (3*7^v) ↪ Fin ambient)
        (readKeys : Fin (cczUseReadRoleCount s) → Str) (writeKeys : Fin (cczUseUpdateChoices tracks 0 s).length → Str),
        let readPlan := cczUseReadRole split tracks 0 s
        let writePlan := fun r : Fin (cczUseUpdateChoices tracks 0 s).length => (cczUseUpdateChoices tracks 0 s)[r]
        (∀ r, targetCCZUsePacketRecord R member incoming (readPlan r) =
          tup [wireList (List.ofFn fun j => read (r,j)),readKeys r]) →
        (∀ r, targetCCZUsePacketRecord R member incoming (writePlan r) =
          tup [wireList (List.ofFn fun j => write (r,j)),writeKeys r]) →
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming),
          tup (List.ofFn fun r => (fallback r).code)]) =
          cczPlacedKeyContext read (fun r => targetCCZUseKeyOrigin R fallback member (readPlan r))
            write (fun r => targetCCZUseKeyOrigin R fallback member (writePlan r)) :=
  targetCCZPlacedRoles_polytime (cczUseReadRole split tracks 0 s)
    (fun r : Fin (cczUseUpdateChoices tracks 0 s).length => (cczUseUpdateChoices tracks 0 s)[r])

end QSampVerif
