import Theorems.Lem_QSampVerif_ProtocolTargetCCZReadPackets

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation TriorthogonalCCZ

/-- The literal output of the target injection remains on the two
selected upper gadget endpoints and the final Hadamard endpoint. -/
def targetCCZSurvivorChoice : Fin 3 → CCZUsePacketChoice :=
  ![useGadget 0 1 ((false,false,0),1),useGadget 0 2 ((false,false,0),1),useHadamard 0 3 1]

theorem targetCCZSurvivorChoice_eq (member : Fin 3 → Bool) (r : Fin 3) :
    resolveUsePacket (fun _ => member) (targetCCZSurvivorChoice r) =
      .inr (CCZNodeAuxPacket.useOutput member 0 r) := by
  fin_cases r
  · cases hm : member 1 <;> simp [targetCCZSurvivorChoice,useGadget,resolveUsePacket,CCZPacketChoice.selected,
      CCZNodeAuxPacket.useOutput,CCZNodeAuxPacket.upper,hm]
  · cases hm : member 2 <;> simp [targetCCZSurvivorChoice,useGadget,resolveUsePacket,CCZPacketChoice.selected,
      CCZNodeAuxPacket.useOutput,CCZNodeAuxPacket.upper,hm]
  · simp [targetCCZSurvivorChoice,useHadamard,resolveUsePacket,CCZPacketChoice.selected,CCZPacketChoice.fixed,
      CCZNodeAuxPacket.useOutput]

/-- Locate the exact three surviving packets in original logical output
order. Their keys at this stage are the original preparation keys. -/
theorem targetCCZSurvivorLocations_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
      (member : Fin 3 → Bool) (incoming : Fin 6 → Str),
      f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
        tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]) =
        tup (List.ofFn fun r => R.packet (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r))) := by
  obtain ⟨f,hf,h⟩ := targetCCZReadPacketsFromRoles_polytime targetCCZSurvivorChoice
  refine ⟨f,hf,?_⟩
  intro v base height roster R member incoming
  rw [h R member incoming]
  apply congrArg tup
  apply congrArg List.ofFn
  funext r
  have hRole := targetCCZSurvivorChoice_eq member r
  have he (choice : CCZUsePacketChoice) :
      targetCCZUsePacketRecord R member incoming choice =
        match resolveUsePacket (fun _ => member) choice with
        | .inl r => incoming r
        | .inr p => R.packet (TargetCCZAuxPacket.fromUseAddress p) := by cases choice <;> rfl
  rw [he,hRole]

/-- The accepted completion installs the exact final mask of each
survivor at that survivor's physical address. The caller supplies masks
from the chronological authenticated native checks. -/
theorem targetCCZOutputRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (original : Fin 3 → Str × Str) (keys : Fin 3 → Str),
      f (tup [tup (List.ofFn fun r => tup [(original r).1,(original r).2]),tup (List.ofFn keys)]) =
        tup (List.ofFn fun r => tup [(original r).1,keys r]) := by
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose select hSelect hS using (fun j : Fin 3 => tupField_polytime j)
  let address (r : Fin 3) := field 0 ∘ select r ∘ field 0
  let key (r : Fin 3) := select r ∘ field 1
  let row (r : Fin 3) (w : Str) := tup [address r w,key r w]
  have hRow (r : Fin 3) : PolyTimeComputable (row r) :=
    ((hField 0).comp ((hSelect r).comp (hField 0))).tup2 ((hSelect r).comp (hField 1))
  refine ⟨fun w => tup ((List.ofFn row).map fun f => f w),tuple_polytime (List.ofFn row) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hRow r
  intro original keys
  let packets (r : Fin 3) := tup [(original r).1,(original r).2]
  let w := tup [tup (List.ofFn packets),tup (List.ofFn keys)]
  have hPackets : field 0 w = tup (List.ofFn packets) := hF 0 ![tup (List.ofFn packets),tup (List.ofFn keys)]
  have hKeys : field 1 w = tup (List.ofFn keys) := hF 1 ![tup (List.ofFn packets),tup (List.ofFn keys)]
  have hAt (r : Fin 3) : row r w = tup [(original r).1,keys r] := by
    change tup [field 0 (select r (field 0 w)),select r (field 1 w)] = _
    rw [hPackets,hKeys,hS r packets,hS r keys]
    exact congrArg (fun a => tup [a,keys r]) (hF 0 ![(original r).1,(original r).2])
  change tup ((List.ofFn row).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

end QSampVerif
