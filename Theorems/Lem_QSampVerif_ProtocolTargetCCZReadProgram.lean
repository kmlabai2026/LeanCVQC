import Theorems.Lem_QSampVerif_ProtocolTargetCCZReadPackets
import Theorems.Lem_QSampVerif_CCZNativeUseRosterDispatch

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ
open NativeProgramEncoding

/-- Drop the private mask fields before producing a public command. -/
theorem targetPacketRecordAddresses_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ packets : List (Str × Str),
      f (tup (packets.map fun p => tup [p.1,p.2])) = tup (packets.map Prod.fst) := by
  obtain ⟨address,hAddress,ha⟩ := tupField_polytime (0 : Fin 2)
  let row := selfDelim ∘ address
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp hAddress
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨f,hf,?_⟩
  intro packets
  rw [h,List.flatMap_map]
  simp only [tup,List.flatMap_map]
  apply List.flatMap_congr
  intro p hp
  change selfDelim (address (tup [p.1,p.2])) = selfDelim p.1
  exact congrArg selfDelim (ha ![p.1,p.2])

/-- Compile the actual physical read at one of the ten target injection
stages. Its native gate and report orders are those of the shared
injection catalogue. The supplied placement refers to the same packet
records used to replay the private masks. -/
theorem targetCCZReadProgramAt_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str)
        (place : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
        (keys : Fin (cczUseReadRoleCount s) → Str) (gates reports : ℕ),
        (∀ r, targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s r) =
          tup [wireList (List.ofFn fun j => place (r,j)),keys r]) →
        16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
        f (tup [unary ambient,unary gates,unary reports,unary (3*7^v),
          tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
            tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]]) =
          evalProgram ambient gates reports
            (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl := by
  obtain ⟨packets,hPackets,hp⟩ := targetCCZReadPackets_polytime split tracks s
  obtain ⟨addresses,hAddresses,ha⟩ := targetPacketRecordAddresses_polytime
  obtain ⟨emit,hEmit,he⟩ := cczUseReadProgram_polytime s
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let rows := addresses ∘ packets ∘ field 4
  have hRows : PolyTimeComputable rows := hAddresses.comp (hPackets.comp (hField 4))
  let fs := [field 0,field 1,field 2,rows,field 3]
  refine ⟨fun w => emit (tup (fs.map fun f => f w)),hEmit.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hRows | exact hField _
  intro v base height ambient roster R member incoming place keys gates reports hPlace hg hR
  let n := 3*7^v
  let cfg := tup [tup [unary n,unary (4^height),unary base,tup roster],
    tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary n,cfg]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hRows' : rows w = packetRows place := by
    change addresses (packets (field 4 w)) = _
    rw [show field 4 w = cfg from hA 4,hp R member incoming]
    simp only [hPlace]
    let pairs := List.ofFn fun r : Fin (cczUseReadRoleCount s) => (wireList (List.ofFn fun j => place (r,j)),keys r)
    simpa only [pairs,List.map_ofFn,Function.comp_def,packetRows] using ha pairs
  change emit (tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w]) = _
  rw [hA,hA,hA,hRows',hA]
  exact he place gates reports ((Nat.mul_le_mul_right n (cczUseReadGateWord_bound s)).trans hg)
    ((Nat.mul_le_mul_right n (cczUseReadWord_bound s)).trans hR)

/-- Dispatch each chronological native read of a compiled target CCZ
using its public stage number. -/
theorem targetCCZReadProgram_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (s : Fin 10) {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str)
        (place : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
        (keys : Fin (cczUseReadRoleCount s) → Str) (gates reports : ℕ),
        (∀ r, targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s r) =
          tup [wireList (List.ofFn fun j => place (r,j)),keys r]) →
        16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
        f (tup [unary s.val,tup [unary ambient,unary gates,unary reports,unary (3*7^v),
          tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
            tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]]]) =
          evalProgram ambient gates reports
            (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl := by
  choose emit hEmit he using (fun s => targetCCZReadProgramAt_polytime split tracks s)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let table (w : Str) := tup ((List.ofFn fun s => emit s ∘ field 1).map fun f => f w)
  have hTable : PolyTimeComputable table := by
    apply tuple_polytime
    intro f hf
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hf
    exact (hEmit s).comp (hField 1)
  refine ⟨fun w => lookup (tup [field 0 w,table w]),hLookup.comp ((hField 0).tup2 hTable),?_⟩
  intro s v base height ambient roster R member incoming place keys gates reports hPlace hg hR
  let cfg := tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
    tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]
  let cmd := tup [unary ambient,unary gates,unary reports,unary (3*7^v),cfg]
  let w := tup [unary s.val,cmd]
  have hTable' : table w = tup (List.ofFn fun j => emit j cmd) := by
    simp only [table,List.map_ofFn,Function.comp_def,show field 1 w = cmd from hF 1 ![unary s.val,cmd]]
  change lookup (tup [field 0 w,table w]) = _
  rw [show field 0 w = unary s.val from hF 0 ![unary s.val,cmd],hTable',hl _ _ (by simp),List.getElem_ofFn]
  exact he s R member incoming place keys gates reports hPlace hg hR

end QSampVerif
