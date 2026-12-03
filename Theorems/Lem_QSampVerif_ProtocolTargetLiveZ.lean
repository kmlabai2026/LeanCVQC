import Theorems.Lem_QSampVerif_ProtocolTargetLiveLookup
import Theorems.Lem_QSampVerif_ProtocolTargetLiveCapacity
import Theorems.Lem_QSampVerif_NativeAuthenticatedReplyGuard

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open NativeProgramEncoding TrapCode TriorthogonalCCZ Distillation

/-- Emit the terminal Z command from the current packet, on the same
ordered physical addresses its authenticated reply will use. -/
theorem targetTerminalLiveCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} lam C (i : Fin (targetTerminalWires lam C).length)
      (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient) (key : Pad (Positions v))
      (gates reports : ℕ) (live : List Str) (hLive : ((targetTerminalWires lam C)[i]).val < live.length),
      live[((targetTerminalWires lam C)[i]).val] = targetLivePacket (fun j => place (0,j)) key →
      3*7^v ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary (3*7^v),
        tup [tup [commonInput lam C,unary i.val],tup live]]) =
        evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl := by
  obtain ⟨lookup,hLookup,hl⟩ := targetTerminalLiveLookup_polytime
  obtain ⟨read,hRead,hr⟩ := targetTerminalReadProgram_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let address := pair 0 ∘ pair 1 ∘ lookup ∘ field 4
  have hAddress : PolyTimeComputable address := (hPair 0).comp ((hPair 1).comp (hLookup.comp (hField 4)))
  let fs := [field 0,field 1,field 2,field 3,address]
  refine ⟨fun w => read (tup (fs.map fun fn => fn w)),hRead.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hAddress | exact hField _
  intro v ambient lam C i place key gates reports live hLive hAt hReports
  let req := tup [tup [commonInput lam C,unary i.val],tup live]
  let x : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary (3*7^v),req]
  let w := tup (List.ofFn x)
  have hA (j : Fin 5) : field j w = x j := hF j x
  let packet := targetLivePacket (fun j => place (0,j)) key
  let wires := wireList (List.ofFn fun j => place (0,j))
  let q := unary ((targetTerminalWires lam C)[i]).val
  have hAddress' : address w = wires := by
    change pair 0 (pair 1 (lookup (field 4 w))) = _
    rw [show field 4 w = req from hA 4,hl lam C i live hLive,hAt]
    exact (congrArg (pair 0) (hP 1 ![q,packet])).trans (hP 0 ![wires,nativePacketKey key])
  change read (tup [field 0 w,field 1 w,field 2 w,field 3 w,address w]) = _
  rw [hA,hA,hA,hA,hAddress']
  exact hr place gates reports hReports

/-- Decode the actual clipped terminal report at the live packet's
current private pad. A missing physical bit is rejected. -/
theorem targetTerminalLiveReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} lam C (i : Fin (targetTerminalWires lam C).length)
      (place : Fin (3*7^v) → Fin ambient) (key : Pad (Positions v)) (π : Equiv.Perm (Positions v))
      (live : List Str) (raw : Str) (hLive : ((targetTerminalWires lam C)[i]).val < live.length),
      live[((targetTerminalWires lam C)[i]).val] = targetLivePacket place key →
      f (tup [tup [tup [commonInput lam C,unary i.val],tup live],unary (7^v),
        wireList (List.ofFn (flatTrapPermutation π)),raw]) =
        if 3*7^v ≤ raw.length then
          encOptBool (MeasurementBasis.z.decode v π key (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0))
        else [false] := by
  obtain ⟨lookup,hLookup,hl⟩ := targetTerminalLiveLookup_polytime
  obtain ⟨decode,hDecode,hd⟩ := nativeDirectPacketReply_polytime .z
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨snd,hSnd,hs⟩ := tupField_polytime (1 : Fin 2)
  let key := snd ∘ snd ∘ lookup ∘ field 0
  have hKey : PolyTimeComputable key := hSnd.comp (hSnd.comp (hLookup.comp (hField 0)))
  let fs := [field 1,field 2,key,field 3]
  refine ⟨fun w => decode (tup (fs.map fun fn => fn w)),hDecode.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hKey | exact hField _
  intro v ambient lam C i place pad π live raw hLive hAt
  let req := tup [tup [commonInput lam C,unary i.val],tup live]
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let x : Fin 4 → Str := ![req,unary (7^v),perm,raw]
  let w := tup (List.ofFn x)
  have hA (j : Fin 4) : field j w = x j := hF j x
  let packet := targetLivePacket place pad
  let q := unary ((targetTerminalWires lam C)[i]).val
  have hKey' : key w = nativePacketKey pad := by
    change snd (snd (lookup (field 0 w))) = _
    rw [show field 0 w = req from hA 0,hl lam C i live hLive,hAt]
    exact (congrArg snd (hs ![q,packet])).trans (hs ![wireList (List.ofFn place),nativePacketKey pad])
  change decode (tup [field 1 w,field 2 w,key w,field 3 w]) = _
  rw [hA,hA,hKey',hA]
  exact hd π pad raw

end QSampVerif
