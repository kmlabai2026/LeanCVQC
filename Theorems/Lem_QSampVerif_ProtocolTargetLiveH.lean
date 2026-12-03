import Theorems.Lem_QSampVerif_ProtocolTargetLiveLookup
import Theorems.Lem_QSampVerif_ProtocolTargetLiveCapacity
import Theorems.Lem_QSampVerif_ProtocolTargetNativeReply
import Theorems.Lem_QSampVerif_NativeAuthenticatedReplyGuard

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open NativeProgramEncoding TrapCode TriorthogonalCCZ Distillation CCZInjection

/-- Emit the H Bell command on the current live packet and the first
original H-resource endpoint. The second endpoint is never read here. -/
theorem targetHadamardLiveCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} lam C (i : Fin (compiledTargetWord lam C).length)
      (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient)
      (key first : Pad (Positions v)) (second : Str) (gates reports : ℕ)
      (live : List Str) (hLive : q.val < live.length),
      (compiledTargetWord lam C)[i] = .h q →
      live[q.val] = targetLivePacket (fun j => place (0,j)) key →
      2*(3*7^v) ≤ gates → 2*(3*7^v) ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary (3*7^v),
        tup [tup [commonInput lam C,unary i.val],tup live],
        tup [targetLivePacket (fun j => place (1,j)) first,second]]) =
        evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl := by
  obtain ⟨lookup,hLookup,hl⟩ := targetHadamardLiveLookup_polytime
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadProgram_polytime 1
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let current := pair 0 ∘ pair 1 ∘ lookup ∘ field 4
  have hCurrent : PolyTimeComputable current := (hPair 0).comp ((hPair 1).comp (hLookup.comp (hField 4)))
  let first := pair 0 ∘ pair 0 ∘ field 5
  have hFirst : PolyTimeComputable first := (hPair 0).comp ((hPair 0).comp (hField 5))
  let rows (w : Str) := tup [current w,first w]
  let fs := [field 0,field 1,field 2,rows,field 3]
  refine ⟨fun w => bell (tup (fs.map fun fn => fn w)),hBell.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hCurrent.tup2 hFirst
  intro v ambient lam C i q place key firstKey second gates reports live hLive hInstr hAt hGates hReports
  let req := tup [tup [commonInput lam C,unary i.val],tup live]
  let firstRow := targetLivePacket (fun j => place (1,j)) firstKey
  let a : Fin 6 → Str := ![unary ambient,unary gates,unary reports,unary (3*7^v),req,tup [firstRow,second]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 6) : field j w = a j := hF j a
  let addresses (r : Fin 2) := wireList (List.ofFn fun j => place (r,j))
  have hCurrent' : current w = addresses 0 := by
    change pair 0 (pair 1 (lookup (field 4 w))) = _
    rw [show field 4 w = req from hA 4,hl lam C i q live hLive hInstr,hAt]
    exact (congrArg (pair 0) (hP 1 ![unary q.val,targetLivePacket (fun j => place (0,j)) key])).trans
      (hP 0 ![addresses 0,nativePacketKey key])
  have hFirst' : first w = addresses 1 := by
    change pair 0 (pair 0 (field 5 w)) = _
    rw [show field 5 w = tup [firstRow,second] from hA 5]
    exact (congrArg (pair 0) (hP 0 ![firstRow,second])).trans (hP 0 ![addresses 1,nativePacketKey firstKey])
  have hRows : rows w = packetRows place := by
    change tup [current w,first w] = _
    rw [hCurrent',hFirst']
    rfl
  change bell (tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w]) = _
  rw [hA,hA,hA,hRows,hA]
  exact hb place gates reports (by simpa using hGates) (by simpa using hReports)

/-- Authenticate the clipped H Bell report with the current live key
and the untouched resource keys. On success the surviving endpoint and
its corrected pad replace the packet in the same logical slot. -/
theorem targetHadamardLiveReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} lam C (i : Fin (compiledTargetWord lam C).length)
      (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
      (data first second : Fin (3*7^v) → Fin ambient) (π : Equiv.Perm (Positions v))
      (input firstKey secondKey : Pad (Positions v)) (live : List Str) (raw : Str) (hLive : q.val < live.length),
      (compiledTargetWord lam C)[i] = .h q →
      live[q.val] = targetLivePacket data input →
      f (tup [tup [commonInput lam C,unary i.val],tup live,unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),
        tup [targetLivePacket first firstKey,targetLivePacket second secondKey],raw]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π input firstKey (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)).map
            fun b => tup (live.set q.val (targetLivePacket second (absorbLogicalFrame π secondKey b.1 b.2))))
        else [false] := by
  obtain ⟨lookup,hLookup,hl⟩ := targetHadamardLiveLookup_polytime
  obtain ⟨advance,hAdvance,ha⟩ := targetHadamardAdvance_polytime
  obtain ⟨guard,hGuard,hg⟩ := nativeAuthenticatedReplyGuard_polytime 2
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let selected (w : Str) := lookup (tup [field 0 w,field 1 w])
  have hSelected : PolyTimeComputable selected := hLookup.comp ((hField 0).tup2 (hField 1))
  let liveKey := pair 1 ∘ pair 1 ∘ selected
  let ordinal := pair 0 ∘ selected
  let firstKey := pair 1 ∘ pair 0 ∘ field 4
  let secondKey := pair 1 ∘ pair 1 ∘ field 4
  let secondAddress := pair 0 ∘ pair 1 ∘ field 4
  have hLiveKey : PolyTimeComputable liveKey := (hPair 1).comp ((hPair 1).comp hSelected)
  have hOrdinal : PolyTimeComputable ordinal := (hPair 0).comp hSelected
  have hFirstKey : PolyTimeComputable firstKey := (hPair 1).comp ((hPair 0).comp (hField 4))
  have hSecondKey : PolyTimeComputable secondKey := (hPair 1).comp ((hPair 1).comp (hField 4))
  have hSecondAddress : PolyTimeComputable secondAddress := (hPair 0).comp ((hPair 1).comp (hField 4))
  let nativeKeys (w : Str) := tup [liveKey w,firstKey w]
  have hNativeKeys : PolyTimeComputable nativeKeys := hLiveKey.tup2 hFirstKey
  let frame := [field 2,field 3,nativeKeys,secondKey,field 5]
  let reply (w : Str) := tup (frame.map fun f => f w)
  have hReply : PolyTimeComputable reply := by
    apply tuple_polytime frame
    intro f hf
    simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hNativeKeys | exact hSecondKey
  let args := [reply,field 1,ordinal,secondAddress]
  let updated (w : Str) := advance (tup (args.map fun f => f w))
  have hUpdated : PolyTimeComputable updated := by
    apply hAdvance.comp
    apply tuple_polytime args
    intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hReply | exact hOrdinal | exact hSecondAddress
  let controls := [field 2,field 5,updated]
  refine ⟨fun w => guard (tup (controls.map fun fn => fn w)),hGuard.comp (tuple_polytime controls ?_),?_⟩
  · intro f hf
    simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact hUpdated
  intro v ambient lam C i q data first second π input k₁ k₂ live raw hLive hInstr hAt
  let req := tup [commonInput lam C,unary i.val]
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let x₁ := targetLivePacket first k₁
  let x₂ := targetLivePacket second k₂
  let address₂ := wireList (List.ofFn second)
  let a : Fin 6 → Str := ![req,tup live,unary (7^v),perm,tup [x₁,x₂],raw]
  let w := tup (List.ofFn a)
  have hA (j : Fin 6) : field j w = a j := hF j a
  have hSelected' : selected w = tup [unary q.val,targetLivePacket data input] := by
    change lookup (tup [field 0 w,field 1 w]) = _
    rw [show field 0 w = req from hA 0,show field 1 w = tup live from hA 1,hl lam C i q live hLive hInstr,hAt]
  have hLiveKey' : liveKey w = nativePacketKey input := by
    change pair 1 (pair 1 (selected w)) = _
    rw [hSelected']
    exact (congrArg (pair 1) (hP 1 ![unary q.val,targetLivePacket data input])).trans
      (hP 1 ![wireList (List.ofFn data),nativePacketKey input])
  have hOrd' : ordinal w = unary q.val := (congrArg (pair 0) hSelected').trans
    (hP 0 ![unary q.val,targetLivePacket data input])
  have hFirst' : firstKey w = nativePacketKey k₁ := by
    change pair 1 (pair 0 (field 4 w)) = _
    rw [show field 4 w = tup [x₁,x₂] from hA 4]
    exact (congrArg (pair 1) (hP 0 ![x₁,x₂])).trans (hP 1 ![wireList (List.ofFn first),nativePacketKey k₁])
  have hSecond' : secondKey w = nativePacketKey k₂ := by
    change pair 1 (pair 1 (field 4 w)) = _
    rw [show field 4 w = tup [x₁,x₂] from hA 4]
    exact (congrArg (pair 1) (hP 1 ![x₁,x₂])).trans (hP 1 ![address₂,nativePacketKey k₂])
  have hAddress₂ : secondAddress w = address₂ := by
    change pair 0 (pair 1 (field 4 w)) = _
    rw [show field 4 w = tup [x₁,x₂] from hA 4]
    exact (congrArg (pair 0) (hP 1 ![x₁,x₂])).trans (hP 0 ![address₂,nativePacketKey k₂])
  let n := 2*(3*7^v)
  change guard (tup [field 2 w,field 5 w,updated w]) = _
  rw [show field 2 w = unary (7^v) from hA 2,show field 5 w = raw from hA 5,hg]
  by_cases hSize : n ≤ raw.length
  · rw [if_pos hSize,if_pos hSize]
    let report (j : Fin n) := raw.getD j.val false
    have hRaw : List.ofFn report ++ raw.drop n = raw := nativeReply_take_ofFn raw n hSize
    have hRequest : reply w = tup [unary (7^v),perm,nativePacketKeys ![input,k₁],nativePacketKey k₂,raw] := by
      change tup [field 2 w,field 3 w,tup [liveKey w,firstKey w],secondKey w,field 5 w] = _
      rw [hA,hA,hLiveKey',hFirst',hSecond',hA]
      rfl
    change advance (tup [reply w,field 1 w,ordinal w,secondAddress w]) = _
    rw [hRequest,show field 1 w = tup live from hA 1,hOrd',hAddress₂]
    have ht := ha π input k₁ k₂ report (raw.drop n) live q.val address₂ hLive
    rw [hRaw] at ht
    exact ht
  · rw [if_neg hSize,if_neg hSize]

end QSampVerif
