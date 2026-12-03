import Theorems.Lem_QSampVerif_ProtocolCCZStaticReplies
import Theorems.Lem_QSampVerif_ProtocolCCZControlledPadPatch
import Theorems.Lem_QSampVerif_ProtocolCCZControlReadPatch

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode PauliBinary GardenHose

/-- The original direct result and the original private roster order are
separate from the permutation and the literal clipped reply. -/
def cczUseReplyContext {v : ℕ} (π : Equiv.Perm (Positions v)) (raw : Str) (decoded order : Bool) : Str :=
  tup [cczStaticReplyContext π raw,[decoded],[order]]

/-- Recover a single authenticated H output from the actual Bell operands
and its own live recipient key. The two other read prefixes have already
propagated the CNOT masks before invoking this compiler. -/
theorem nativeCCZUseHadamardReply_polytime (n : ℕ) (a b : Fin n) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (output : Pad (Positions v))
      (raw : Str) (decoded order : Bool),
      f (tup [cczUseReplyContext π raw decoded order,nativePacketKeys keys,nativePacketKeys ![output]]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π (keys a) (keys b) (nativeBellRawPair (pairs := 1)
            (fun j => raw.getD j.val false) 0)).map fun k =>
              tup [nativePacketKey (absorbLogicalFrame π output k.1 k.2)]) else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZStaticHadamardReply_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨p,hP,hp⟩ := tupField_polytime (0 : Fin 3)
  choose inputRow hInputRow hR using (fun j : Fin n => tupField_polytime j)
  obtain ⟨outputRow,hOutputRow,ho⟩ := tupField_polytime (0 : Fin 1)
  let context := p ∘ field 0
  let left := inputRow a ∘ field 1
  let right := inputRow b ∘ field 1
  let target := outputRow ∘ field 2
  have hContext : PolyTimeComputable context := hP.comp (hField 0)
  have hLeft : PolyTimeComputable left := (hInputRow a).comp (hField 1)
  have hRight : PolyTimeComputable right := (hInputRow b).comp (hField 1)
  have hTarget : PolyTimeComputable target := hOutputRow.comp (hField 2)
  let keys (w : Str) := tup [left w,right w,target w]
  have hKeys : PolyTimeComputable keys := by
    apply tuple_polytime [left,right,target]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hLeft
    · exact hRight
    · exact hTarget
  refine ⟨fun w => check (tup [context w,keys w]),hCheck.comp (hContext.tup2 hKeys),?_⟩
  intro v π input output raw decoded order
  let ctx := cczUseReplyContext π raw decoded order
  let w := tup [ctx,nativePacketKeys input,nativePacketKeys ![output]]
  let fields : Fin 3 → Str := ![ctx,nativePacketKeys input,nativePacketKeys ![output]]
  have hContext' : context w = cczStaticReplyContext π raw :=
    (congrArg p (hF 0 fields)).trans (hp ![cczStaticReplyContext π raw,[decoded],[order]])
  have hA : left w = nativePacketKey (input a) := (congrArg (inputRow a) (hF 1 fields)).trans
    (hR a (fun j => nativePacketKey (input j)))
  have hB : right w = nativePacketKey (input b) := (congrArg (inputRow b) (hF 1 fields)).trans
    (hR b (fun j => nativePacketKey (input j)))
  have hO : target w = nativePacketKey output := (congrArg outputRow (hF 2 fields)).trans
    (ho (fun j => nativePacketKey ((![output] : Fin 1 → Pad (Positions v)) j)))
  change check (tup [context w,tup [left w,right w,target w]]) = _
  rw [hContext',hA,hB,hO]
  exact hc π ![input a,input b,output] raw

/-- The controlled CNOT and its later Pauli correction form one pad patch
on the exact four gadget endpoints and the separate third live packet. -/
theorem nativeCCZUseControlledReply_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 16) (outputs : RegisterKeys v 5)
      (raw : Str) (decoded order : Bool),
      f (tup [cczUseReplyContext π raw decoded order,nativePacketKeys keys,nativePacketKeys outputs]) =
        if 16*(3*7^v) ≤ raw.length then
          let bits := nativeCCZPauliCorrection g decoded
          encOpt ((nativeControlledCNOTResult split tracks π decoded keys (fun j : Fin 4 => outputs (Fin.castLE (by decide) j))
            (fun i => raw.getD i.val false)).map fun ready =>
              ready ++ selfDelim (nativePacketKey (absorbLogicalFrame π (outputs 4) bits.1 bits.2)))
        else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZControlledPadPatch_polytime split tracks g
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose ctx hCtx hC using (fun j : Fin 3 => tupField_polytime j)
  choose static hStatic hS using (fun j : Fin 4 => tupField_polytime j)
  choose outputRow hOutputRow hR using (fun j : Fin 5 => tupField_polytime j)
  let getCtx (j : Fin 3) := ctx j ∘ field 0
  have hGet (j : Fin 3) : PolyTimeComputable (getCtx j) := (hCtx j).comp (hField 0)
  let prep (j : Fin 4) := static j ∘ getCtx 0
  have hPrep (j : Fin 4) : PolyTimeComputable (prep j) := (hStatic j).comp (hGet 0)
  let key (j : Fin 5) := outputRow j ∘ field 2
  have hKey (j : Fin 5) : PolyTimeComputable (key j) := (hOutputRow j).comp (hField 2)
  let endpoints (w : Str) := tup [key 0 w,key 1 w,key 2 w,key 3 w]
  have hEndpoints : PolyTimeComputable endpoints := by
    apply tuple_polytime [key 0,key 1,key 2,key 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hKey _
  refine ⟨fun w => check (tup [getCtx 1 w,prep 1 w,prep 2 w,field 1 w,endpoints w,key 4 w,prep 3 w]),
    hCheck.comp (tuple_polytime [getCtx 1,prep 1,prep 2,field 1,endpoints,key 4,prep 3] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hGet 1
    · exact hPrep 1
    · exact hPrep 2
    · exact hField 1
    · exact hEndpoints
    · exact hKey 4
    · exact hPrep 3
  intro v π keys outputs raw decoded order
  let st := cczStaticReplyContext π raw
  let con := cczUseReplyContext π raw decoded order
  let a : Fin 3 → Str := ![con,nativePacketKeys keys,nativePacketKeys outputs]
  let w := tup (List.ofFn a)
  let s : Fin 4 → Str := ![unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]
  have hCon (j : Fin 3) : getCtx j w = (![st,[decoded],[order]] : Fin 3 → Str) j :=
    (congrArg (ctx j) (hF 0 a)).trans (hC j ![st,[decoded],[order]])
  have hS' (j : Fin 4) : prep j w = s j := (congrArg (static j) (hCon 0)).trans (hS j s)
  have hK (j : Fin 5) : key j w = nativePacketKey (outputs j) :=
    (congrArg (outputRow j) (hF 2 a)).trans (hR j (fun j => nativePacketKey (outputs j)))
  let out (j : Fin 4) := outputs (Fin.castLE (by decide) j)
  have hOut : endpoints w = nativePacketKeys out := by
    change tup [key 0 w,key 1 w,key 2 w,key 3 w] = _
    rw [hK,hK,hK,hK]
    rfl
  change check (tup [getCtx 1 w,prep 1 w,prep 2 w,field 1 w,endpoints w,key 4 w,prep 3 w]) = _
  rw [hCon,hS',hS',show field 1 w = nativePacketKeys keys from hF 1 a,hOut,hK,hS']
  exact hc π decoded keys out (outputs 4) raw

/-- The direct report uses the current key of its measured row and the
original secret order of the gadget loaded immediately after that report. -/
theorem nativeCCZUseControlReply_polytime (B : MeasurementBasis) (n : ℕ) (measured : Fin n) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (raw : Str) (decoded order : Bool),
      f (tup [cczUseReplyContext π raw decoded order,nativePacketKeys keys]) =
        if 3*7^v ≤ raw.length then
          nativeCCZControlCode order (B.decode v π (keys measured)
            (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0))
        else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZControlReadPatch_polytime B
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose ctx hCtx hC using (fun j : Fin 3 => tupField_polytime j)
  choose static hStatic hS using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨row,hRow,hr⟩ := tupField_polytime measured
  let getCtx (j : Fin 3) := ctx j ∘ pair 0
  have hGet (j : Fin 3) : PolyTimeComputable (getCtx j) := (hCtx j).comp (hPair 0)
  let prep (j : Fin 4) := static j ∘ getCtx 0
  have hPrep (j : Fin 4) : PolyTimeComputable (prep j) := (hStatic j).comp (hGet 0)
  let key := row ∘ pair 1
  have hKey : PolyTimeComputable key := hRow.comp (hPair 1)
  let args (w : Str) := tup [prep 1 w,prep 2 w,key w,prep 3 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [prep 1,prep 2,key,prep 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hPrep 1
    · exact hPrep 2
    · exact hKey
    · exact hPrep 3
  refine ⟨fun w => check (tup [getCtx 2 w,args w]),hCheck.comp ((hGet 2).tup2 hArgs),?_⟩
  intro v π keys raw decoded order
  let st := cczStaticReplyContext π raw
  let con := cczUseReplyContext π raw decoded order
  let w := tup [con,nativePacketKeys keys]
  let s : Fin 4 → Str := ![unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]
  have hCon (j : Fin 3) : getCtx j w = (![st,[decoded],[order]] : Fin 3 → Str) j :=
    (congrArg (ctx j) (hP 0 ![con,nativePacketKeys keys])).trans (hC j ![st,[decoded],[order]])
  have hS' (j : Fin 4) : prep j w = s j := (congrArg (static j) (hCon 0)).trans (hS j s)
  have hK : key w = nativePacketKey (keys measured) :=
    (congrArg row (hP 1 ![con,nativePacketKeys keys])).trans (hr (fun j => nativePacketKey (keys j)))
  change check (tup [getCtx 2 w,tup [prep 1 w,prep 2 w,key w,prep 3 w]]) = _
  rw [hCon,hS',hS',hK,hS']
  exact hc π order (keys measured) raw

end QSampVerif.TriorthogonalCCZ
