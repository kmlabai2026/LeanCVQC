import Theorems.Lem_QSampVerif_ProtocolTargetFrontContext
import Theorems.Lem_QSampVerif_ProtocolTargetViewRuntime

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TrapCode Distillation TriorthogonalCCZ

/-- Connect the native H and terminal Z commands to the same original
front context, compiled instruction slots, and live packet table. -/
theorem targetHZProgramsFromView_polytime {context bounds prepared emitH emitZ : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds)
    (hPrepared : PolyTimeComputable prepared) (hH : PolyTimeComputable emitH) (hZ : PolyTimeComputable emitZ) :
    ∃ H Z : Str → Str, PolyTimeComputable H ∧ PolyTimeComputable Z ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (i : ℕ) (live perm : Str)
        (block width leaves start ambient gates reports : ℕ) (roster : List Str),
        let x := commonInput lam C
        let view := V.view x tape tr
        context view = tup [view,unary block,unary width,unary leaves,perm,tup roster,unary start] →
        bounds x = tup [unary ambient,unary gates,unary reports] →
        let args := tup [unary i,unary 0,tup [view,live]]
        let request := tup [tup [x,unary i],live]
        H args = emitH (tup [unary ambient,unary gates,unary reports,unary width,request,
          prepared (tup [x,unary i,unary width,unary leaves,tup roster])]) ∧
        Z args = emitZ (tup [unary ambient,unary gates,unary reports,unary width,request]) := by
  choose unaryField hUnaryField hU using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let view := pair 0 ∘ unaryField 2
  let live := pair 1 ∘ unaryField 2
  let x := unaryField 0 ∘ view
  have hView : PolyTimeComputable view := (hPair 0).comp (hUnaryField 2)
  have hLive : PolyTimeComputable live := (hPair 1).comp (hUnaryField 2)
  have hX : PolyTimeComputable x := (hUnaryField 0).comp hView
  let ctx (j : Fin 7) := field j ∘ context ∘ view
  have hCtx (j : Fin 7) : PolyTimeComputable (ctx j) := (hField j).comp (hContext.comp hView)
  let size (j : Fin 3) := unaryField j ∘ bounds ∘ x
  have hSize (j : Fin 3) : PolyTimeComputable (size j) := (hUnaryField j).comp (hBounds.comp hX)
  let req (w : Str) := tup [tup [x w,unaryField 0 w],live w]
  have hReq : PolyTimeComputable req := (hX.tup2 (hUnaryField 0)).tup2 hLive
  let res (w : Str) := prepared (tup [x w,unaryField 0 w,ctx 2 w,ctx 3 w,ctx 5 w])
  have hRes : PolyTimeComputable res := by
    apply hPrepared.comp
    apply tuple_polytime [x,unaryField 0,ctx 2,ctx 3,ctx 5]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hX | exact hUnaryField _ | exact hCtx _
  let fs := [size 0,size 1,size 2,ctx 2,req]
  have hFs : ∀ fn ∈ fs, PolyTimeComputable fn := by
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hSize _ | exact hCtx _ | exact hReq
  refine ⟨fun w => emitH (tup ((fs++[res]).map fun fn => fn w)),
    fun w => emitZ (tup (fs.map fun fn => fn w)),hH.comp (tuple_polytime _ ?_),
    hZ.comp (tuple_polytime fs hFs),?_⟩
  · intro fn hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hFs fn hf
    · obtain rfl := List.mem_singleton.mp hf
      exact hRes
  intro V lam C tape tr i l perm block width leaves start ambient gates reports roster common original hc hb w request
  let a : Fin 3 → Str := ![unary i,unary 0,tup [original,l]]
  let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound common),r.2.take (V.msgBound common)])
  have hI : unaryField 0 w = unary i := hU 0 a
  have hArgs : unaryField 2 w = tup [original,l] := hU 2 a
  have hV : view w = original := (congrArg (pair 0) hArgs).trans (hP 0 ![original,l])
  have hL : live w = l := (congrArg (pair 1) hArgs).trans (hP 1 ![original,l])
  have hCommon : x w = common := (congrArg (unaryField 0) hV).trans (hU 0 ![common,tape,log])
  let c : Fin 7 → Str := ![original,unary block,unary width,unary leaves,perm,tup roster,unary start]
  have hPart (j : Fin 7) : ctx j w = c j := by
    change field j (context (view w)) = _
    rw [hV,hc]
    exact hF j c
  let b : Fin 3 → Str := ![unary ambient,unary gates,unary reports]
  have hBound (j : Fin 3) : size j w = b j := by
    change unaryField j (bounds (x w)) = _
    rw [hCommon,hb]
    exact hU j b
  have hReq' : req w = request := by
    change tup [tup [x w,unaryField 0 w],live w] = _
    rw [hCommon,hI,hL]
  have hRes' : res w = prepared (tup [common,unary i,unary width,unary leaves,tup roster]) := by
    change prepared (tup [x w,unaryField 0 w,ctx 2 w,ctx 3 w,ctx 5 w]) = _
    rw [hCommon,hI,hPart,hPart,hPart]
    rfl
  constructor
  · change emitH (tup [size 0 w,size 1 w,size 2 w,ctx 2 w,req w,res w]) = _
    rw [hBound,hBound,hBound,hPart,hReq',hRes']
    rfl
  · change emitZ (tup [size 0 w,size 1 w,size 2 w,ctx 2 w,req w]) = _
    rw [hBound,hBound,hBound,hPart,hReq']
    rfl

/-- Terminal readout uses the actual authenticated live table and the
absolute transcript start from the preparation and CCZ prefix. -/
theorem targetTerminalFromView_polytime {context : Str → Str} (hContext : PolyTimeComputable context) :
    ∃ output : Str → Str, PolyTimeComputable output ∧
    ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (start : ℕ) (π : Equiv.Perm (Positions v))
      (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin ambient)
      (key : Fin (targetTerminalWires lam C).length → Pad (Positions v)) (leaves : ℕ) (roster : List Str)
      (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
      (hRounds : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length),
      (∀ i : Fin (targetTerminalWires lam C).length,
        live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (key i)) →
      let view := V.view (commonInput lam C) tape tr
      let perm := wireList (List.ofFn (flatTrapPermutation π))
      context view = tup [view,unary (7^v),unary (3*7^v),unary leaves,perm,tup roster,unary start] →
      let raw (i : Fin (targetTerminalWires lam C).length) :=
        (tr[protocolTargetTerminalStart start lam C+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound (commonInput lam C))
      let answers := List.ofFn fun i => if 3*7^v ≤ (raw i).length then
        MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
      else none
      output (tup [view,tup live]) = encOpt (targetTerminalOutput answers) := by
  obtain ⟨f,hf,h⟩ := targetTerminalTranscriptOutput_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let part j := field j ∘ context ∘ pair 0
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hField j).comp (hContext.comp (hPair 0))
  let fields := [pair 0,part 1,part 4,pair 1,part 6]
  refine ⟨fun w => f (tup (fields.map fun fn => fn w)),hf.comp (tuple_polytime fields ?_),?_⟩
  · intro fn hf'
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPair _ | exact hPart _
  intro v ambient V lam C tape tr start π live place key leaves roster hLive hRounds hAt view perm hc raw answers
  let w := tup [view,tup live]
  have hView : pair 0 w = view := hP 0 ![view,tup live]
  have hLive' : pair 1 w = tup live := hP 1 ![view,tup live]
  let a : Fin 7 → Str := ![view,unary (7^v),unary (3*7^v),unary leaves,perm,tup roster,unary start]
  have hCtx (j : Fin 7) : part j w = a j := by
    change field j (context (pair 0 w)) = _
    rw [hView,hc]
    exact hF j a
  change f (tup [pair 0 w,part 1 w,part 4 w,pair 1 w,part 6 w]) = _
  rw [hView,hLive',hCtx,hCtx,hCtx]
  exact h V lam C tape tr start π live place key hLive hRounds hAt

end QSampVerif
