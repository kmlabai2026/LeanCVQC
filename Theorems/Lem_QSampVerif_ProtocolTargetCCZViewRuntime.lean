import Theorems.Lem_QSampVerif_ProtocolTargetCCZPrepareRequest
import Theorems.Lem_QSampVerif_ProtocolTargetCCZTranscriptCommand
import Theorems.Lem_QSampVerif_ProtocolTargetCCZGateAdvance
import Theorems.Lem_QSampVerif_ProtocolTargetFromRetained

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- The completed target gate advances from the original rooted request. -/
def TargetCCZAdvanceFromViewSpec (prepare finish bounds f : Str → Str) : Prop :=
  (∀ context retained i live view (width start ambient gates reports : ℕ) rows replay complete x tape log,
    prepare (tup [context,unary i,retained,live]) =
      encOpt (some (tup [view,unary i,unary width,rows,replay,complete,unary start])) →
    view = tup [x,tape,log] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    f (tup [tup [tup [context,retained],unary i],live]) =
      finish (tup [view,unary i,unary ambient,unary width,rows,replay,complete,unary start])) ∧
  (∀ context retained i live, prepare (tup [context,unary i,retained,live]) = [false] →
    f (tup [tup [tup [context,retained],unary i],live]) = [false])

/-- Replay one complete target CCZ with the exact request derived from
the rooted Section 10 supplies. A rejected root cannot advance replay. -/
theorem targetCCZAdvanceFromView_polytime {prepare finish bounds : Str → Str}
    (hPrepare : PolyTimeComputable prepare) (hFinish : PolyTimeComputable finish) (hBounds : PolyTimeComputable bounds) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZAdvanceFromViewSpec prepare finish bounds f := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let ctx := pair 0 ∘ pair 0 ∘ pair 0
  let index := pair 1 ∘ pair 0
  let ret := pair 1 ∘ pair 0 ∘ pair 0
  let live := pair 1
  have hCtx : PolyTimeComputable ctx := (hPair 0).comp ((hPair 0).comp (hPair 0))
  have hIndex : PolyTimeComputable index := (hPair 1).comp (hPair 0)
  have hRet : PolyTimeComputable ret := (hPair 1).comp ((hPair 0).comp (hPair 0))
  let req (w : Str) := prepare (tup [ctx w,index w,ret w,live w])
  have hReq : PolyTimeComputable req := by
    apply hPrepare.comp
    apply tuple_polytime [ctx,index,ret,live]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hCtx | exact hIndex | exact hRet | exact hPair _
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  obtain ⟨head,hHead,hh⟩ := tupField_polytime (0 : Fin 3)
  let part (j : Fin 7) := field j ∘ pair 1
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hField j).comp (hPair 1)
  let ambient := head ∘ bounds ∘ head ∘ part 0
  have hAmbient : PolyTimeComputable ambient := hHead.comp (hBounds.comp (hHead.comp (hPart 0)))
  let fs := [part 0,part 1,ambient,part 2,part 3,part 4,part 5,part 6]
  let emit (w : Str) := finish (tup (fs.map fun fn => fn w))
  have hEmit : PolyTimeComputable emit := by
    apply hFinish.comp
    apply tuple_polytime fs
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPart _ | exact hAmbient
  obtain ⟨f,hf,hr⟩ := nativeVerifierStateBind_polytime hEmit
  have atRequest (con retWord : Str) (i : ℕ) (l : Str) :
      req (tup [tup [tup [con,retWord],unary i],l]) = prepare (tup [con,unary i,retWord,l]) := by
    let a := tup [con,retWord]
    let payload := tup [a,unary i]
    let w := tup [payload,l]
    have h0 : pair 0 w = payload := hP 0 ![payload,l]
    have h1 : pair 1 w = l := hP 1 ![payload,l]
    have hA : pair 0 payload = a := hP 0 ![a,unary i]
    have hI : pair 1 payload = unary i := hP 1 ![a,unary i]
    have hC : pair 0 a = con := hP 0 ![con,retWord]
    have hR : pair 1 a = retWord := hP 1 ![con,retWord]
    change prepare (tup [pair 0 (pair 0 (pair 0 w)),pair 1 (pair 0 w),pair 1 (pair 0 (pair 0 w)),pair 1 w]) = _
    rw [h0,h1,hA,hI,hC,hR]
  refine ⟨fun w => f (tup [w,req w]),hf.comp (hIdentity.tup2 hReq),?_,?_⟩
  · intro con retWord i l view width start n gates reports rows replay complete x tape log he hv hb
    let w := tup [tup [tup [con,retWord],unary i],l]
    let c : Fin 7 → Str := ![view,unary i,unary width,rows,replay,complete,unary start]
    let ready := tup (List.ofFn c)
    have hReq' : req w = encOpt (some ready) := (atRequest con retWord i l).trans he
    let p := tup [w,ready]
    have hPart' (j : Fin 7) : part j p = c j := (congrArg (field j) (hP 1 ![w,ready])).trans (hF j c)
    have hAmbient' : ambient p = unary n := by
      change head (bounds (head (part 0 p))) = _
      rw [show part 0 p = view from hPart' 0,hv,show head (tup [x,tape,log]) = x from hh ![x,tape,log],hb]
      exact hh ![unary n,unary gates,unary reports]
    change f (tup [w,req w]) = _
    rw [hReq',hr]
    change finish (tup [part 0 p,part 1 p,ambient p,part 2 p,part 3 p,part 4 p,part 5 p,part 6 p]) = _
    rw [hAmbient',hPart',hPart',hPart',hPart',hPart',hPart',hPart']
    rfl
  · intro con retWord i l he
    let w := tup [tup [tup [con,retWord],unary i],l]
    have hReq' : req w = encOpt none := (atRequest con retWord i l).trans he
    change f (tup [w,req w]) = _
    rw [hReq',hr]

/-- The literal target command uses the same prepared request as replay. -/
def TargetCCZSendFromViewSpec (context prepare emit bounds f : Str → Str) : Prop :=
  (∀ view retained i stage live (width start ambient gates reports : ℕ) rows replay complete x tape log,
    prepare (tup [context view,unary i,retained,live]) =
      encOpt (some (tup [view,unary i,unary width,rows,replay,complete,unary start])) →
    view = tup [x,tape,log] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    f (tup [tup [unary i,unary stage,tup [view,live]],retained]) =
      emit (tup [view,unary i,unary stage,unary ambient,unary gates,unary reports,unary width,rows,replay,unary start])) ∧
  (∀ view retained i stage live, prepare (tup [context view,unary i,retained,live]) = [false] →
    f (tup [tup [unary i,unary stage,tup [view,live]],retained]) = [])

/-- Emit the current native CCZ read after preparing the same rooted
request used by the completed gate's authenticated feedback. -/
theorem targetCCZSendFromView_polytime {context prepare emit bounds : Str → Str}
    (hContext : PolyTimeComputable context) (hPrepare : PolyTimeComputable prepare)
    (hEmit : PolyTimeComputable emit) (hBounds : PolyTimeComputable bounds) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZSendFromViewSpec context prepare emit bounds f := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose normalized hNorm hN using (fun j : Fin 7 => tupField_polytime j)
  obtain ⟨dropFlag,hDropFlag,hDrop⟩ := dropLeadingBit_polytime
  let payload := field 2 ∘ pair 0
  have hPayload : PolyTimeComputable payload := (hField 2).comp (hPair 0)
  let contextOf := context ∘ pair 0 ∘ payload
  have hContextOf : PolyTimeComputable contextOf := hContext.comp ((hPair 0).comp hPayload)
  let index := field 0 ∘ pair 0
  have hIndex : PolyTimeComputable index := (hField 0).comp (hPair 0)
  let live := pair 1 ∘ payload
  have hLive : PolyTimeComputable live := (hPair 1).comp hPayload
  let req (w : Str) := prepare (tup [contextOf w,index w,pair 1 w,live w])
  have hReq : PolyTimeComputable req := by
    apply hPrepare.comp
    apply tuple_polytime [contextOf,index,pair 1,live]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hContextOf | exact hIndex | exact hPair _ | exact hLive
  let part (j : Fin 7) := normalized j ∘ pair 1
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hNorm j).comp (hPair 1)
  let slots (j : Fin 3) := field j ∘ bounds ∘ field 0 ∘ part 0
  have hSlots (j : Fin 3) : PolyTimeComputable (slots j) := (hField j).comp (hBounds.comp ((hField 0).comp (hPart 0)))
  let stageOf := field 1 ∘ pair 0 ∘ pair 0
  have hStage : PolyTimeComputable stageOf := (hField 1).comp ((hPair 0).comp (hPair 0))
  let fs := [part 0,part 1,stageOf,slots 0,slots 1,slots 2,part 2,part 3,part 4,part 6]
  let run (w : Str) := true :: emit (tup (fs.map fun fn => fn w))
  have hRun : PolyTimeComputable run := by
    apply (StringTransducers.prepend_polytime [true]).comp
    apply hEmit.comp
    apply tuple_polytime fs
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPart _ | exact hStage | exact hSlots _
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hRun
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  have reqAt (view retWord : Str) (i j : ℕ) (l : Str) :
      req (tup [tup [unary i,unary j,tup [view,l]],retWord]) = prepare (tup [context view,unary i,retWord,l]) := by
    let a := tup [unary i,unary j,tup [view,l]]
    let w := tup [a,retWord]
    have h0 : pair 0 w = a := hP 0 ![a,retWord]
    have h1 : pair 1 w = retWord := hP 1 ![a,retWord]
    have hA : field 2 a = tup [view,l] := hF 2 ![unary i,unary j,tup [view,l]]
    have hI : field 0 a = unary i := hF 0 ![unary i,unary j,tup [view,l]]
    change prepare (tup [context (pair 0 (field 2 (pair 0 w))),field 0 (pair 0 w),pair 1 w,pair 1 (field 2 (pair 0 w))]) = _
    rw [h0,h1,hA,hI,show pair 0 (tup [view,l]) = view from hP 0 ![view,l],
      show pair 1 (tup [view,l]) = l from hP 1 ![view,l]]
  refine ⟨fun w => dropFlag (bind (tup [w,req w])),hDropFlag.comp (hBind.comp (hIdentity.tup2 hReq)),?_,?_⟩
  · intro view retWord i stage l width start n gates reports rows replay complete x tape log he hv hs
    let a := tup [unary i,unary stage,tup [view,l]]
    let w := tup [a,retWord]
    let c : Fin 7 → Str := ![view,unary i,unary width,rows,replay,complete,unary start]
    let ready := tup (List.ofFn c)
    let p := tup [w,ready]
    have hReq' : req w = encOpt (some ready) := (reqAt view retWord i stage l).trans he
    have hPart' (j : Fin 7) : part j p = c j := (congrArg (normalized j) (hP 1 ![w,ready])).trans (hN j c)
    have hStage' : stageOf p = unary stage := by
      change field 1 (pair 0 (pair 0 p)) = _
      rw [show pair 0 p = w from hP 0 ![w,ready],show pair 0 w = a from hP 0 ![a,retWord]]
      exact hF 1 ![unary i,unary stage,tup [view,l]]
    have hSlots' (j : Fin 3) : slots j p = (![unary n,unary gates,unary reports] : Fin 3 → Str) j := by
      change field j (bounds (field 0 (part 0 p))) = _
      rw [show part 0 p = view from hPart' 0,hv,show field 0 (tup [x,tape,log]) = x from hF 0 ![x,tape,log],hs]
      exact hF j ![unary n,unary gates,unary reports]
    change dropFlag (bind (tup [w,req w])) = _
    rw [hReq',hb]
    change dropFlag (true :: emit (tup [part 0 p,part 1 p,stageOf p,slots 0 p,slots 1 p,slots 2 p,
      part 2 p,part 3 p,part 4 p,part 6 p])) = _
    simp only [hDrop,hStage',hPart',hSlots']
    rfl
  · intro view retWord i j l he
    let w := tup [tup [unary i,unary j,tup [view,l]],retWord]
    have hReq' : req w = encOpt none := (reqAt view retWord i j l).trans he
    change dropFlag (bind (tup [w,req w])) = _
    rw [hReq',hb]
    exact hDrop false []

end QSampVerif
