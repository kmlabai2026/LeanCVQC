import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryPrograms
import Theorems.Lem_QSampVerif_ProtocolTargetReplayFromView

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout

/-- The logical replay storage is sized entirely by the actual padded
physical core and the public target circuit. -/
theorem targetReplayCapacityFromView_polytime {context bounds : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (perm : Str) (roster : List Str)
        (block width leaves start ambient gates reports : ℕ),
        let x := commonInput lam C
        let view := V.view x tape tr
        context view = tup [view,unary block,unary width,unary leaves,perm,tup roster,unary start] →
        bounds x = tup [unary ambient,unary gates,unary reports] →
        f view = unary (targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) width ambient) := by
  obtain ⟨core,hCore,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (2 : Fin 7)
  obtain ⟨logical,hLogical,hl⟩ := targetLogicalWidth_polytime
  obtain ⟨cap,hCap,h⟩ := targetLiveTableCapacity_polytime
  let logicalWidth := logical ∘ core
  let packet := width ∘ context
  let ambient := core ∘ bounds ∘ core
  have hLogicalWidth : PolyTimeComputable logicalWidth := hLogical.comp hCore
  have hPacket : PolyTimeComputable packet := hWidth.comp hContext
  have hAmbient : PolyTimeComputable ambient := hCore.comp (hBounds.comp hCore)
  let fs := [logicalWidth,packet,ambient]
  refine ⟨fun w => cap (tup (fs.map fun f => f w)),hCap.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hLogicalWidth
    · exact hPacket
    · exact hAmbient
  intro V lam C tape tr perm roster block n leaves start a g r x view hCtx hBoundsAt
  let log := tup (tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)])
  have hX : core view = x := hc ![x,tape,log]
  change cap (tup [logical (core view),width (context view),core (bounds (core view))]) = _
  rw [hX,hl,hCtx,show width (tup [view,unary block,unary n,unary leaves,perm,tup roster,unary start]) = unary n from
    hw ![view,unary block,unary n,unary leaves,perm,tup roster,unary start],
    hBoundsAt,show core (tup [unary a,unary g,unary r]) = unary a from hc ![unary a,unary g,unary r]]
  exact h _ _ _

/-- H feedback needs the front context and current live table. The
paired Section 10 state remains available for every CCZ instruction. -/
theorem targetHadamardReplayWithRetained_polytime {hadamard : Str → Str} (hH : PolyTimeComputable hadamard) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ context retained i live,
      f (tup [tup [tup [context,retained],unary i],live]) = hadamard (tup [tup [context,unary i],live]) := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let context := pair 0 ∘ pair 0 ∘ pair 0
  let index := pair 1 ∘ pair 0
  have hContext : PolyTimeComputable context := (hPair 0).comp ((hPair 0).comp (hPair 0))
  have hIndex : PolyTimeComputable index := (hPair 1).comp (hPair 0)
  refine ⟨fun w => hadamard (tup [tup [context w,index w],pair 1 w]),
    hH.comp ((hContext.tup2 hIndex).tup2 (hPair 1)),?_⟩
  intro con retained i live
  let payload := tup [tup [con,retained],unary i]
  let w := tup [payload,live]
  have h0 : pair 0 w = payload := hP 0 ![payload,live]
  have h1 : pair 1 w = live := hP 1 ![payload,live]
  change hadamard (tup [tup [pair 0 (pair 0 (pair 0 w)),pair 1 (pair 0 w)],pair 1 w]) = _
  rw [h0,h1,show pair 0 payload = tup [con,retained] from hP 0 ![tup [con,retained],unary i],
    show pair 1 payload = unary i from hP 1 ![tup [con,retained],unary i],
    show pair 0 (tup [con,retained]) = con from hP 0 ![con,retained]]

/-- Route both the literal current command and the finished replay
through the same final Section 10 pad state. -/
theorem targetCCZCommandWithRetained_polytime {retained emit : Str → Str}
    (hRetained : PolyTimeComputable retained) (hEmit : PolyTimeComputable emit) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ i stage view live,
      let args := tup [unary i,unary stage,tup [view,live]]
      f args = emit (tup [args,retained view]) := by
  obtain ⟨commandArgs,hCommandArgs,h⟩ := tupField_polytime (2 : Fin 3)
  obtain ⟨view,hView,hv⟩ := tupField_polytime (0 : Fin 2)
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (tup [w,retained (view (commandArgs w))]),
    hEmit.comp (hIdentity.tup2 (hRetained.comp (hView.comp hCommandArgs))),?_⟩
  intro i stage original live args
  change emit (tup [args,retained (view (commandArgs args))]) = _
  rw [show commandArgs args = tup [original,live] from h ![unary i,unary stage,tup [original,live]],
    show view (tup [original,live]) = original from hv ![original,live]]

end QSampVerif
