import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootPackets
import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootOrdinal
import Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- The original Section 10 state determines the literal target root records. -/
def TargetCCZRootFromViewSpec (f : Str → Str) : Prop :=
∀ {ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (start first : ℕ)
  (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
  (i : Fin (compiledTargetWord lam C).length) (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C))),
  ∀ (hGate : (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2)),
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ∀ (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth),
    let k := targetCCZRootOrdinal lam C i.val
    let hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
      (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operands hGate)).choose
    let root := R.rootAt ⟨k,hk⟩
    let current := R.stateAt split tracks first (V.msgBound x) tr
    let view := V.view x tape tr
    let c := tup [view,unary (7^v),unary (3*7^v),unary (4^depth),
      wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster,unary start]
    f (tup [c,unary i.val,encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
      encOpt (current.map fun s =>
        let place := targetCCZRootPlacement root.layout hDepth (k*cczDistillationNodes depth) s
        let orig := targetCCZRootOrigin root.layout hDepth (k*cczDistillationNodes depth) s root.keyDigits
        tup [tup (targetRetainedPackets place orig s),tup (List.ofFn fun r => (orig r).code)])

/-- Obtain the magic inputs of the current compiled CCZ directly from
the accepted Sections 8–10 roster and its actual clipped replay state. -/
theorem targetCCZRootFromView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZRootFromViewSpec f := by
  obtain ⟨root,hRoot,hr⟩ := targetCCZRootPackets_polytime
  obtain ⟨ordinal,hOrdinal,ho⟩ := targetCCZRootOrdinal_polytime
  obtain ⟨base,hBase,hb⟩ := targetInstructionRosterBase_polytime
  obtain ⟨frontHeader,hFrontHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨count,hCount,hc⟩ := cczDistillationNodeCount_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose ctx hCtx hC using (fun j : Fin 7 => tupField_polytime j)
  obtain ⟨power,hPower,hp⟩ := tupField_polytime (3 : Fin 4)
  let part (j : Fin 7) := ctx j ∘ field 0
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hCtx j).comp (hField 0)
  let common := field 0 ∘ part 0
  have hCommon : PolyTimeComputable common := (hField 0).comp (hPart 0)
  let req (w : Str) := tup [common w,field 1 w]
  have hReq : PolyTimeComputable req := hCommon.tup2 (hField 1)
  let publicBase := base ∘ req
  have hPublicBase : PolyTimeComputable publicBase := hBase.comp hReq
  let publicIndex := ordinal ∘ req
  have hPublicIndex : PolyTimeComputable publicIndex := hOrdinal.comp hReq
  let nodes := count ∘ power ∘ frontHeader ∘ common
  have hNodes : PolyTimeComputable nodes := hCount.comp (hPower.comp (hFrontHeader.comp hCommon))
  let fs := [publicBase,part 3,part 2,nodes,publicIndex,part 5]
  let layout (w : Str) := tup (fs.map fun fn => fn w)
  have hLayout : PolyTimeComputable layout := by
    apply tuple_polytime fs
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPublicBase | exact hPart _ | exact hNodes | exact hPublicIndex
  refine ⟨fun w => root (tup [layout w,field 2 w]),hRoot.comp (hLayout.tup2 (hField 2)),?_⟩
  intro ambient V lam C tape tr start first split tracks i operands hGate x μ v depth R hJobs hDepth k hk q current view c
  let store := encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))
  let a : Fin 3 → Str := ![c,unary i.val,store]
  let w := tup (List.ofFn a)
  let p : Fin 7 → Str := ![view,unary (7^v),unary (3*7^v),unary (4^depth),
    wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster,unary start]
  let log := tup (tr.flatMap fun t => [t.1.take (V.msgBound x),t.2.take (V.msgBound x)])
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hPart' (j : Fin 7) : part j w = p j := (congrArg (ctx j) (hA 0)).trans (hC j p)
  have hX : common w = x := (congrArg (field 0) (hPart' 0)).trans (hF 0 ![x,tape,log])
  have hArg : req w = tup [x,unary i.val] := by
    change tup [common w,field 1 w] = _
    rw [hX,show field 1 w = unary i.val from hA 1]
  have hAt : (cczRootJobIndices R.jobs)[k]? = some (targetInstructionRosterBase lam C i.val) := by
    rw [hJobs]
    exact targetCCZRootOrdinal_at lam C i operands hGate
  have hBefore : q.before.length = targetInstructionRosterBase lam C i.val := by
    rw [List.getElem?_eq_getElem hk,Option.some.injEq] at hAt
    exact q.prefixLength.trans hAt
  have hB : publicBase w = unary q.before.length := by
    change base (req w) = _
    rw [hArg,hBefore]
    exact hb lam C _ i.isLt.le
  have hI : publicIndex w = unary k := by
    change ordinal (req w) = _
    rw [hArg]
    exact ho lam C _ i.isLt.le
  have hN : nodes w = unary (cczDistillationNodes depth) := by
    change count (power (frontHeader (common w))) = _
    rw [hX,hh]
    let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
    rw [show power (preparationTapeHeader μ) = unary (14^depth) from
      hp ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]]
    exact hc depth
  have hLayout' : layout w = tup [unary q.before.length,unary (4^depth),unary (3*7^v),
      unary (cczDistillationNodes depth),unary k,tup q.layout.roster] := by
    change tup [publicBase w,part 3 w,part 2 w,nodes w,publicIndex w,part 5 w] = _
    rw [hB,hI,hN,show part 3 w = unary (4^depth) from hPart' 3,
      show part 2 w = unary (3*7^v) from hPart' 2,show part 5 w = tup R.roster from hPart' 5,q.rosterEq]
  have hState (s : NativeCCZKeyState v) (hs : s ∈ current) :
      s.pads.length = ambient ∧ 42*((k+1)*cczDistillationNodes depth) ≤ s.controls.length ∧
        ∀ d ∈ s.controls,d.length ≤ 2 := by
    obtain ⟨hPad,hControl,hDigits⟩ := R.stateAt_valid split tracks first (V.msgBound x) tr s hs
    refine ⟨hPad,?_,hDigits⟩
    rw [hControl,NativeCCZRun.nodes]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk))
  change root (tup [layout w,field 2 w]) = _
  rw [hLayout',show field 2 w = store from hA 2]
  exact hr q.layout hDepth k current q.keyDigits hState

end QSampVerif
