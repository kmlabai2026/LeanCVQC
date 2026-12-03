import Theorems.Lem_QSampVerif_ProtocolTargetPreparedTable
import Theorems.Lem_QSampVerif_ProtocolTargetLiveCapacity
import Theorems.Lem_QSampVerif_ProtocolTargetTerminalTranscript
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardTranscript
import Theorems.Lem_QSampVerif_ProtocolPreparationJobs

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TrapCode Distillation

attribute [local irreducible] protocolScale

private theorem identityWord_polytime : PolyTimeComputable (id : Str → Str) := by
  have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
    funext w
    simp [StringTransducers.rewriteBits,List.flatMap_singleton']
  exact h ▸ StringTransducers.rewriteBits_polytime ..

theorem targetLogicalWidth_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (ambientWidth C.n (targetTicketBits lam C)) := by
  obtain ⟨compiled,hCompiled,hc⟩ := compiledTargetCircuit_polytime
  obtain ⟨width,hWidth,hw⟩ := TupleFieldEmitter.extractField_polytime 0
  refine ⟨width ∘ compiled,hWidth.comp hCompiled,?_⟩
  intro lam C
  change width (compiled (commonInput lam C)) = _
  rw [hc]
  exact hw [] rfl (unary (ambientWidth C.n (targetTicketBits lam C))) _

/-- The target front context records the original accepted roster and the literal prefix clock. -/
def TargetFrontContextSpec (start : Str → ℕ) (bank f : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (perm : Str) (roster : List Str),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    bank view = tup [perm,tup roster] →
    f view = tup [view,unary (7^v),unary (3*7^v),unary (4^depth),perm,tup roster,unary (start x)]

/-- Target readouts reuse the actual verifier's view, shared mask
permutation, and ordered roster from the accepted front. -/
theorem targetFrontContext_polytime {start : Str → ℕ} {bank : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x))) (hBank : PolyTimeComputable bank) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetFrontContextSpec start bank f := by
  obtain ⟨head,hHead,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose part hPart hP using (fun j : Fin 4 => tupField_polytime j)
  choose pair hPair hT using (fun j : Fin 2 => tupField_polytime j)
  let block := part 0 ∘ head ∘ common
  let count := part 2 ∘ head ∘ common
  have hBlock : PolyTimeComputable block := (hPart 0).comp (hHead.comp hCommon)
  have hCount : PolyTimeComputable count := (hPart 2).comp (hHead.comp hCommon)
  let packet (w : Str) := block w ++ block w ++ block w
  have hPacket : PolyTimeComputable packet := (hBlock.append hBlock).append hBlock
  let fs := [id,block,packet,count,pair 0 ∘ bank,pair 1 ∘ bank,fun w => unary (start (common w))]
  refine ⟨fun w => tup (fs.map fun fn => fn w),tuple_polytime fs ?_,?_⟩
  · intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact identityWord_polytime
    · exact hBlock
    · exact hPacket
    · exact hCount
    · exact (hPair 0).comp hBank
    · exact (hPair 1).comp hBank
    · exact hStart.comp hCommon
  intro V lam C tape tr perm roster x μ v depth view hb
  let clipped := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hX : common view = x := hc ![x,tape,clipped]
  have hAt : head (common view) = preparationTapeHeader μ :=
    (congrArg head hX).trans (hh lam C)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  have hv : block view = unary (7^v) := by
    change part 0 (head (common view)) = _
    rw [hAt]
    exact hP 0 ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hd : count view = unary (4^depth) := by
    change part 2 (head (common view)) = _
    rw [hAt]
    exact hP 2 ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hp : packet view = unary (3*7^v) := by
    rw [show packet view = block view ++ block view ++ block view from rfl,hv]
    simp only [unary,← List.replicate_add]
    congr 1
    omega
  change tup [view,block view,packet view,count view,pair 0 (bank view),pair 1 (bank view),unary (start (common view))] = _
  rw [hv,hp,hd,hb,hX,show pair 0 (tup [perm,tup roster]) = perm from hT 0 ![perm,tup roster],
    show pair 1 (tup [perm,tup roster]) = tup roster from hT 1 ![perm,tup roster]]

/-- The initial byte table uses the first selected zero packet of each original roster job. -/
def TargetInitialFromViewSpec (context f : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str))
    (block depth width start : ℕ) (perm : Str) (roster : List Str),
    let view := V.view (commonInput lam C) tape tr
    context view = tup [view,unary block,unary width,unary (4^depth),perm,tup roster,unary start] →
    (∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
        (L : Fin (ambientWidth C.n (targetTicketBits lam C)) → PreparationLeafPlacement .zero v base ambient sourceRounds plans)
        (keys : List Str) (hLeaf : ∀ i, 0 < (L i).selected.length),
        width = 3*7^v →
        (∀ i, 4^depth ≤ (L i).selected.length) →
        (∀ i (j : Fin (L i).selected.length), mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
          ((L i).copyIndex j).val 0+PreparationTreeKind.zero.resourceRows v ≤ keys.length) →
        (∀ w ∈ keys, w.length ≤ 2) →
        (∀ i, roster[i.val]? = some (distillationKeyRecords ((L i).distillationBank keys))) →
        f view = tup (List.ofFn fun i => targetPreparedPacketRecord (L i) keys depth (hLeaf i) ⟨0,by decide⟩))

/-- Generate the initializer request from the original view and the
same public widths used by the target command stream. -/
theorem targetInitialFromView_polytime {context : Str → Str} (hContext : PolyTimeComputable context) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetInitialFromViewSpec context f := by
  obtain ⟨initial,hInitial,hi⟩ := targetInitialLiveRows_polytime
  obtain ⟨logical,hLogical,hn⟩ := targetLogicalWidth_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let fieldAt (j : Fin 7) := field j ∘ context
  have hAt (j : Fin 7) : PolyTimeComputable (fieldAt j) := (hField j).comp hContext
  let fields := [fieldAt 2,fieldAt 3,fieldAt 5]
  let header (w : Str) := tup (fields.map fun fn => fn w)
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime fields
    intro fn hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals exact hAt _
  refine ⟨fun w => initial (tup [header w,logical (common w)]),
    hInitial.comp (hHeader.tup2 (hLogical.comp hCommon)),?_⟩
  intro V lam C tape tr block depth width start perm roster view hv
  let x := commonInput lam C
  let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hCommon' : common view = x := hc ![x,tape,log]
  let a : Fin 7 → Str := ![view,unary block,unary width,unary (4^depth),perm,tup roster,unary start]
  have hArg (i : Fin 7) : fieldAt i view = a i := (congrArg (field i) hv).trans (hF i a)
  have he : initial (tup [header view,logical (common view)]) =
      initial (tup [tup [unary width,unary (4^depth),tup roster],unary (ambientWidth C.n (targetTicketBits lam C))]) := by
    change initial (tup [tup [fieldAt 2 view,fieldAt 3 view,fieldAt 5 view],logical (common view)]) = _
    rw [hArg,hArg,hArg,hCommon',hn]
    rfl
  intro v base ambient sourceRounds plans L keys hLeaf hw hFit hRows hDigits hRoster
  apply he.trans
  simpa only [hw] using hi lam C L keys roster depth hLeaf hFit hRows hDigits hRoster

end QSampVerif
