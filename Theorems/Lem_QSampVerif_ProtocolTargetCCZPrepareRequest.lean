import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootFromView
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLivePackets
import Theorems.Lem_QSampVerif_ProtocolTargetCCZReplayRequest
import Theorems.Lem_QSampVerif_ProtocolDistillationOrderTable
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuxiliary

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ

private theorem targetConstant_polytime (word : Str) : PolyTimeComputable (fun _ : Str => word) := by
  have h : StringTransducers.rewriteBits word [] (fun _ => []) = fun _ : Str => word := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact h ▸ StringTransducers.rewriteBits_polytime ..

/-- The three fresh ordered gadgets use the secret switch bits from
their own jobs on the original preparation tape. -/
def targetCCZSecretOrder (base : ℕ) (orders : List Bool) (g : Fin 3) : Bool :=
  orders.getD (base + (5+g.val)) false

theorem targetCCZSecretOrder_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base orders, (∀ g : Fin 3, base + (5+g.val) < orders.length) →
      f (tup [unary base,tup (orders.map fun b => [b])]) =
        tup (List.ofFn fun g => [targetCCZSecretOrder base orders g]) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let shift (g : Fin 3) (w : Str) := pair 0 w ++ unary (5+g.val)
  let order (g : Fin 3) (w : Str) := lookup (tup [shift g w,pair 1 w])
  have hOrder (g : Fin 3) : PolyTimeComputable (order g) :=
    hLookup.comp (((hPair 0).append (targetConstant_polytime _)).tup2 (hPair 1))
  refine ⟨fun w => tup ((List.ofFn order).map fun fn => fn w),tuple_polytime (List.ofFn order) ?_,?_⟩
  · intro fn hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact hOrder j
  intro base orders h
  let table := tup (orders.map fun b => [b])
  let w := tup [unary base,table]
  have hAt (g : Fin 3) : order g w = [targetCCZSecretOrder base orders g] := by
    let index := base + (5+g.val)
    have hIdx : shift g w = unary index := by
      change pair 0 w ++ unary (5+g.val) = _
      rw [show pair 0 w = unary base from hP 0 ![unary base,table]]
      exact (List.replicate_add _ _ true).symm
    change lookup (tup [shift g w,pair 1 w]) = _
    rw [hIdx,show pair 1 w = table from hP 1 ![unary base,table],
      hl _ _ (by simpa only [List.length_map] using h g),List.getElem_map]
    rw [targetCCZSecretOrder,List.getD_eq_getElem _ _ (h g)]
  change tup ((List.ofFn order).map fun fn => fn w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

/-- The exact target CCZ request uses the original rooted packets and secret orders. -/
def TargetCCZPrepareRequestSpec (roots offset f : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C))) (live : List Str)
    (hLive : ∀ r, (operand r).val < live.length) (retained perm : Str) (roster : List Str)
    (block width leaves start first : ℕ) (magic : Option (Str × Str)),
    (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2) →
    let x := commonInput lam C
    let view := V.view x tape tr
    let c := tup [view,unary block,unary width,unary leaves,perm,tup roster,unary start]
    let base := targetInstructionRosterBase lam C i.val
    let orders := protocolDistillationOrderTable lam C first tape
    offset x = unary first →
    (∀ g : Fin 3, base + (5+g.val) < orders.length) →
    roots (tup [c,unary i.val,retained]) = encOpt (magic.map fun p => tup [p.1,p.2]) →
    f (tup [c,unary i.val,retained,tup live]) =
      encOpt (magic.map fun p =>
        let header := tup [unary width,unary leaves,unary base,tup roster]
        let input := p.1 ++ tup (List.ofFn fun r => live[(operand r).val]'(hLive r))
        let fallback := p.2 ++ p.2
        let replay := targetCCZReplayRequestContext header input fallback (unary block) perm
          (tup (List.ofFn fun g => [targetCCZSecretOrder base orders g]))
        let finish := tup [header,input,fallback,wireList (List.ofFn operand),tup live]
        tup [view,unary i.val,unary width,input,replay,finish,unary start])

/-- Share the original rooted resource, current operand records and
secret order between the native send and completed CCZ feedback. Each
input pad is seeded from its live record. The original root mask backs
each initial input slot in the key loader. -/
theorem targetCCZPrepareRequest_polytime {roots offset : Str → Str}
    (hRoots : PolyTimeComputable roots) (hOffset : PolyTimeComputable offset) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZPrepareRequestSpec roots offset f := by
  obtain ⟨data,hData,hd⟩ := targetCCZLivePackets_polytime
  obtain ⟨orders,hOrders,ho⟩ := protocolDistillationOrderTable_polytime
  obtain ⟨order,hOrder,hb⟩ := targetCCZSecretOrder_polytime
  choose part hPart hP using (fun j : Fin 4 => tupField_polytime j)
  choose ctx hCtx hC using (fun j : Fin 7 => tupField_polytime j)
  choose pair hPair hT using (fun j : Fin 2 => tupField_polytime j)
  choose viewField hViewField hV using (fun j : Fin 3 => tupField_polytime j)
  let cell (j : Fin 4) := part j ∘ pair 0
  have hCell (j : Fin 4) : PolyTimeComputable (cell j) := (hPart j).comp (hPair 0)
  let context (j : Fin 7) := ctx j ∘ cell 0
  have hContext (j : Fin 7) : PolyTimeComputable (context j) := (hCtx j).comp (hCell 0)
  let view := context 0
  let common := viewField 0 ∘ view
  let tape := viewField 1 ∘ view
  have hCommon : PolyTimeComputable common := (hViewField 0).comp (hContext 0)
  have hTape : PolyTimeComputable tape := (hViewField 1).comp (hContext 0)
  let inputs (w : Str) := data (tup [common w,cell 1 w,cell 3 w,cell 2 w])
  have hInputs : PolyTimeComputable inputs := by
    apply hData.comp
    apply tuple_polytime [common,cell 1,cell 3,cell 2]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hCommon | exact hCell _
  let rd (j : Fin 4) := part j ∘ inputs
  have hRd (j : Fin 4) : PolyTimeComputable (rd j) := (hPart j).comp hInputs
  let magic (j : Fin 2) := pair j ∘ pair 1
  have hMagic (j : Fin 2) : PolyTimeComputable (magic j) := (hPair j).comp (hPair 1)
  let table (w : Str) := orders (tup [common w,offset (common w),tape w])
  have hTable : PolyTimeComputable table := by
    apply hOrders.comp
    apply tuple_polytime [common,offset ∘ common,tape]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCommon
    · exact hOffset.comp hCommon
    · exact hTape
  let secret (w : Str) := order (tup [rd 1 w,table w])
  have hSecret : PolyTimeComputable secret := hOrder.comp ((hRd 1).tup2 hTable)
  let header (w : Str) := tup [context 2 w,context 3 w,rd 1 w,context 5 w]
  have hHead : PolyTimeComputable header := by
    apply tuple_polytime [context 2,context 3,rd 1,context 5]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hContext _ | exact hRd _
  let rows (w : Str) := magic 0 w ++ rd 2 w
  have hRows : PolyTimeComputable rows := (hMagic 0).append (hRd 2)
  let fallback (w : Str) := magic 1 w ++ magic 1 w
  have hFallback : PolyTimeComputable fallback := (hMagic 1).append (hMagic 1)
  let step (w : Str) := tup [header w,rows w,fallback w,context 1 w,context 4 w,secret w]
  have hStep : PolyTimeComputable step := by
    apply tuple_polytime [header,rows,fallback,context 1,context 4,secret]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hHead | exact hRows | exact hFallback | exact hContext _ | exact hSecret
  let finish (w : Str) := tup [header w,rows w,fallback w,rd 0 w,cell 3 w]
  have hFinish : PolyTimeComputable finish := by
    apply tuple_polytime [header,rows,fallback,rd 0,cell 3]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hHead | exact hRows | exact hFallback | exact hRd _ | exact hCell _
  let fs := [view,cell 1,context 2,rows,step,finish,context 6]
  let pack (w : Str) := true :: tup (fs.map fun fn => fn w)
  have hPack : PolyTimeComputable pack := by
    apply (StringTransducers.prepend_polytime [true]).comp
    apply tuple_polytime fs
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hContext _ | exact hCell _ | exact hRows | exact hStep | exact hFinish
  obtain ⟨bind,hBind,hbind⟩ := nativeVerifierStateBind_polytime hPack
  let rootRows (w : Str) := roots (tup [part 0 w,part 1 w,part 2 w])
  have hRootRows : PolyTimeComputable rootRows := by
    apply hRoots.comp
    apply tuple_polytime [part 0,part 1,part 2]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hPart _
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have hid : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact hid ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => bind (tup [w,rootRows w]),hBind.comp (hIdentity.tup2 hRootRows),?_⟩
  intro V lam C t tr i operand live hLive retained perm roster block width leaves start first active hGate x v c base
    privateOrders hOff hOrderFit hRoot
  let a : Fin 4 → Str := ![c,unary i.val,retained,tup live]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : part j w = a j := hP j a
  have hRoot' : rootRows w = encOpt (active.map fun p => tup [p.1,p.2]) := by
    change roots (tup [part 0 w,part 1 w,part 2 w]) = _
    rw [hA,hA,hA]
    exact hRoot
  change bind (tup [w,rootRows w]) = _
  rw [hRoot',hbind]
  cases active with
  | none => rfl
  | some p =>
    let q := tup [p.1,p.2]
    let u := tup [w,q]
    let ca : Fin 7 → Str := ![v,unary block,unary width,unary leaves,perm,tup roster,unary start]
    have hCell' (j : Fin 4) : cell j u = a j := (congrArg (part j) (hT 0 ![w,q])).trans (hA j)
    have hContext' (j : Fin 7) : context j u = ca j := (congrArg (ctx j) (hCell' 0)).trans (hC j ca)
    let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
    have hCommon' : common u = x := (congrArg (viewField 0) (hContext' 0)).trans (hV 0 ![x,t,log])
    have hTape' : tape u = t := (congrArg (viewField 1) (hContext' 0)).trans (hV 1 ![x,t,log])
    let selected := tup (List.ofFn fun r => live[(operand r).val]'(hLive r))
    let addresses := wireList (List.ofFn operand)
    let ra : Fin 4 → Str := ![addresses,unary base,selected,retained]
    have hInputs' : inputs u = tup (List.ofFn ra) := by
      change data (tup [common u,cell 1 u,cell 3 u,cell 2 u]) = _
      rw [hCommon',hCell',hCell',hCell']
      exact hd lam C i operand live retained hLive hGate
    have hRd' (j : Fin 4) : rd j u = ra j := (congrArg (part j) hInputs').trans (hP j ra)
    have hSecret' : secret u = tup (List.ofFn fun g => [targetCCZSecretOrder base privateOrders g]) := by
      change order (tup [rd 1 u,orders (tup [common u,offset (common u),tape u])]) = _
      rw [hCommon',hOff,hTape',ho,show rd 1 u = unary base from hRd' 1]
      exact hb base privateOrders hOrderFit
    have hRow' : rows u = p.1 ++ selected := by
      change pair 0 (pair 1 u) ++ rd 2 u = _
      rw [show pair 1 u = q from hT 1 ![w,q],show pair 0 q = p.1 from hT 0 ![p.1,p.2],
        show rd 2 u = selected from hRd' 2]
    have hFallback' : fallback u = p.2 ++ p.2 := by
      change pair 1 (pair 1 u) ++ pair 1 (pair 1 u) = _
      rw [show pair 1 u = q from hT 1 ![w,q],show pair 1 q = p.2 from hT 1 ![p.1,p.2]]
    have hHeader' : header u = tup [unary width,unary leaves,unary base,tup roster] := by
      change tup [context 2 u,context 3 u,rd 1 u,context 5 u] = _
      rw [hContext',hContext',hContext',hRd']
      rfl
    change true :: tup [view u,cell 1 u,context 2 u,rows u,
      tup [header u,rows u,fallback u,context 1 u,context 4 u,secret u],
      tup [header u,rows u,fallback u,rd 0 u,cell 3 u],context 6 u] = _
    simp only [view,hContext',hCell',hRow',hHeader',hFallback',hSecret',hRd']
    rfl

end QSampVerif
