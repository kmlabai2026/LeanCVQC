import Theorems.Lem_QSampVerif_CCZNativeRosterLookup
import Theorems.Lem_QSampVerif_CCZNativeTreePlacement
import Theorems.Lem_QSampVerif_TriorthogonalNativePacketRows

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The first selected accepted leaf addresses for every requested
auxiliary job, in its original authenticated coordinate order. -/
structure CCZAcceptedNodeRoster (width ambient : ℕ) (roster : List Str) (base : ℕ) where
  root (s : CCZPreparedAuxPacket) : Fin (s.kind.logicalWires*width) ↪ Fin ambient
  record (s : CCZPreparedAuxPacket) : ∃ h : base+s.job.val < roster.length, ∃ keys tail,
    roster[base+s.job.val]'h = tup (tup [wireList (List.ofFn (root s)),keys] :: tail)

def CCZAcceptedNodeRoster.wire {width ambient base : ℕ} {roster : List Str}
    (R : CCZAcceptedNodeRoster width ambient roster base) (p : CCZNodeAuxPacket) (j : Fin width) : Fin ambient :=
  let s := cczPreparedAuxPacketEquiv p
  R.root s (finProdFinEquiv (s.packet,j))

private def wireWords {n ambient : ℕ} (f : Fin n → Fin ambient) : List Str :=
  List.ofFn fun j => unary (f j).val

private theorem wireList_words {n ambient : ℕ} (f : Fin n → Fin ambient) :
    wireList (List.ofFn f) = tup (wireWords f) := by
  simp only [wireList,wireWords,List.map_ofFn,Function.comp_def]

private theorem wireWords_packet {w blocks ambient : ℕ} (f : Fin (blocks*w) → Fin ambient) (p : Fin blocks) :
    (wireWords f |>.drop (p.val*w) |>.take w) = wireWords (fun j : Fin w => f (finProdFinEquiv (p,j))) := by
  have hFit : p.val*w+w ≤ blocks*w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w p.isLt
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn,wireWords]
    omega
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop]
    simp only [wireWords,List.getElem_ofFn]
    apply congrArg (fun j => unary (f j).val)
    apply Fin.ext
    change p.val*w+i = i+w*p.val
    ac_rfl

/-- Physical packet choice controlled by one original public member
selector. For a static operand both alternatives are the same packet. -/
structure CCZPacketChoice where
  selector : Fin 14 × Fin 3
  ifFalse : CCZNodeAuxPacket
  ifTrue : CCZNodeAuxPacket

def CCZPacketChoice.fixed (p : CCZNodeAuxPacket) : CCZPacketChoice := ⟨(0,0),p,p⟩

def CCZPacketChoice.selected (c : CCZPacketChoice) (member : Fin 14 → Fin 3 → Bool) : CCZNodeAuxPacket :=
  if member c.selector.1 c.selector.2 then c.ifTrue else c.ifFalse

private def addressCode (p : CCZNodeAuxPacket) : Str :=
  let s := cczPreparedAuxPacketEquiv p
  tup [unary s.job.val,unary s.packet.val]

private def CCZPacketChoice.code (c : CCZPacketChoice) : Str :=
  tup [unary (finProdFinEquiv c.selector).val,tup [addressCode c.ifFalse,addressCode c.ifTrue]]

/-- The public member word in the literal injection/controlled-call
order, one unary Boolean field per call. -/
def cczPublicMemberWord (m : Fin 14 → Fin 3 → Bool) : Str :=
  tup (List.ofFn fun i : Fin 42 =>
    let j := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm i
    unary (m j.1 j.2).toNat)

private theorem constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have h : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact h ▸ StringTransducers.rewriteBits_polytime ..

/-- Serialize exactly the packet rows described by the fixed native
instruction roles and the current public selector bits. The original
accepted preparation roster is the only address source. -/
theorem cczRosterPacketRows_polytime {roles : ℕ} (plan : Fin roles → CCZPacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient base : ℕ} {roster : List Str}
        (R : CCZAcceptedNodeRoster width ambient roster base) (member : Fin 14 → Fin 3 → Bool),
        f (tup [unary base,unary width,cczPublicMemberWord member,tup roster]) =
          tup (List.ofFn (fun i => wireList (List.ofFn (R.wire ((plan i).selected member))))) := by
  obtain ⟨packet,hPacket,hp⟩ := cczRosterPacketLookup_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let table := List.ofFn fun i => (plan i).code
  let pc (i : Fin 4) := field i ∘ pair 0
  have hPC (i : Fin 4) : PolyTimeComputable (pc i) := (hField i).comp (hPair 0)
  let desc (w : Str) := lookup (tup [pair 1 w,tup table])
  have hDesc : PolyTimeComputable desc := hLookup.comp ((hPair 1).tup2 (constant_polytime _))
  let bit (w : Str) := lookup (tup [pair 0 (desc w),pc 2 w])
  have hBit : PolyTimeComputable bit := hLookup.comp (((hPair 0).comp hDesc).tup2 (hPC 2))
  let addr (w : Str) := lookup (tup [bit w,pair 1 (desc w)])
  have hAddr : PolyTimeComputable addr := hLookup.comp (hBit.tup2 ((hPair 1).comp hDesc))
  let args (w : Str) := tup [pc 0 w,pair 0 (addr w),pair 1 (addr w),pc 1 w,pc 3 w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [pc 0,pair 0 ∘ addr,pair 1 ∘ addr,pc 1,pc 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hPC 0
    · exact (hPair 0).comp hAddr
    · exact (hPair 1).comp hAddr
    · exact hPC 1
    · exact hPC 3
  let emit := selfDelim ∘ packet ∘ args
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hPacket.comp hArgs)
  obtain ⟨loop,hLoop,hL⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let copy := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hCopy : PolyTimeComputable copy := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [copy w,unary roles]),hLoop.comp (hCopy.tup2 (constant_polytime _)),?_⟩
  intro width ambient base roster R member
  let fields : Fin 4 → Str := ![unary base,unary width,cczPublicMemberWord member,tup roster]
  let W := tup (List.ofFn fields)
  have hCopyAt : copy W = W := by simp [copy,StringTransducers.rewriteBits]
  change loop (tup [copy W,unary roles]) = _
  rw [hCopyAt,hL,← TicketRows.finRange_values,List.flatMap_map]
  have hOne (i : Fin roles) : emit (tup [W,unary i.val]) =
      selfDelim (wireList (List.ofFn (R.wire ((plan i).selected member)))) := by
    let w := tup [W,unary i.val]
    let C := plan i
    let p := C.selected member
    let s := cczPreparedAuxPacketEquiv p
    let k := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) C.selector
    let b := member C.selector.1 C.selector.2
    have hPCAt (j : Fin 4) : pc j w = fields j := by
      change field j (pair 0 w) = _
      rw [show pair 0 w = W from hP 0 ![W,unary i.val]]
      exact hF j fields
    have hDescAt : desc w = C.code := by
      change lookup (tup [pair 1 w,tup table]) = _
      rw [show pair 1 w = unary i.val from hP 1 ![W,unary i.val],hl _ _ (by simpa only [table,List.length_ofFn] using i.isLt)]
      exact List.getElem_ofFn _
    have hIndex : pair 0 (desc w) = unary k.val := by
      rw [hDescAt]
      exact hP 0 ![unary k.val,tup [addressCode C.ifFalse,addressCode C.ifTrue]]
    have hChoices : pair 1 (desc w) = tup [addressCode C.ifFalse,addressCode C.ifTrue] := by
      rw [hDescAt]
      exact hP 1 ![unary k.val,tup [addressCode C.ifFalse,addressCode C.ifTrue]]
    have hBitAt : bit w = unary b.toNat := by
      change lookup (tup [pair 0 (desc w),pc 2 w]) = _
      rw [hIndex,hPCAt]
      let bank := List.ofFn fun i : Fin 42 =>
        let j := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm i
        unary (member j.1 j.2).toNat
      change lookup (tup [unary k.val,tup bank]) = _
      rw [hl _ _ (by simpa only [bank,List.length_ofFn] using k.isLt),List.getElem_ofFn,Equiv.symm_apply_apply]
    have hAddress : addr w = addressCode p := by
      change lookup (tup [bit w,pair 1 (desc w)]) = _
      have hb : b.toNat < [addressCode C.ifFalse,addressCode C.ifTrue].length := by
        simp only [List.length_cons,List.length_nil]
        cases b <;> decide
      rw [hBitAt,hChoices,hl _ _ hb]
      change ([addressCode C.ifFalse,addressCode C.ifTrue])[b.toNat]'hb = addressCode (if b then C.ifTrue else C.ifFalse)
      have hPick (t : Bool) (h : t.toNat < [addressCode C.ifFalse,addressCode C.ifTrue].length) :
          ([addressCode C.ifFalse,addressCode C.ifTrue])[t.toNat]'h = addressCode (if t then C.ifTrue else C.ifFalse) := by
        cases t <;> rfl
      exact hPick b hb
    have hArg : args w = tup [unary base,unary s.job.val,unary s.packet.val,unary width,tup roster] := by
      change tup [pc 0 w,pair 0 (addr w),pair 1 (addr w),pc 1 w,pc 3 w] = _
      rw [hPCAt,hAddress,hPCAt,hPCAt,
        show pair 0 (addressCode p) = unary s.job.val from hP 0 ![unary s.job.val,unary s.packet.val],
        show pair 1 (addressCode p) = unary s.packet.val from hP 1 ![unary s.job.val,unary s.packet.val]]
      rfl
    obtain ⟨hj,keys,tail,hRecord⟩ := R.record s
    rw [wireList_words] at hRecord
    have hFit : s.packet.val*width+width ≤ (wireWords (R.root s)).length := by
      rw [wireWords,List.length_ofFn,← Nat.succ_mul]
      exact Nat.mul_le_mul_right width s.packet.isLt
    change selfDelim (packet (args w)) = _
    rw [hArg,hp roster (wireWords (R.root s)) keys tail base s.job.val s.packet.val width hj hRecord hFit,
      wireWords_packet,wireList_words]
    rfl
  change (List.finRange roles).flatMap (fun i => emit (tup [W,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hOne i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

end QSampVerif.TriorthogonalCCZ
