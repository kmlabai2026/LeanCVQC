import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuxiliary
import Theorems.Lem_QSampVerif_CCZNativeUseRosterProgram

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation TriorthogonalCCZ

namespace TargetCCZAuxPacket

/-- One invocation of the native injection catalogue uses coordinate zero.
Its fresh arguments are supplied by the target instruction's roster. -/
def toUseAddress : TargetCCZAuxPacket → CCZNodeAuxPacket
  | .hadamard g e => CCZNodeAuxPacket.useH 0 g e
  | .gadget g e => CCZNodeAuxPacket.gadget 0 g e
  | .lower g r => CCZNodeAuxPacket.lower 0 g r

/-- Interpret the native injection's relative calls in the target roster. -/
def fromUseAddress : CCZNodeAuxPacket → TargetCCZAuxPacket
  | .inr (.inr (.inr (.inl (g,e)))) => .hadamard ⟨g.val%4,Nat.mod_lt _ (by decide)⟩ e
  | .inr (.inr (.inr (.inr (.inl (_,g,e))))) => .gadget g e
  | .inr (.inr (.inr (.inr (.inr (_,g,r))))) => .lower g r
  | _ => .lower 0 0

theorem fromUseAddress_toUseAddress (p : TargetCCZAuxPacket) : fromUseAddress p.toUseAddress = p := by
  cases p with
  | gadget g e => rfl
  | lower g r => rfl
  | hadamard g e =>
    change TargetCCZAuxPacket.hadamard ⟨(CCZNodeAuxPacket.hadamardRoster (.inl (0,g))).val%4,_⟩ e =
      TargetCCZAuxPacket.hadamard g e
    congr 1
    apply Fin.ext
    change (CCZNodeAuxPacket.hadamardRoster (.inl (0,g))).val%4 = g.val
    simp only [CCZNodeAuxPacket.hadamardRoster_use,Fin.val_zero,Nat.mul_zero,Nat.zero_add,Nat.mod_eq_of_lt g.isLt]

end TargetCCZAuxPacket

/-- The records and terminal replay keys of the original target CCZ
auxiliary jobs at the literal absolute instruction offset. -/
structure TargetCCZAuxiliaryBank (v base height : ℕ) (roster : List Str) where
  wires : TargetCCZAuxPacket → List Str
  rootDigits : TargetCCZAuxPacket → List Str
  tail : TargetCCZAuxPacket → List (Str × List Str)
  jobFits (p : TargetCCZAuxPacket) : base+p.jobOffset < roster.length
  original (p : TargetCCZAuxPacket) : roster[base+p.jobOffset]'(jobFits p) =
    distillationKeyRecords ((tup (wires p),rootDigits p) :: tail p)
  wireFits (p : TargetCCZAuxPacket) : p.row.val*(3*7^v)+(3*7^v) ≤ (wires p).length
  bankFits (p : TargetCCZAuxPacket) : 4^height ≤ ((tup (wires p),rootDigits p) :: tail p).length
  rowFits (p : TargetCCZAuxPacket) : ∀ leaf ∈ (tup (wires p),rootDigits p) :: tail p, p.kind.resourceRows v ≤ leaf.2.length
  digitFits (p : TargetCCZAuxPacket) : ∀ leaf ∈ (tup (wires p),rootDigits p) :: tail p, ∀ w ∈ leaf.2, w.length ≤ 2

noncomputable def TargetCCZAuxiliaryBank.packet {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (p : TargetCCZAuxPacket) : Str :=
  tup [tup (((R.wires p).drop (p.row.val*(3*7^v))).take (3*7^v)),nativePacketKey
    (nativePreparedPacketKeys p.kind v ((tup (R.wires p),R.rootDigits p) :: R.tail p) 0 height p.row)]

/-- The selected packet read by one native role. Incoming roles contain
the actual retained magic triple followed by the three live target records. -/
noncomputable def targetCCZUsePacketRecord {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (member : Fin 3 → Bool) (incoming : Fin 6 → Str) :
    CCZUsePacketChoice → Str
  | .inl r => incoming r
  | .inr q => R.packet (TargetCCZAuxPacket.fromUseAddress (q.selected fun _ => member))

private theorem targetCCZOneReadPacket_polytime (p : CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str),
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]) =
          targetCCZUsePacketRecord R member incoming p := by
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  cases p with
  | inl r =>
    obtain ⟨get,hGet,hg⟩ := tupField_polytime r
    refine ⟨get ∘ field 2,hGet.comp (hField 2),?_⟩
    intro v base height roster R member incoming
    change get (field 2 (tup [_,_,tup (List.ofFn incoming)])) = incoming r
    exact (congrArg get (hF 2 ![tup [unary (3*7^v),unary (4^height),unary base,tup roster],
      tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)])).trans (hg incoming)
  | inr q =>
    let choose (b : Bool) := TargetCCZAuxPacket.fromUseAddress (if b then q.ifTrue else q.ifFalse)
    choose get hGet hg using (fun b => targetCCZAuxPreparedPacket_polytime (choose b))
    obtain ⟨bit,hBit,hb⟩ := tupField_polytime q.selector.2
    obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
    let chooseBit := bit ∘ field 1
    let choices (w : Str) := tup [get false (field 0 w),get true (field 0 w)]
    refine ⟨fun w => lookup (tup [chooseBit w,choices w]),hLookup.comp
      ((hBit.comp (hField 1)).tup2 (((hGet false).comp (hField 0)).tup2 ((hGet true).comp (hField 0)))),?_⟩
    intro v base height roster R member incoming
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let bits (g : Fin 3) := unary (member g).toNat
    let fields : Fin 3 → Str := ![header,tup (List.ofFn bits),tup (List.ofFn incoming)]
    let w := tup (List.ofFn fields)
    have hHead : field 0 w = header := hF 0 fields
    have hChosen : chooseBit w = unary (member q.selector.2).toNat :=
      (congrArg bit (hF 1 fields)).trans (hb bits)
    have hGet' (b : Bool) : get b header = R.packet (choose b) := by
      let p := choose b
      exact hg b v roster (R.wires p) (R.rootDigits p) (R.tail p) base height (R.jobFits p)
        (R.original p) (R.wireFits p) (R.bankFits p) (R.rowFits p) (R.digitFits p)
    change lookup (tup [chooseBit w,tup [get false (field 0 w),get true (field 0 w)]]) = _
    rw [hChosen,hHead,hGet',hGet']
    have hSplit : targetCCZUsePacketRecord R member incoming (.inr q) = R.packet (choose (member q.selector.2)) := rfl
    rw [hSplit]
    cases member q.selector.2 with
    | false =>
      change lookup (tup [unary 0,tup [R.packet (choose false),R.packet (choose true)]]) = _
      rw [hl _ 0 (by simp)]
      rfl
    | true =>
      change lookup (tup [unary 1,tup [R.packet (choose false),R.packet (choose true)]]) = _
      rw [hl _ 1 (by simp)]
      rfl

/-- Read the original address and initial key of every packet needed by
any ordered native target-injection role list. -/
theorem targetCCZReadPacketsFromRoles_polytime {roles : ℕ} (plan : Fin roles → CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str),
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]) =
          tup (List.ofFn fun r => targetCCZUsePacketRecord R member incoming (plan r)) := by
  choose get hGet hg using (fun r => targetCCZOneReadPacket_polytime (plan r))
  refine ⟨fun w => tup ((List.ofFn get).map fun f => f w),tuple_polytime (List.ofFn get) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hGet r
  intro v base height roster R member incoming
  simp only [List.map_ofFn,Function.comp_def,fun r => hg r R member incoming]

/-- The ten target CCZ read stages use the same native instructions as
one injection inside a Section 10 block, with their own roster records. -/
theorem targetCCZReadPackets_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str),
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]) =
          tup (List.ofFn fun r => targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s r)) :=
  targetCCZReadPacketsFromRoles_polytime (cczUseReadRole split tracks 0 s)

/-- The actual read catalogue selects only incoming packets and fresh
arguments of this same injection. Mapping those relative addresses to
the target roster preserves each original native role. -/
theorem targetCCZReadRole_roundtrip (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    let p := resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s r)
    Sum.map id (TargetCCZAuxPacket.toUseAddress ∘ TargetCCZAuxPacket.fromUseAddress) p = p := by
  refine cczUseReadRole_cases split tracks (fun _ => member) 0
    (fun p => Sum.map id (TargetCCZAuxPacket.toUseAddress ∘ TargetCCZAuxPacket.fromUseAddress) p = p)
    ?_ ?_ ?_ ?_ s r
  · intro r
    rfl
  · intro g e
    exact congrArg Sum.inr (congrArg TargetCCZAuxPacket.toUseAddress
      (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g e)))
  · intro g e
    rfl
  · intro g r
    rfl

/-- Physical addresses for the actual target injection are resolved in
the literal read order. No auxiliary outside this instruction can be
selected by these role maps. -/
def targetCCZReadAddress (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10) : Fin (cczUseReadRoleCount s) ↪ (Fin 6 ⊕ TargetCCZAuxPacket) where
  toFun r := Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s r))
  inj' := by
    intro x y h
    apply cczUseReadRole_injective split tracks (fun _ => member) 0 s
    have he := congrArg (Sum.map (@id (Fin 6)) TargetCCZAuxPacket.toUseAddress) h
    change Sum.map id TargetCCZAuxPacket.toUseAddress
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s x))) =
      Sum.map id TargetCCZAuxPacket.toUseAddress
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s y))) at he
    rw [Sum.map_map,Sum.map_map,Function.id_comp,
      targetCCZReadRole_roundtrip split tracks member s x,targetCCZReadRole_roundtrip split tracks member s y] at he
    exact he

def targetCCZReadPlacement {width ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10)
    (placement : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin width ↪ Fin ambient) :
    Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient :=
  ((targetCCZReadAddress split tracks member s).prodMap (Function.Embedding.refl _)).trans placement

end QSampVerif
