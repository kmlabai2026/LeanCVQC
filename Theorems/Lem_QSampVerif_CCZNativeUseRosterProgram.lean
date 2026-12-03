import Theorems.Lem_QSampVerif_CCZNativeUsePacketRows
import Theorems.Lem_QSampVerif_NativeAuthenticatedGateProgram

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval CCZInjection

/-- Interpret a measured or prelude role on the current child's six
input packets and the original accepted auxiliary packet roster. -/
def cczUsePacketWire {width ambient base : ℕ} {roster : List Str}
    (R : CCZAcceptedNodeRoster width ambient roster base) (member : Fin 14 → Fin 3 → Bool)
    (incoming : Fin 6 × Fin width → Fin ambient) (p : CCZUsePacketChoice) (j : Fin width) : Fin ambient :=
  match p with
  | .inl i => incoming (i,j)
  | .inr a => R.wire (a.selected member) j

private def auxOrDefault : CCZUsePacketChoice → CCZPacketChoice
  | .inl _ => CCZPacketChoice.fixed (CCZNodeAuxPacket.useH 0 0 0)
  | .inr p => p

/-- Compile any fixed list of input, fresh, and member-selected packet
addresses from the same original accepted injection roster. -/
theorem cczUsePacketChoicesRows_polytime {roles : ℕ} (plan : Fin roles → CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (member : Fin 14 → Fin 3 → Bool)
      (incoming : Fin 6 × Fin width → Fin ambient),
      f (tup [tup [unary base,unary width,cczPublicMemberWord member,tup roster],
        tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => incoming (r,j)))]) =
        tup (List.ofFn fun r : Fin roles => wireList (List.ofFn fun j =>
          cczUsePacketWire R member incoming (plan r) j)) := by
  obtain ⟨aux,hAux,ha⟩ := cczRosterPacketRows_polytime (auxOrDefault ∘ plan)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose src hSrc hS using (fun j : Fin 6 => tupField_polytime j)
  choose res hRes hR using (fun j : Fin roles => tupField_polytime j)
  let select (r : Fin roles) : Str → Str :=
    match plan r with
    | .inl j => src j ∘ field 1
    | .inr _ => res r ∘ aux ∘ field 0
  have hSelect (r : Fin roles) : PolyTimeComputable (select r) := by
    unfold select
    cases plan r with
    | inl j => exact (hSrc j).comp (hField 1)
    | inr p => exact (hRes r).comp (hAux.comp (hField 0))
  let f (w : Str) := tup ((List.ofFn select).map fun g => g w)
  have hf : PolyTimeComputable f := UnaryTupleArithmetic.tuple_polytime (List.ofFn select) (fun g hg => by
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hg
    exact hSelect r)
  refine ⟨f,hf,?_⟩
  intro width ambient base roster R member incoming
  let a := tup [unary base,unary width,cczPublicMemberWord member,tup roster]
  let b (r : Fin 6) := wireList (List.ofFn (fun j => incoming (r,j)))
  let w := tup [a,tup (List.ofFn b)]
  let c (r : Fin roles) := wireList (List.ofFn (R.wire ((auxOrDefault (plan r)).selected member)))
  have hAuxAt : aux (field 0 w) = tup (List.ofFn c) := by
    rw [show field 0 w = a from hF 0 ![a,tup (List.ofFn b)]]
    exact ha R member
  have hSrcAt : field 1 w = tup (List.ofFn b) := hF 1 ![a,tup (List.ofFn b)]
  have hAt (r : Fin roles) : select r w =
      wireList (List.ofFn (fun j => cczUsePacketWire R member incoming (plan r) j)) := by
    unfold select
    cases hp : plan r with
    | inl j =>
      change src j (field 1 w) = b j
      rw [hSrcAt]
      exact hS j b
    | inr p =>
      change res r (aux (field 0 w)) = wireList (List.ofFn (R.wire (p.selected member)))
      rw [hAuxAt,hR]
      unfold c
      rw [hp]
      rfl
  change f w = _
  unfold f
  rw [List.map_ofFn]
  apply congrArg tup
  apply congrArg List.ofFn
  exact funext hAt

/-- Compile the read and prelude rows of one original injection group. -/
theorem cczUseReadRosterRows_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (member : Fin 14 → Fin 3 → Bool)
      (incoming : Fin 6 × Fin width → Fin ambient),
      f (tup [tup [unary base,unary width,cczPublicMemberWord member,tup roster],
        tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => incoming (r,j)))]) =
        tup (List.ofFn fun r : Fin (cczUseReadRoleCount s) => wireList (List.ofFn fun j =>
          cczUsePacketWire R member incoming (cczUseReadRole split tracks i s r) j)) :=
  cczUsePacketChoicesRows_polytime (cczUseReadRole split tracks i s)

private def usePhaseCases {P : Fin 10 → Type} (z₀ : P 0) (z₁ : P 1) (z₂ : P 2) (z₃ : P 3) (z₄ : P 4)
    (z₅ : P 5) (z₆ : P 6) (z₇ : P 7) (z₈ : P 8) (z₉ : P 9) (i : Fin 10) : P i := by
  refine Fin.cases z₀ (fun a => ?_) i
  refine Fin.cases z₁ (fun a => ?_) a
  refine Fin.cases z₂ (fun a => ?_) a
  refine Fin.cases z₃ (fun a => ?_) a
  refine Fin.cases z₄ (fun a => ?_) a
  refine Fin.cases z₅ (fun a => ?_) a
  refine Fin.cases z₆ (fun a => ?_) a
  refine Fin.cases z₇ (fun a => ?_) a
  refine Fin.cases z₈ (fun a => ?_) a
  exact Fin.cases z₉ (fun a => a.elim0) a

def cczUseReadGateWord (s : Fin 10) : List (PacketGate (cczUseReadRoleCount s)) :=
  usePhaseCases (P := fun t => List (PacketGate (cczUseReadRoleCount t)))
    ([.cnot (useAddressPair (2 : Fin 6) 3 (by decide)),.cnot (useAddressPair (4 : Fin 6) 5 (by decide)),
      .cnot (useAddressPair (0 : Fin 6) 1 (by decide)),.hadamard (0 : Fin 6)] : List (PacketGate 6))
    ([.cnot (useAddressPair (0 : Fin 2) 1 (by decide)),.hadamard (0 : Fin 2)] : List (PacketGate 2))
    (nativeBellReadGateWord 1) (nativeBellReadGateWord 8) (nativeBellReadGateWord 1) []
    (nativeBellReadGateWord 8) [] (nativeBellReadGateWord 8) (nativeBellReadGateWord 1) s

def cczUseReadWord (s : Fin 10) : List (Fin (cczUseReadRoleCount s)) :=
  usePhaseCases (P := fun t => List (Fin (cczUseReadRoleCount t)))
    ([(0 : Fin 6),1] : List (Fin 6)) [(0 : Fin 2)] (List.finRange 2) (List.finRange 16)
    (List.finRange 2) [(0 : Fin 1)] (List.finRange 16) [(0 : Fin 1)] (List.finRange 16) (List.finRange 2) s

/-- Emit the public padded command for this literal read group. The
first two groups include the required physical CNOT prelude. -/
theorem cczUseReadProgram_polytime (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {width ambient : ℕ} (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) (gates reports : ℕ),
      (cczUseReadGateWord s).length*width ≤ gates → (cczUseReadWord s).length*width ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary width]) =
        NativeProgramEncoding.evalProgram ambient gates reports
          (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl :=
  packetCliffordProgramFromRows_polytime (cczUseReadGateWord s) (cczUseReadWord s)

end QSampVerif.TriorthogonalCCZ
