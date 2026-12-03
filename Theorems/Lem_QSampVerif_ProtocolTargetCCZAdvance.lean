import Theorems.Lem_QSampVerif_ProtocolTargetCCZCompletion
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLivePackets
import Theorems.Lem_QSampVerif_ProtocolTargetCCZTypedReplay

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

private theorem targetCCZSurvivor_roundtrip (member : Fin 3 → Bool) (r : Fin 3) :
    (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r)).toUseAddress =
      CCZNodeAuxPacket.useOutput member 0 r := by
  have hPath (p : TargetCCZAuxPacket) : (TargetCCZAuxPacket.fromUseAddress p.toUseAddress).toUseAddress = p.toUseAddress :=
    congrArg TargetCCZAuxPacket.toUseAddress (TargetCCZAuxPacket.fromUseAddress_toUseAddress p)
  fin_cases r
  · exact hPath (.gadget 1 ((member 1,false,false,0),1))
  · exact hPath (.gadget 2 ((member 2,false,false,0),1))
  · exact hPath (.hadamard 3 1)

/-- A target CCZ retains the output endpoints of the literal native use
word and maps them back to the three original operand slots. -/
def targetCCZSurvivorAddress (member : Fin 3 → Bool) : Fin 3 ↪ (Fin 6 ⊕ TargetCCZAuxPacket) where
  toFun r := .inr (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r))
  inj' := by
    intro r s h
    have he := congrArg TargetCCZAuxPacket.toUseAddress (Sum.inr.inj h)
    rw [targetCCZSurvivor_roundtrip,targetCCZSurvivor_roundtrip] at he
    have hPair := CCZNodeAuxPacket.useOutput_injective (fun _ => member)
      (a₁ := (r,0)) (a₂ := (s,0)) he
    exact congrArg Prod.fst hPair

def targetCCZSurvivorPlacement {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (member : Fin 3 → Bool) :
    Fin 3 × Fin (3*7^v) ↪ Fin ambient :=
  ((targetCCZSurvivorAddress member).prodMap (Function.Embedding.refl _)).trans G.place

/-- Successful completion installs exactly the three final typed pads at
surviving physical endpoints. A failed native read leaves the outer
target replay rejected. -/
theorem targetCCZFinishGate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base height ambient n : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
      (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
      (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (state : Option (NativeCCZKeyState v))
      (operands : Fin 3 → Fin n) (live : List Str) (_hLive : ∀ r, (operands r).val < live.length),
      (∀ s ∈ state, 42 ≤ s.controls.length ∧ (∀ entry ∈ s.controls, entry.length ≤ 2) ∧ s.pads.length = ambient) →
      let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
      let context := tup [header,tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),
        wireList (List.ofFn operands),tup live]
      let finish (s : NativeCCZKeyState v) :=
        let member := s.verifierState.member 0 0
        let place := targetCCZSurvivorPlacement G member
        let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
        tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origin r)) live)
      f (tup [context,encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
        encOpt (state.map finish) := by
  obtain ⟨complete,hComplete,hC⟩ := targetCCZCompleteLivePackets_polytime
  obtain ⟨update,hUpdate,hU⟩ := targetCCZLiveUpdate_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let cell j := field j ∘ pair 0
  have hCell (j : Fin 5) : PolyTimeComputable (cell j) := (hField j).comp (hPair 0)
  let body (w : Str) := complete (tup [cell 0 w,cell 1 w,cell 2 w,pair 1 w])
  have hBody : PolyTimeComputable body := by
    apply hComplete.comp
    apply tuple_polytime [cell 0,cell 1,cell 2,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hCell _ | exact hPair _
  let write (w : Str) := update (tup [cell 3 w,body w,cell 4 w])
  have hWrite : PolyTimeComputable write := by
    apply hUpdate.comp
    apply tuple_polytime [cell 3,body,cell 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hCell _ | exact hBody
  let result (w : Str) := true :: write w
  have hResult : PolyTimeComputable result := (StringTransducers.prepend_polytime [true]).comp hWrite
  obtain ⟨f,hf,h⟩ := nativeVerifierStateBind_polytime hResult
  refine ⟨f,hf,?_⟩
  intro v base height ambient n roster R incoming G fallback state operands live hLive hShapes header context finish
  rw [h]
  cases state with
  | none => rfl
  | some s =>
    obtain ⟨hCount,hDigits,hSize⟩ := hShapes s rfl
    let member := s.verifierState.member 0 0
    let place := targetCCZSurvivorPlacement G member
    let origins (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    let w := tup [context,s.verifierState.code]
    let a : Fin 5 → Str := ![header,tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),
      wireList (List.ofFn operands),tup live]
    have hA (j : Fin 5) : cell j w = a j :=
      (congrArg (field j) (hP 0 ![context,s.verifierState.code])).trans (hF j a)
    have hState : pair 1 w = s.verifierState.code := hP 1 ![context,s.verifierState.code]
    have hPlace (r : Fin 3) : R.packet (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r)) =
        tup [wireList (List.ofFn fun j => place (r,j)),G.initialKey (targetCCZSurvivorAddress member r)] :=
      G.recordAt (targetCCZSurvivorAddress member r)
    have hBody' : body w = tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (s.live place origins r)) := by
      change complete (tup [cell 0 w,cell 1 w,cell 2 w,pair 1 w]) = _
      rw [hA,hA,hA,hState]
      exact hC R incoming fallback s place (G.initialKey ∘ targetCCZSurvivorAddress member) hCount hDigits hSize hPlace
    change true :: update (tup [cell 3 w,body w,cell 4 w]) = _
    rw [hA 3,hBody',hA 4]
    have hAt := hU operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origins r)) live hLive
    exact congrArg (fun payload => true::payload) hAt

end QSampVerif
