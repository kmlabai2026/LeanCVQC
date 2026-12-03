import Theorems.Lem_QSampVerif_ProtocolTargetCCZTypedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetCCZTranscript
import Theorems.Lem_QSampVerif_ProtocolCCZTypedStateValidity

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode

/-- The actual physical incoming placements, in magic-then-data order. -/
def TargetCCZInjectionGeometry.incomingPlace {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) : Fin 6 × Fin (3*7^v) ↪ Fin ambient :=
  ⟨fun r => G.place (.inl r.1,r.2),fun a b h => by
    have he := G.place.injective h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst he))
      (congrArg (fun p : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) => p.2) he)⟩

theorem targetCCZNativeAdvance_valid {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (r : ℕ) (raw : Str) {state next : NativeCCZKeyState v} (hv : state.Valid ambient 1)
    (hn : next ∈ targetCCZNativeAdvance G fallback split tracks π order r raw state) : next.Valid ambient 1 := by
  unfold targetCCZNativeAdvance at hn
  split at hn
  · exact nativeCCZUseAdvance_valid split tracks _ _ π hv raw _ _ _ hn
  · contradiction

/-- Replay every completed clipped reply of a target CCZ with the actual
native authenticated updates. The state returned for the next command
or final output carries exact physical Pauli masks and control cells. -/
theorem targetCCZAuthenticatedReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
        (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
        (keys : RegisterKeys v 6),
        (∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r)) →
        ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
          (i : Fin (compiledTargetWord lam C).length) (horizon : Fin 11),
          let x := commonInput lam C
          let context := targetCCZReplayRequestContext (tup [unary (3*7^v),unary (4^height),unary base,tup roster])
            (tup (List.ofFn incoming)) (tup (List.ofFn fun g => (fallback g).code)) (unary (7^v))
            (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
          let start := prefixStart+targetReadGateStart lam C i.val
          let completed := List.range (min (tr.length-start) horizon.val)
          let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
          let advance := targetCCZNativeAdvance G fallback split tracks π order
          let state := completed.foldl (fun s r => s.bind (advance r (raw r)))
            (some (targetCCZInitialKeyState G.incomingPlace keys))
          f (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),tup (List.ofFn incoming),context,unary prefixStart]) =
            encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨machine,hMachine,hm⟩ := targetCCZTypedReplayMachine_polytime split tracks
  obtain ⟨f,hf,hr⟩ := targetCCZTypedTranscriptReplay_polytime hMachine
  refine ⟨f,hf,?_⟩
  intro v base height ambient roster R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i horizon
    x context start completed raw advance state
  have hInitial : (targetCCZInitialKeyState G.incomingPlace keys).Valid ambient 1 :=
    NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys
  have hKeep (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) (_ : s.verifierState.Fits ambient 1 (3*7^v))
      (hv : s.Valid ambient 1) (s' : NativeCCZKeyState v) (hs' : s' ∈ advance r raw s) :
      s'.verifierState.Fits ambient 1 (3*7^v) ∧ s'.Valid ambient 1 := by
    have hValid := targetCCZNativeAdvance_valid G fallback split tracks π order r raw hv hs'
    exact ⟨NativeCCZKeyState.valid_fits hValid,hValid⟩
  have hReply (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) (_ : s.verifierState.Fits ambient 1 (3*7^v))
      (hv : s.Valid ambient 1) : machine (tup [verifierReplayRecord context r raw,s.verifierState.code]) =
        encOpt ((advance r raw s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) :=
    hm R incoming G fallback π order r raw s (by simp [hv.2.1]) hv.2.2 hv.1
  have hEncoding := hr V lam C tape tr prefixStart i horizon context G.incomingPlace keys (fun s => s.Valid ambient 1)
    advance hInitial hKeep hReply
  simpa only [← hIncoming] using hEncoding

end QSampVerif
