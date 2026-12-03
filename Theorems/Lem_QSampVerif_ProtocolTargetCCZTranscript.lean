import Theorems.Lem_QSampVerif_ProtocolTargetCCZKeySeed
import Theorems.Lem_QSampVerif_ProtocolCCZChronologicalReplay
import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule
import Theorems.Lem_QSampVerif_VerifierReplayAt

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode

private theorem const_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Construct the literal, clipped records for a target CCZ replay,
including the physical incoming key seed. -/
theorem targetCCZTranscriptRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
      (i : Fin (compiledTargetWord lam C).length) (horizon : Fin 11) (context : Str)
      (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6),
      let x := commonInput lam C
      let first := prefixStart+targetReadGateStart lam C i.val
      let initState := (targetCCZInitialKeyState place keys).verifierState
      let space := nativeCCZReplayCapacity ambient 1 (3*7^v)
      f (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
        tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart]) =
        tup (verifierReplayTranscript first horizon.val (cczReplaySeedState space initState)
          (cczReplayContext space false context) (V.msgBound x) tr) := by
  obtain ⟨records,hRecords,hRecordsAt⟩ := verifierReplayTranscriptAt_polytime
  obtain ⟨gateStart,hGateStart,hg⟩ := targetReadGateStart_polytime
  obtain ⟨capacity,hCapacity,hCap⟩ := nativeCCZReplayCapacity_polytime
  obtain ⟨init,hInit,hi⟩ := targetCCZInitialKeyState_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let publicInput := common ∘ field 0
  have hPublicInput : PolyTimeComputable publicInput := hCommon.comp (hField 0)
  let startAt (w : Str) := field 7 w ++ gateStart (tup [publicInput w,field 1 w])
  have hStartAt : PolyTimeComputable startAt := (hField 7).append (hGateStart.comp (hPublicInput.tup2 (hField 1)))
  let capFS := [field 3,(fun _ : Str => unary 1),field 4]
  let cap (w : Str) := capacity (tup (capFS.map fun f => f w))
  have hCapPPT : PolyTimeComputable cap := by
    apply hCapacity.comp
    apply tuple_polytime capFS
    intro f hf
    simp only [capFS,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact const_polytime _
  let initial (w : Str) := init (tup [field 3 w,field 5 w])
  have hInitial : PolyTimeComputable initial := hInit.comp ((hField 3).tup2 (hField 5))
  let seedCtx (w : Str) := tup [unary 1,initial w,cap w]
  have hSeedCtx : PolyTimeComputable seedCtx := by
    apply tuple_polytime [(fun _ => unary 1),initial,cap]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact const_polytime _
    · exact hInitial
    · exact hCapPPT
  let seed (w : Str) := tup [seedCtx w,unary 0,[]]
  have hSeed : PolyTimeComputable seed := by
    apply tuple_polytime [seedCtx,(fun _ => unary 0),(fun _ => [])]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hSeedCtx | exact const_polytime _
  let active (w : Str) := tup [unary 0,field 6 w,cap w]
  have hActive : PolyTimeComputable active := by
    apply tuple_polytime [(fun _ => unary 0),field 6,cap]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact const_polytime _
    · exact hField _
    · exact hCapPPT
  let reqFields := [field 0,startAt,field 2,seed,active]
  let req (w : Str) := tup (reqFields.map fun f => f w)
  have hReq : PolyTimeComputable req := by
    apply tuple_polytime reqFields
    intro f hf
    simp only [reqFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hStartAt | exact hSeed | exact hActive
  refine ⟨records ∘ req,hRecords.comp hReq,?_⟩
  intro v ambient V lam C tape tr prefixStart i horizon context place keys x first initState space
  let width := 3*7^v
  let view := V.view x tape tr
  let incoming := tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r))
  let a : Fin 8 → Str := ![view,unary i.val,unary horizon.val,unary ambient,unary width,incoming,context,unary prefixStart]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  let clipped := tup (tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)])
  have hPublic : publicInput w = x := (congrArg common (hA 0)).trans (hc ![x,tape,clipped])
  have hAt : startAt w = unary first := by
    change field 7 w ++ gateStart (tup [publicInput w,field 1 w]) = _
    rw [hPublic,show field 1 w = unary i.val from hA 1,
      show field 7 w = unary prefixStart from hA 7,
      show gateStart (tup [x,unary i.val]) = unary (targetReadGateStart lam C i.val) from hg lam C _ i.isLt.le]
    exact (List.replicate_add _ _ true).symm
  have hSpace : cap w = unary space := by
    change capacity (tup [field 3 w,unary 1,field 4 w]) = _
    rw [hA,hA]
    exact hCap ambient 1 width
  have hInitState : initial w = initState.code := by
    change init (tup [field 3 w,field 5 w]) = _
    rw [hA,hA]
    exact hi place keys
  have hSeed' : seed w = cczReplaySeedState space initState := by
    change tup [tup [unary 1,initial w,cap w],unary 0,[]] = _
    rw [hInitState,hSpace]
    rfl
  have hActive' : active w = cczReplayContext space false context := by
    change tup [unary 0,field 6 w,cap w] = _
    rw [hA 6,hSpace]
    rfl
  change records (tup [field 0 w,startAt w,field 2 w,seed w,active w]) = _
  rw [show field 0 w = view from hA 0,hAt,show field 2 w = unary horizon.val from hA 2,hSeed',hActive',
    hRecordsAt V x tape tr first horizon.val (cczReplaySeedState space initState) (cczReplayContext space false context)]

/-- Replay the completed cuts of the literal target CCZ invocation from
its seeded physical pad store. The same machine serves the command at a
partial cut and the feedback after all ten native reads. -/
theorem targetCCZTranscriptReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
        (i : Fin (compiledTargetWord lam C).length) (horizon : Fin 11) (context : Str)
        (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6)
        (valid : NativeCCZVerifierState → Prop)
        (advance : ℕ → Str → NativeCCZVerifierState → Option NativeCCZVerifierState),
        let initial := (targetCCZInitialKeyState place keys).verifierState
        valid initial →
        (∀ r raw s, s.Fits ambient 1 (3*7^v) → valid s →
          ∀ s' ∈ advance r raw s, s'.Fits ambient 1 (3*7^v) ∧ valid s') →
        (∀ r raw s, s.Fits ambient 1 (3*7^v) → valid s →
          machine (tup [verifierReplayRecord context r raw,s.code]) = encOpt ((advance r raw s).map NativeCCZVerifierState.code)) →
        let x := commonInput lam C
        let start := prefixStart+targetReadGateStart lam C i.val
        let completed := List.range (min (tr.length-start) horizon.val)
        let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
        let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some initial)
        f (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
          tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart]) =
          encOpt (state.map NativeCCZVerifierState.code) := by
  obtain ⟨replay,hReplay,hr⟩ := nativeCCZSeededChronologicalReplay_polytime hMachine
  obtain ⟨records,hRecords,hRecordsAt⟩ := targetCCZTranscriptRecords_polytime
  refine ⟨replay ∘ records,hReplay.comp hRecords,?_⟩
  intro v ambient V lam C tape tr prefixStart i horizon context place keys valid advance initState hValid hFit hMachineAt x first completed raw state
  change replay (records (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
    tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart])) = _
  rw [hRecordsAt V lam C tape tr prefixStart i horizon context place keys]
  exact hr valid initState (targetCCZInitialKeyState_fits place keys) hValid hFit hMachineAt first horizon.val (V.msgBound x) tr

/-- Keep the actual Pauli masks in the semantic trajectory throughout
replay. The verifier runs the same serialized TM2 computation. -/
theorem targetCCZTypedTranscriptReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
        (i : Fin (compiledTargetWord lam C).length) (horizon : Fin 11) (context : Str)
        (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6)
        (valid : NativeCCZKeyState v → Prop)
        (advance : ℕ → Str → NativeCCZKeyState v → Option (NativeCCZKeyState v)),
        let initial := targetCCZInitialKeyState place keys
        valid initial →
        (∀ r raw s, s.verifierState.Fits ambient 1 (3*7^v) → valid s →
          ∀ s' ∈ advance r raw s, s'.verifierState.Fits ambient 1 (3*7^v) ∧ valid s') →
        (∀ r raw s, s.verifierState.Fits ambient 1 (3*7^v) → valid s →
          machine (tup [verifierReplayRecord context r raw,s.verifierState.code]) =
            encOpt ((advance r raw s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))) →
        let x := commonInput lam C
        let start := prefixStart+targetReadGateStart lam C i.val
        let completed := List.range (min (tr.length-start) horizon.val)
        let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
        let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some initial)
        f (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
          tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart]) =
          encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨replay,hReplay,hr⟩ := nativeCCZSeededMappedChronologicalReplay_polytime hMachine
  obtain ⟨records,hRecords,hRecordsAt⟩ := targetCCZTranscriptRecords_polytime
  refine ⟨replay ∘ records,hReplay.comp hRecords,?_⟩
  intro v ambient V lam C tape tr prefixStart i horizon context place keys valid advance initState hValid hFit hMachineAt x first completed raw state
  change replay (records (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
    tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart])) = _
  rw [hRecordsAt V lam C tape tr prefixStart i horizon context place keys]
  exact hr NativeCCZKeyState.verifierState valid initState (targetCCZInitialKeyState_fits place keys)
    hValid hFit hMachineAt first horizon.val (V.msgBound x) tr

end QSampVerif
