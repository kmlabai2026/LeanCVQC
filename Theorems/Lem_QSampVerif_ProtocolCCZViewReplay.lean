import Theorems.Lem_QSampVerif_ProtocolCCZRunReplay
import Theorems.Lem_QSampVerif_ProtocolCCZViewContext

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode UnaryTupleArithmetic

/-- The verifier can recover the typed native CCZ state from its original
full view, with exactly the original clipping and chronological boundaries. -/
theorem nativeCCZViewReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    {start horizon : Str → ℕ} {viewContext ambientSize : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x)))
    (hHorizon : PolyTimeComputable (fun x => unary (horizon x)))
    (hContext : PolyTimeComputable viewContext) (hAmbient : PolyTimeComputable ambientSize) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (V : ClassicalVerifier)
        (x tape : Str) (tr : List (Str × Str)),
        let view := V.view x tape tr
        horizon x = R.horizon → ambientSize x = unary ambient → viewContext view = R.context →
        let first := start x
        let completed := List.range (min (tr.length-first) R.horizon)
        let raw (i : ℕ) := ((((tr[first+i]?).map Prod.snd).getD []).take (V.msgBound x))
        let stage := completed.foldl (fun s r => s.bind (R.advance split tracks r (raw r)))
          (some (NativeCCZKeyState.initial ambient R.nodes))
        f view = encOpt (stage.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨seed,hSeed,hs⟩ := nativeCCZViewReplaySeed_polytime
  obtain ⟨replay,hReplay,hr⟩ := nativeCCZRunReplay_polytime split tracks
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let manifest (w : Str) := seed (tup [ambientSize (common w),viewContext w])
  have hManifest : PolyTimeComputable manifest := hSeed.comp ((hAmbient.comp hCommon).tup2 hContext)
  let initial := pair 0 ∘ manifest
  let configuration := pair 1 ∘ manifest
  have hInitial : PolyTimeComputable initial := (hPair 0).comp hManifest
  have hConfiguration : PolyTimeComputable configuration := (hPair 1).comp hManifest
  obtain ⟨records,hRecords,hRec⟩ := verifierReplayTranscript_polytime hStart hHorizon hInitial hConfiguration
  refine ⟨replay ∘ records,hReplay.comp hRecords,?_⟩
  intro v depth ambient R V x tape tr view hTotal hSize hCtx first completed raw stage
  let log := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  let room := nativeCCZReplayCapacity ambient R.nodes (3*7^v)
  let q := cczReplaySeed room ambient R.nodes
  let conf := cczReplayContext room false R.context
  have hx : common view = x := hc ![x,tape,log]
  have hManifest' : manifest view = tup [q,conf] := by
    change seed (tup [ambientSize (common view),viewContext view]) = _
    rw [hx,hSize,hCtx]
    exact hs depth v ambient R.jobs R.roster (wireList (List.ofFn (flatTrapPermutation R.π))) (tup (R.orders.map fun b => [b]))
  have hi : initial view = q := (congrArg (pair 0) hManifest').trans (hP 0 ![q,conf])
  have hConf : configuration view = conf := (congrArg (pair 1) hManifest').trans (hP 1 ![q,conf])
  change replay (records view) = _
  rw [hRec V x tape tr,hi,hConf,hTotal]
  exact hr R first (V.msgBound x) tr

end QSampVerif.TriorthogonalCCZ
