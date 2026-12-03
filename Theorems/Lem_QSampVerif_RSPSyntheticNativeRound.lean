import Theorems.Lem_QSampVerif_RSPSyntheticNativeRequest
import Theorems.Lem_QSampVerif_NativeAdaptiveScheduleCompiler
import Theorems.Lem_QSampVerif_VerifierFirstReport

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity Turing NativeMeasurement HonestSourceEval
open NativeTapeTemplate NativeFixedTranscript BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The caller supplies the unary original verifier cap alongside the
synthetic request. One fixed machine clips every adaptive message. -/
theorem clippedCallback_polytime {f : Str → Str} (hF : PolyTimeComputable f) :
    ∃ clipped : Str → Str, PolyTimeComputable clipped ∧
      ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (f request).take cap := by
  obtain ⟨clip,hClip,hAt⟩ := takePrefix_polytime
  choose field hField hf using (fun i : Fin 2 => tupField_polytime i)
  let send (w : Str) := tup [field 0 w,f (field 1 w)]
  refine ⟨clip ∘ send,hClip.comp ((hField 0).tup2 (hF.comp (hField 1))),fun cap request => ?_⟩
  let args : Fin 2 → Str := ![unary cap,request]
  change clip (send (tup (List.ofFn args))) = _
  unfold send
  rw [hf,hf]
  exact hAt cap (f request)

/-- Rewrite mixed classical input cells into a chosen physical tape
embedding, preserving every literal bit. -/
def liftSyntheticTemplate {width tape : ℕ} (place : Fin width ↪ Fin tape) (w : Template width) : Template tape :=
  w.map (Sum.map id place)

theorem instantiate_liftSyntheticTemplate {width tape : ℕ} (place : Fin width ↪ Fin tape) (w : Template width) (a : Qubits tape) :
    instantiate a (liftSyntheticTemplate place w) = instantiate (a ∘ place) w := by
  simp only [instantiate,liftSyntheticTemplate,List.map_map]
  apply List.map_congr_left
  intro z _
  cases z <;> rfl

/-- The relative synthetic controller reads its protected initial row,
the record of measured Bell bits, and only the copied prover replies. -/
noncomputable def syntheticReplayNext (send : Str → Str) (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str)) (cap : ℕ) : Transcript → Str :=
  fun tr => (send (rspProtectedSyntheticReplayRequest x later payload padding cap tr)).take cap

/-- The existing bounded adaptive round compiler can run the synthetic
verifier directly on the original wire layout. Its input only uses
protected labels, Bell bits and earlier replies, through `hRoute`. -/
noncomputable def compileSyntheticPresent {P : Prover} {tape width : ℕ} (D : AdaptiveRawTape P tape)
    {send clipped : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (hClip : ∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap)
    (x later : Str) (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str))
    (msgCap : ℕ) (measured bell : Template tape) (blank : ℕ → Set (Fin tape))
    (i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s) (cap t : ℕ)
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (scratch : Fin (s.inW.length+4) ↪ Fin tape)
    (hSize : s.inW.length ≤ 2*cap) (hOff : ∀ j, scratch j ∉ Set.range L.work)
    (hDstOff : ∀ p, D.dst i s hi p ∉ Set.range L.work)
    (hWork : ∀ p, L.work p ∈ blank i) (hScratch : ∀ p, scratch p ∈ blank i)
    (hReport : ∀ p, D.dst i s hi p ∈ blank i)
    (hFuture : ∀ j > i, ∀ p ∈ blank j, p ∉ Set.range L.work ∧ p ∉ Set.range (D.dst i s hi))
    (hPrior : ∀ j < i, ∀ (step : RoundStep P.n) (hj : P.steps[j]? = some step) p,
      D.dst j step hj p ∉ Set.range L.work)
    (hInitial : ∀ a b : Qubits tape,
      (∀ p, p ∉ Set.range L.work → p ∉ Set.range (D.dst i s hi) → b p = a p) →
      protectedInitialRecord measured bell b = protectedInitialRecord measured bell a)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hRoute : liftSyntheticTemplate L.source w = tuple [literal (unary msgCap),
      rspProtectedSyntheticRequestTemplate x later payload measured padding bell (D.clippedReplyTailTemplate i msgCap)]) :
    D.CompiledRound (syntheticReplayNext send x later payload padding msgCap) (protectedInitialRecord measured bell) blank i (some s) :=
  D.compilePresent M (syntheticReplayNext send x later payload padding msgCap) (protectedInitialRecord measured bell) blank i s hi
    cap t L w scratch hSize hOff hDstOff hWork hScratch hReport hFuture hPrior hInitial hTime hCap (by
      intro a _
      rw [← instantiate_liftSyntheticTemplate L.source w a,hRoute]
      simp only [instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal]
      rw [instantiate_rspProtectedSyntheticReplayRequest D _ i msgCap x later payload padding measured bell a,hClip]
      rfl)

end QSampVerif.HNTest
