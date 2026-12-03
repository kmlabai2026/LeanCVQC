import Theorems.Lem_QSampVerif_NativeAdaptiveRawTape

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open NativePacket (withPacket)
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace AdaptiveRawTape

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- All work cells reserved for future callbacks and report copies are clean. -/
def ready (blank : ℕ → Set (Fin tape)) (i : ℕ) (a : Qubits tape) : Prop :=
  ∀ j, i ≤ j → ∀ v ∈ blank j, a v = false

/-- A checked native response for one original optional prover step. -/
structure CompiledRound (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (i : ℕ) (step : Option (RoundStep P.n)) where
  circuit : Layered (P.n+tape)
  valid : ∀ l ∈ circuit, LayerOk l
  budget : ℕ
  cost : numInstr circuit ≤ budget
  run : ∀ a, ready blank i a → ∃ write : Outcome step → Qubits tape,
    (∀ raw, ready blank (i+1) (write raw) ∧ D.replay next initial (i+1) (write raw) =
      D.replay next initial i a++[(next (D.replay next initial i a),reply step raw)]) ∧
    ∀ ψ : QState P.n, runLayered circuit (withPacket ψ a) =
      ∑ raw : Outcome step, withPacket (response step (next (D.replay next initial i a)) ψ raw) (write raw)

/-- An omitted step needs no gates and still extends the classical replay
by the actual verifier message and the unique empty reply. -/
def compileOmitted (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (i : ℕ) (hi : P.steps[i]? = none) : D.CompiledRound next initial blank i none where
  circuit := []
  valid := by simp
  budget := 0
  cost := by simp [numInstr]
  run := by
    intro a h
    refine ⟨fun _ => a,?_,?_⟩
    · intro raw
      exact ⟨fun j hj p hp => h j (by omega) p hp,by simp only [replay,D.raw_none _ hi,reply]⟩
    · intro ψ
      change withPacket ψ a = ∑ _ : Unit, withPacket ψ a
      simp

/-- Compile a present step from an actual bounded classical callback.
Only the present work box and raw report cells can change, so future
freshness follows directly from the allocation. -/
noncomputable def compilePresent {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (M.tm.Γ k)] (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    {width : ℕ} (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape)
    (hSize : s.inW.length ≤ 2*cap) (hOff : ∀ j, scratch j ∉ Set.range L.work)
    (hDstOff : ∀ p, D.dst i s hi p ∉ Set.range L.work)
    (hWork : ∀ p, L.work p ∈ blank i) (hScratch : ∀ p, scratch p ∈ blank i)
    (hReport : ∀ p, D.dst i s hi p ∈ blank i)
    (hFuture : ∀ j > i, ∀ p ∈ blank j, p ∉ Set.range L.work ∧ p ∉ Set.range (D.dst i s hi))
    (hPrior : ∀ j < i, ∀ (step : RoundStep P.n) (hj : P.steps[j]? = some step) p,
      D.dst j step hj p ∉ Set.range L.work)
    (hInitial : ∀ a b : Qubits tape,
      (∀ p, p ∉ Set.range L.work → p ∉ Set.range (D.dst i s hi) → b p = a p) → initial b = initial a)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hMessage : ∀ a, ready blank i a → f (instantiate (a ∘ L.source) w) = next (D.replay next initial i a)) :
    D.CompiledRound next initial blank i (some s) where
  circuit := adaptiveRoundIntoTape M s cap t L w scratch hSize hOff (D.dst i s hi)
  valid := adaptiveRoundIntoTape_valid M s cap t L w scratch hSize hOff (D.dst i s hi)
  budget := 4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t) +
    (s.inW.length*(3+35*(126*(s.inW.length+1)+92))+numInstr s.circ)+s.outW.length
  cost := adaptiveRoundIntoTape_numInstr_le M s cap t L w scratch hSize hOff (D.dst i s hi)
  run := by
    intro a h
    let dst := D.dst i s hi
    obtain ⟨b,hOutside,hRun⟩ := adaptiveRoundIntoTape_sum M s cap t L w scratch hSize hOff dst
      hDstOff a (fun p => h i le_rfl _ (hWork p)) (fun p => h i le_rfl _ (hScratch p))
      (fun p => h i le_rfl _ (hReport p)) hTime hCap
    have hPast (j : ℕ) (hj : j < i) (step : RoundStep P.n) (he : P.steps[j]? = some step)
        (p : Fin step.outW.length) : b (D.dst j step he p) = a (D.dst j step he p) := by
      let x := D.dst j step he p
      have hOffDst : x ∉ Set.range dst := fun ⟨q,hq⟩ => D.apart i j s step hi he (by omega) q p hq
      exact (Steane.replaceBits_outside dst b (fun _ => false) x hOffDst).symm.trans
        (hOutside (fun _ => false) x (hPrior j hj step he p) hOffDst)
    refine ⟨fun raw => Steane.replaceBits dst b raw,?_,?_⟩
    · intro raw
      refine ⟨?_,D.replay_record next initial i s hi a b raw (hInitial _ _ (hOutside raw)) hPast⟩
      intro j hj p hp
      obtain ⟨hOffWork,hOffDst⟩ := hFuture j (by omega) p hp
      exact (hOutside raw p hOffWork hOffDst).trans (h j (by omega) p hp)
    · intro ψ
      have hb := hRun ψ
      rw [hMessage a h] at hb
      change runLayered (adaptiveRoundIntoTape M s cap t L w scratch hSize hOff dst) (withPacket ψ a) =
        ∑ raw : Qubits s.outW.length, withPacket (response (some s) (next (D.replay next initial i a)) ψ raw) (Steane.replaceBits dst b raw)
      exact hb

/-- Use the declared physical circuit at every round. The witness for the
resulting classical tape is used only in its semantic specification. -/
noncomputable def assemble (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (stage : ∀ i, D.CompiledRound next initial blank i P.steps[i]?) : AdaptiveTapeSchedule P tape where
  next := next
  read := D.replay next initial
  ready := ready blank
  stage := fun i => (stage i).circuit
  update := fun i a => if h : ready blank i a then Classical.choose ((stage i).run a h) else fun _ => a
  advance := by
    intro i a h raw
    simpa only [dif_pos h] using (Classical.choose_spec ((stage i).run a h)).1 raw
  responseSum := by
    intro i a h ψ
    simpa only [dif_pos h] using (Classical.choose_spec ((stage i).run a h)).2 ψ

theorem assemble_valid (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (stage : ∀ i, D.CompiledRound next initial blank i P.steps[i]?) (i k : ℕ) :
    ∀ l ∈ (D.assemble next initial blank stage).circuit i k, LayerOk l :=
  (D.assemble next initial blank stage).circuit_valid i k (fun j _ _ => (stage j).valid)

theorem assemble_cost (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (stage : ∀ i, D.CompiledRound next initial blank i P.steps[i]?) (i k : ℕ) :
    numInstr ((D.assemble next initial blank stage).circuit i k) ≤
      ∑ j ∈ Finset.range k, (stage (i+j)).budget := by
  rw [AdaptiveTapeSchedule.circuit_numInstr]
  exact Finset.sum_le_sum fun j _ => (stage (i+j)).cost

end AdaptiveRawTape

end QSampVerif.NativeFixedTranscript
