import Theorems.Lem_QSampVerif_NativeAdaptiveRawTape

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open NativePacket (packetWire withPacket)
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace AdaptiveTapeSchedule

variable {P : Prover} {tape : ℕ} (T : AdaptiveTapeSchedule P tape)

theorem tapeAt_ready (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) (p : Path P i k) :
    T.ready (i+k) (T.tapeAt i k a p) := by
  induction k generalizing i a with
  | zero => exact hReady
  | succ k ih =>
    rcases p with ⟨raw,tail⟩
    change T.ready (i+(k+1)) (T.tapeAt (i+1) k (T.update i a raw) tail)
    rw [show i+(k+1) = i+1+k by omega]
    exact ih (i+1) _ (T.advance i a hReady raw).1 tail

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The second padded cell carries the Boolean terminal answer. -/
noncomputable def terminalAnswer {width : ℕ} (cap t : ℕ)
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (hCap : 0 < cap) : Fin tape :=
  L.work (Padded.outputWire M.toTM2ComputableAux cap t ⟨1,by omega⟩)

/-- A final reversible bounded classical callback writes the actual
acceptance bit after the coherent adaptive schedule. The callback can
read data from the private tape and must preserve its original reports. -/
theorem circuit_terminal_flag {width : ℕ} (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a)
    (ψ : QState P.n) (check : Transcript → Bool) (cap t : ℕ)
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hCapPos : 0 < cap) (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hFresh : ∀ b, T.ready (i+k) b → ∀ j, b (L.work j) = false)
    (hInput : ∀ b, T.ready (i+k) b → f (instantiate (b ∘ L.source) w) = [check (T.read (i+k) b)])
    (hKeep : ∀ b z, T.read (i+k) (Steane.replaceBits L.work b z) = T.read (i+k) b) :
    runFrom (adaptiveParty T.next (fun h => some [check h])) P (some [true]) i k (T.read i a) ψ =
      ∑ x : Qubits (P.n+tape), if x (packetWire P.n tape (terminalAnswer M cap t L hCapPos)) then
        ‖runLayered (T.circuit i k ++ Steane.embedCircuit (packetWire P.n tape) (programCircuit M cap t L w))
          (withPacket ψ a) x‖^2 else 0 := by
  classical
  let hist (p : Path P i k) := T.tapeAt i k a p
  let leaf (p : Path P i k) := adaptivePath P T.next i k p (T.read i a) ψ
  let F := Steane.embedCircuit (packetWire P.n tape) (programCircuit M cap t L w)
  have hBorn (p : Path P i k) : T.ready (i+k) (hist p) := T.tapeAt_ready i k a hReady p
  have hWork (p : Path P i k) := programCircuit_basis M cap t L w (hist p) (hFresh _ (hBorn p)) hTime hCap
  let work (p : Path P i k) := Classical.choose (hWork p)
  let written (p : Path P i k) := Steane.replaceBits L.work (hist p) (work p)
  have hInj : Function.Injective written := by
    intro p q he
    exact T.tapeAt_replay_injective i k a hReady
      ((hKeep _ _).symm.trans ((congrArg (T.read (i+k)) he).trans (hKeep _ _)))
  have hAnswer (p : Path P i k) : written p (terminalAnswer M cap t L hCapPos) = check (leaf p).1 := by
    let wire : Fin (2*cap) := ⟨1,by omega⟩
    let cell := Padded.outputWire M.toTM2ComputableAux cap t wire
    have hOut := congrFun (Classical.choose_spec (hWork p)).2 wire
    change work p cell = paddedBank cap (f (instantiate (hist p ∘ L.source) w)) wire at hOut
    rw [hInput _ (hBorn p)] at hOut
    exact (Steane.replaceBits_inside L.work (hist p) (work p) cell).trans
      (hOut.trans (by rw [← T.tapeAt_read i k a hReady p ψ]; rfl))
  have hEnd (p : Path P i k) : runLayered F (withPacket (leaf p).2 (hist p)) = withPacket (leaf p).2 (written p) :=
    NativePacket.withPacket_compute _ _ _ (Classical.choose_spec (hWork p)).1 _
  have hRun : runLayered (T.circuit i k ++ F) (withPacket ψ a) =
      ∑ p : Path P i k, withPacket (leaf p).2 (written p) := by
    rw [show runLayered (T.circuit i k ++ F) (withPacket ψ a) =
      runLayered F (runLayered (T.circuit i k) (withPacket ψ a)) from List.foldl_append,
      T.circuit_sum i k a hReady ψ]
    rw [← nativeCircuitLinear_apply]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [nativeCircuitLinear_apply]
      exact hEnd p
  rw [runFrom_eq_adaptivePaths,hRun]
  let event (z : Qubits tape) := z (terminalAnswer M cap t L hCapPos)
  have hEvent := withPacket_sum_event written hInj (fun p => (leaf p).2) event
  change _ = ∑ x : Qubits (P.n+tape), if event (x ∘ packetWire P.n tape) then
    ‖(∑ p : Path P i k, withPacket (leaf p).2 (written p)) x‖^2 else 0
  rw [hEvent]
  apply Finset.sum_congr rfl
  intro p _
  change _ = if written p (terminalAnswer M cap t L hCapPos) then bornWeight (leaf p).2 else 0
  rw [hAnswer]
  change (if some [check (leaf p).1] = some [true] then bornWeight (leaf p).2 else 0) = _
  cases check (leaf p).1 <;> simp

end AdaptiveTapeSchedule

end QSampVerif.NativeFixedTranscript
