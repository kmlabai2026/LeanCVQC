import Theorems.Lem_QSampVerif_NativePackedDistinguisher
import Theorems.Lem_QSampVerif_NativeAdaptiveTerminalProgram

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing NativePacket
open BoundedStackExecution E261Clock NativeTapeTemplate
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace AdaptiveTapeSchedule

variable {P : Prover} {tape width : ℕ} (T : AdaptiveTapeSchedule P tape)
variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- Addresses for the original quantum distinguisher's padded input slots
in the final bounded classical machine's output bank. -/
noncomputable def distinguisherBank (D : QDistinguisher) (cap t : ℕ)
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (hSize : D.inW.length ≤ 2*cap) :
    Fin D.inW.length ↪ Fin (P.n+tape) :=
  (((Fin.castLEEmb hSize).trans (Padded.outputWire M.toTM2ComputableAux cap t)).trans L.work).trans (packetWire P.n tape)

/-- Execute the supplied quantum distinguisher after the exact adaptive
reply sequence. The terminal verifier code supplies both the acceptance
bit and the actual padded distinguisher input in every surviving branch. -/
theorem circuit_terminal_distinguisher (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a)
    (ψ : QState P.n) (output : Transcript → Option Str) (D : QDistinguisher) (hD : D.inW.Nodup)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hCapPos : 0 < cap) (hSize : D.inW.length ≤ 2*cap) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hFresh : ∀ b, T.ready (i+k) b → ∀ j, b (L.work j) = false)
    (hInput : ∀ b, T.ready (i+k) b → f (instantiate (b ∘ L.source) w) = encOpt (output (T.read (i+k) b)))
    (hKeep : ∀ b z, T.read (i+k) (Steane.replaceBits L.work b z) = T.read (i+k) b) :
    let bank := distinguisherBank (P := P) M D cap t L hSize
    let accepted := packetWire P.n tape (terminalAnswer M cap t L hCapPos)
    let stages := T.circuit i k ++ Steane.embedCircuit (packetWire P.n tape) (programCircuit M cap t L w)
    let place := packetWire D.n (P.n+tape)
    let entire := Steane.embedCircuit place stages ++ packedDistinguisher D hD bank
    (∑ x : Qubits (D.n+(P.n+tape)), if x (place accepted) && x (coreWire D.n (P.n+tape) D.outWire) then
      ‖runLayered entire (Steane.onRegister place (withPacket ψ a)) x‖^2 else 0) =
      ∑ p : Path P i k,
        let leaf := adaptivePath P T.next i k p (T.read i a) ψ
        let o := output leaf.1
        if o.isSome then D.accept o * bornWeight leaf.2 else 0 := by
  intro bank accepted stages place entire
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
  let readOutput (b : Qubits (P.n+tape)) := output (T.read (i+k) (b ∘ packetWire P.n tape))
  have hBranchOutput (p : Path P i k) : work p ∘ Padded.outputWire M.toTM2ComputableAux cap t =
      paddedBank cap (encOpt (output (leaf p).1)) := by
    have h : work p ∘ Padded.outputWire M.toTM2ComputableAux cap t =
        paddedBank cap (f (instantiate (hist p ∘ L.source) w)) := (Classical.choose_spec (hWork p)).2
    exact h.trans (congrArg (paddedBank cap) ((hInput _ (hBorn p)).trans
      (congrArg (fun tr => encOpt (output tr)) (T.tapeAt_read i k a hReady p ψ))))
  have hRun : runLayered stages (withPacket ψ a) =
      ∑ p : Path P i k, withPacket (leaf p).2 (written p) := by
    change runLayered (T.circuit i k ++ F) (withPacket ψ a) = _
    rw [show runLayered (T.circuit i k ++ F) (withPacket ψ a) =
      runLayered F (runLayered (T.circuit i k) (withPacket ψ a)) from List.foldl_append,
      T.circuit_sum i k a hReady ψ,← nativeCircuitLinear_apply,map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [nativeCircuitLinear_apply]
      exact NativePacket.withPacket_compute _ _ _ (Classical.choose_spec (hWork p)).1 _
  have hFiberOutput (p : Path P i k) : output (T.read (i+k) (written p)) = output (leaf p).1 := by
    rw [show T.read (i+k) (written p) = T.read (i+k) (hist p) from hKeep _ _,T.tapeAt_read i k a hReady p ψ]
  have hBit (b : Qubits (P.n+tape)) (hn : runLayered stages (withPacket ψ a) b ≠ 0) (j : Fin D.inW.length) :
      b (bank j) = (padEnc (encOpt (readOutput b))).getD j.val false := by
    have hex : ∃ p : Path P i k, b ∘ packetWire P.n tape = written p := by
      by_contra! h
      apply hn
      rw [hRun,Finset.sum_apply]
      simp only [withPacket,if_neg (h _),Finset.sum_const_zero]
    obtain ⟨p,hp⟩ := hex
    let slot := Padded.outputWire M.toTM2ComputableAux cap t (Fin.castLE hSize j)
    have hRead := congrFun hp (L.work slot)
    change b (bank j) = written p (L.work slot) at hRead
    have hOut := congrFun (hBranchOutput p) (Fin.castLE hSize j)
    change work p slot = _ at hOut
    unfold readOutput
    rw [hp,hFiberOutput p]
    exact hRead.trans ((Steane.replaceBits_inside L.work (hist p) (work p) slot).trans hOut)
  have hFlag (p : Path P i k) : written p (terminalAnswer M cap t L hCapPos) = (output (leaf p).1).isSome := by
    let j : Fin (2*cap) := ⟨1,by omega⟩
    let slot := Padded.outputWire M.toTM2ComputableAux cap t j
    have he := congrFun (hBranchOutput p) j
    change work p slot = paddedBank cap (encOpt (output (leaf p).1)) j at he
    change written p (L.work slot) = _
    refine (Steane.replaceBits_inside L.work (hist p) (work p) slot).trans (he.trans ?_)
    cases output (leaf p).1 <;> rfl
  have hEntire : runLayered entire (Steane.onRegister place (withPacket ψ a)) =
      runLayered (packedDistinguisher D hD bank) (Steane.onRegister place (runLayered stages (withPacket ψ a))) := by
    change runLayered (Steane.embedCircuit place stages ++ packedDistinguisher D hD bank) _ = _
    rw [show runLayered (Steane.embedCircuit place stages ++ packedDistinguisher D hD bank)
      (Steane.onRegister place (withPacket ψ a)) = runLayered (packedDistinguisher D hD bank)
      (runLayered (Steane.embedCircuit place stages) (Steane.onRegister place (withPacket ψ a))) from List.foldl_append,
      Steane.run_onRegister]
  rw [hEntire]
  let weight (b : Qubits tape) := if b (terminalAnswer M cap t L hCapPos) then D.accept (output (T.read (i+k) b)) else 0
  have hDRead := packedDistinguisher_jointAcceptance D hD bank (runLayered stages (withPacket ψ a)) readOutput (fun b => b accepted) hBit
  refine hDRead.trans ?_
  have hMove (b : Qubits (P.n+tape)) :
      (if b accepted then ‖runLayered stages (withPacket ψ a) b‖^2 * D.accept (readOutput b) else 0) =
      weight (b ∘ packetWire P.n tape) * ‖runLayered stages (withPacket ψ a) b‖^2 := by
    change (if b accepted then _ else _) = (if b accepted then D.accept (readOutput b) else 0)*_
    split <;> ring
  refine (Finset.sum_congr rfl fun b _ => hMove b).trans ?_
  rw [hRun,withPacket_sum_weight written hInj (fun p => (leaf p).2) weight]
  apply Finset.sum_congr rfl
  intro p _
  change (if written p (terminalAnswer M cap t L hCapPos) then D.accept (output (T.read (i+k) (written p))) else 0)*bornWeight (leaf p).2 = _
  rw [hFlag p,hFiberOutput]
  change (if (output (leaf p).1).isSome then D.accept (output (leaf p).1) else 0)*bornWeight (leaf p).2 =
    if (output (leaf p).1).isSome then D.accept (output (leaf p).1)*bornWeight (leaf p).2 else 0
  by_cases hp : (output (leaf p).1).isSome = true <;> simp only [hp,Bool.false_eq_true,if_pos,if_false,zero_mul]

end AdaptiveTapeSchedule
end QSampVerif.NativeFixedTranscript
