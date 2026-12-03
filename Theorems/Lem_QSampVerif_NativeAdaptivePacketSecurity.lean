import Theorems.Lem_QSampVerif_NativeAdaptiveTerminalProgram
import Theorems.Lem_QSampVerif_NativePacketPublicContinuation

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.NativePacket.FixedPacketTest

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate NativeFixedTranscript
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {P : Prover} (T : FixedPacketTest P.n) (K C : ℕ)

/-- The original encrypted packet remains in the callback tape alongside
the exact output of the packet parser used to drive the first response. -/
noncomputable def adaptivePacket (ek ct : Str) : Qubits (T.packetSize K C) :=
  let k := T.first.inW.length
  let msg := padEnc (tup [ek,ct])
  Steane.replaceBits (outputWire K C k) (initial K C k ek ct) (fun i => msg.getD i.val false)

/-- The exact first-response ket before the later adaptive circuit. -/
noncomputable def adaptiveFirstKet (ek ct : Str) : QState P.n :=
  runLayered T.first.circ (loadX T.first.inW (padEnc (tup [ek,ct])) (runLayered T.prepare (zeroState P.n)))

variable (R : AdaptiveTapeSchedule P (T.packetSize K C))
variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

noncomputable def publicAdaptiveCircuit {width : ℕ} (i k cap t : ℕ)
    (L : ProgramLayout (T.packetSize K C) width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width) :
    Layered (T.dataSize K C) :=
  R.circuit i k ++ Steane.embedCircuit (packetWire P.n (T.packetSize K C)) (programCircuit M cap t L w)

noncomputable def publicAdaptiveAnswer {width : ℕ} (cap t : ℕ)
    (L : ProgramLayout (T.packetSize K C) width (Padded.width M.toTM2ComputableAux cap t)) (hCap : 0 < cap) :
    Fin (T.dataSize K C) :=
  packetWire P.n (T.packetSize K C) (AdaptiveTapeSchedule.terminalAnswer M cap t L hCap)

/-- For every original encryption key and ciphertext, the public circuit's
Born acceptance equals the actual report-adaptive continuation. -/
theorem publicPacketValue_eq_adaptive {width : ℕ} (i k : ℕ) (ek ct : Str)
    (check : Transcript → Bool) (cap t : ℕ)
    (L : ProgramLayout (T.packetSize K C) width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hCapPos : 0 < cap) (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hReady : R.ready i (T.adaptivePacket K C ek ct))
    (hFresh : ∀ b, R.ready (i+k) b → ∀ j, b (L.work j) = false)
    (hInput : ∀ b, R.ready (i+k) b → f (instantiate (b ∘ L.source) w) = [check (R.read (i+k) b)])
    (hKeep : ∀ b z, R.read (i+k) (Steane.replaceBits L.work b z) = R.read (i+k) b) :
    T.publicPacketValue K C (T.publicAdaptiveCircuit K C R M i k cap t L w)
        (T.publicAdaptiveAnswer K C M cap t L hCapPos) ek ct =
      runFrom (adaptiveParty R.next (fun h => some [check h])) P (some [true]) i k
        (R.read i (T.adaptivePacket K C ek ct)) (T.adaptiveFirstKet ek ct) :=
  (R.circuit_terminal_flag M i k (T.adaptivePacket K C ek ct) hReady (T.adaptiveFirstKet ek ct)
    check cap t L w hCapPos hTime hCap hFresh hInput hKeep).symm

/-- The exact adaptive experiment averaged over the original independent
key-generation and challenge-encryption randomness. -/
noncomputable def publicEncryptedAdaptiveValue (next : Transcript → Str) (read : Qubits (T.packetSize K C) → Transcript)
    (check : Transcript → Bool) (i k : ℕ) (S : QFHEScheme) (κ depth len : ℕ) (q : Str) : ℝ :=
  ((2 : ℝ)^S.genCoins κ depth)⁻¹ * ∑ g : Qubits (S.genCoins κ depth),
    let keys := S.gen κ depth (List.ofFn g)
    ((2 : ℝ)^S.encCoins κ len)⁻¹ * ∑ e : Qubits (S.encCoins κ len),
      let ct := S.enc κ keys.1 q (List.ofFn e)
      runFrom (adaptiveParty next (fun h => some [check h])) P (some [true]) i k
        (read (T.adaptivePacket K C keys.2 ct)) (T.adaptiveFirstKet keys.2 ct)

/-- An actual compiled report-adaptive continuation fits the original
two-round IND-CPA adversary whenever its total native size is within the
security budget. The continuation sees the intact opaque challenge. -/
theorem publicEncryptedAdaptiveValue_hiding {width : ℕ} (i k : ℕ) (S : QFHEScheme) (κ depth len : ℕ)
    (q : Bool → Str) (hLen : ∀ b, (q b).length = len) (check : Transcript → Bool)
    (cap t : ℕ) (L : ProgramLayout (T.packetSize K C) width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hCapPos : 0 < cap) (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hPacket : ∀ (b : Bool) (g : Qubits (S.genCoins κ depth)) (e : Qubits (S.encCoins κ len)),
      let keys := S.gen κ depth (List.ofFn g)
      let ct := S.enc κ keys.1 (q b) (List.ofFn e)
      keys.2.length ≤ K ∧ ct.length ≤ C ∧ R.ready i (T.adaptivePacket K C keys.2 ct))
    (hFresh : ∀ b, R.ready (i+k) b → ∀ j, b (L.work j) = false)
    (hInput : ∀ b, R.ready (i+k) b → f (instantiate (b ∘ L.source) w) = [check (R.read (i+k) b)])
    (hKeep : ∀ b z, R.read (i+k) (Steane.replaceBits L.work b z) = R.read (i+k) b)
    (σ η : ℝ)
    (hSize : ((T.publicCpaProver K C (T.publicAdaptiveCircuit K C R M i k cap t L w)
      (T.publicAdaptiveAnswer K C M cap t L hCapPos) (true :: q false ++ q true)).size : ℝ) ≤ σ)
    (hSecure : ∀ A : Prover, A.Valid → (A.size : ℝ) ≤ σ → indcpaAdvantage S κ depth A ≤ η) :
    |T.publicEncryptedAdaptiveValue K C R.next (R.read i) check i k S κ depth len (q false) -
      T.publicEncryptedAdaptiveValue K C R.next (R.read i) check i k S κ depth len (q true)| ≤ η := by
  let code := T.publicAdaptiveCircuit K C R M i k cap t L w
  let answer := T.publicAdaptiveAnswer K C M cap t L hCapPos
  have hEq (b : Bool) : T.publicEncryptedPacketValue K C code answer S κ depth len (q b) =
      T.publicEncryptedAdaptiveValue K C R.next (R.read i) check i k S κ depth len (q b) := by
    unfold publicEncryptedPacketValue publicEncryptedAdaptiveValue
    apply congrArg (((2 : ℝ)^S.genCoins κ depth)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro g _
    apply congrArg (((2 : ℝ)^S.encCoins κ len)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro e _
    exact T.publicPacketValue_eq_adaptive K C R M i k _ _ check cap t L w hCapPos hTime hCap
      (hPacket b g e).2.2 hFresh hInput hKeep
  rw [← hEq false,← hEq true]
  exact T.publicEncryptedPacketValue_hiding K C code answer S κ depth len q hLen
    (fun b g e => ⟨(hPacket b g e).1,(hPacket b g e).2.1⟩) σ η hSize hSecure

end QSampVerif.NativePacket.FixedPacketTest
