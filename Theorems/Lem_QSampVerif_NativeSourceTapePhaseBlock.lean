import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement
import Theorems.Lem_QSampVerif_NativeSourceTapeCompletePhase

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- The two phase flags occupy the end of a private attempt block. -/
def nativeSourcePhaseBlock {tape : ℕ} (record : Qubits tape) (flag : Qubits 2) : Qubits (tape+2) :=
  Fin.addCases record flag

theorem nativeSourcePhaseBlock_injective {tape : ℕ} (flag : Qubits 2) :
    Function.Injective (fun record : Qubits tape => nativeSourcePhaseBlock record flag) := by
  intro a b h
  funext j
  have hj := congrFun h (coreWire tape 2 j)
  simpa only [nativeSourcePhaseBlock,coreWire,Fin.castAddEmb_apply,Fin.addCases_left] using hj

theorem nativeSourcePhaseBlock_guard {n tape : ℕ} (x : Qubits (n+tape+2)) :
    (x ∘ packetWire n (tape+2)) ∘ packetWire tape 2 = x ∘ packetWire (n+tape) 2 := by
  funext j
  apply congrArg x
  apply Fin.ext
  change n+(tape+j.val) = (n+tape)+j.val
  omega

/-- Moving the phase flags into an attempt's tape changes only its
chart presentation, including for arbitrary live amplitudes. -/
theorem nativeSourcePhaseBlock_withPacket {n tape : ℕ} (ψ : QState n) (a : Qubits tape) (f : Qubits 2) :
    withPacket (n := n+tape) (packet := 2) (withPacket ψ a) f =
      withPacket (n := n) (packet := tape+2) ψ (nativeSourcePhaseBlock a f) := by
  funext x
  let base := (x ∘ coreWire (n+tape) 2) ∘ packetWire n tape
  let flags := x ∘ packetWire (n+tape) 2
  let block := x ∘ packetWire n (tape+2)
  have hCore : (x ∘ coreWire (n+tape) 2) ∘ coreWire n tape = x ∘ coreWire n (tape+2) := by
    funext j
    rfl
  have hPrefix (j : Fin tape) : block (coreWire tape 2 j) = base j := by
    change x (packetWire n (tape+2) (coreWire tape 2 j)) = x (coreWire (n+tape) 2 (packetWire n tape j))
    rfl
  have hFlags (j : Fin 2) : block (packetWire tape 2 j) = flags j :=
    congrFun (nativeSourcePhaseBlock_guard x) j
  have hBlock : block = nativeSourcePhaseBlock a f ↔ flags = f ∧ base = a := by
    constructor
    · intro h
      constructor
      · funext j
        rw [← hFlags j,h]
        exact Fin.addCases_right j
      · funext j
        rw [← hPrefix j,h]
        exact Fin.addCases_left j
    · rintro ⟨hF,hA⟩
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro k
        change block (coreWire tape 2 k) = _
        rw [hPrefix,hA]
        simp only [nativeSourcePhaseBlock,Fin.addCases_left]
      · intro k
        change block (packetWire tape 2 k) = _
        rw [hFlags,hF]
        simp only [nativeSourcePhaseBlock,Fin.addCases_right]
  change (if flags = f then if base = a then ψ ((x ∘ coreWire (n+tape) 2) ∘ coreWire n tape) else 0 else 0) =
    (if block = nativeSourcePhaseBlock a f then ψ (x ∘ coreWire n (tape+2)) else 0)
  rw [hCore]
  by_cases hF : flags = f <;> by_cases hA : base = a <;> simp [hF,hA,hBlock]

/-- Each phase has nonzero encryption amplitude, which is carried by
the independent advice probability when its physical gates are run. -/
theorem nativeSourceCipherWeight_nonzero (S : QFHEScheme) (κ L : ℕ) :
    (↑(Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)) : ℂ) ≠ 0 := by
  have h : 0 < ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ := by positivity
  exact_mod_cast (Real.sqrt_pos.2 h).ne'

private theorem nativeSourcePhaseBlock_smul {n tape : ℕ} (c : ℂ) (ψ : QState n) (a : Qubits tape) :
    c • withPacket ψ a = withPacket (c • ψ) a := by
  funext x
  simp only [withPacket,Pi.smul_apply,smul_eq_mul]
  split <;> simp

/-- Attach the two stored phase flags to a chronological attempt. The
physical fixed-advice branch removes the encryption amplitude from
its ket because the advice probability is taken outside the circuit. -/
noncomputable def nativeSourceGuardedPhaseCall {before after tape : ℕ} (input : Fin before ↪ Fin after)
    (C : Layered (after+tape+2)) (a : Qubits tape) (c : ℂ) (hc : c ≠ 0)
    {R V S : Type} [Fintype R] [Fintype V] [Fintype S] (record : R × V × S → Qubits tape)
    (ket : R × V × S → QState before → QState after) (hRecord : Function.Injective record)
    (hReplay : ∀ ψ : QState before,
      c • markedHistoryFiber (fun x => x ∘ packetWire (after+tape) 2) nativeSourceAcceptedPhaseBits
        (runLayered C (withPacket (n := after+tape) (packet := 2)
          (withPacket (Steane.onRegister input ψ) a) (fun _ => false))) =
        ∑ r : R, ∑ v : V, ∑ s : S, withPacket (n := after+tape) (packet := 2)
          (withPacket (ket (r,v,s) ψ) (record (r,v,s))) nativeSourceAcceptedPhaseBits) :
    NativeSourceLocalCall before after (tape+2) := by
  let seed := nativeSourcePhaseBlock a (fun _ => false)
  let guard (x : Qubits (tape+2)) := decide (x ∘ packetWire tape 2 = nativeSourceAcceptedPhaseBits)
  let row (r : R × V × S) := nativeSourcePhaseBlock (record r) nativeSourceAcceptedPhaseBits
  let branch (r : R × V × S) (ψ : QState before) := c⁻¹ • ket r ψ
  refine NativeSourceLocalCall.ofTripleReport input C seed guard row branch ?_ ?_
  · exact (nativeSourcePhaseBlock_injective nativeSourceAcceptedPhaseBits).comp hRecord
  · intro ψ
    have hLocal := congrArg (fun χ : QState (after+tape+2) => c⁻¹ • χ) (hReplay ψ)
    simp only [smul_smul,inv_mul_cancel₀ hc,one_smul,Finset.smul_sum,nativeSourcePhaseBlock_withPacket,
      nativeSourcePhaseBlock_smul] at hLocal
    let χ : QState (after+(tape+2)) := runLayered C (withPacket (Steane.onRegister input ψ) seed)
    have hGuard : markedHistoryFiber (fun x => guard (x ∘ packetWire after (tape+2))) true χ =
        markedHistoryFiber (fun x => x ∘ packetWire (after+tape) 2) nativeSourceAcceptedPhaseBits χ := by
      funext x
      change (if guard (x ∘ packetWire after (tape+2)) = true then _ else 0) =
        (if x ∘ packetWire (after+tape) 2 = nativeSourceAcceptedPhaseBits then _ else 0)
      simp only [guard,nativeSourcePhaseBlock_guard,decide_eq_true_eq]
    exact hGuard.trans hLocal

theorem nativeSourceGuardedPhaseCall_circuit {before after tape : ℕ} (input : Fin before ↪ Fin after)
    (C : Layered (after+tape+2)) (a : Qubits tape) (c : ℂ) (hc : c ≠ 0)
    {R V S : Type} [Fintype R] [Fintype V] [Fintype S] (record : R × V × S → Qubits tape)
    (ket : R × V × S → QState before → QState after) (hRecord : Function.Injective record)
    (hReplay : ∀ ψ : QState before,
      c • markedHistoryFiber (fun x => x ∘ packetWire (after+tape) 2) nativeSourceAcceptedPhaseBits
        (runLayered C (withPacket (n := after+tape) (packet := 2)
          (withPacket (Steane.onRegister input ψ) a) (fun _ => false))) =
        ∑ r : R, ∑ v : V, ∑ s : S, withPacket (n := after+tape) (packet := 2)
          (withPacket (ket (r,v,s) ψ) (record (r,v,s))) nativeSourceAcceptedPhaseBits) :
    (nativeSourceGuardedPhaseCall input C a c hc record ket hRecord hReplay).circuit = C := rfl

theorem nativeSourceGuardedPhaseCall_report {before after tape : ℕ} (input : Fin before ↪ Fin after)
    (C : Layered (after+tape+2)) (a : Qubits tape) (c : ℂ) (hc : c ≠ 0)
    {R V S : Type} [Fintype R] [Fintype V] [Fintype S] (record : R × V × S → Qubits tape)
    (ket : R × V × S → QState before → QState after) (hRecord : Function.Injective record)
    (hReplay : ∀ ψ : QState before,
      c • markedHistoryFiber (fun x => x ∘ packetWire (after+tape) 2) nativeSourceAcceptedPhaseBits
        (runLayered C (withPacket (n := after+tape) (packet := 2)
          (withPacket (Steane.onRegister input ψ) a) (fun _ => false))) =
        ∑ r : R, ∑ v : V, ∑ s : S, withPacket (n := after+tape) (packet := 2)
          (withPacket (ket (r,v,s) ψ) (record (r,v,s))) nativeSourceAcceptedPhaseBits)
    (u : R × V × S) (ψ : QState before) :
    let T := nativeSourceGuardedPhaseCall input C a c hc record ket hRecord hReplay
    T.ket (show T.Report from u) ψ = c⁻¹ • ket u ψ ∧
      T.record (show T.Report from u) = nativeSourcePhaseBlock (record u) nativeSourceAcceptedPhaseBits := ⟨rfl,rfl⟩

end QSampVerif.HNTest.NativeLabel
