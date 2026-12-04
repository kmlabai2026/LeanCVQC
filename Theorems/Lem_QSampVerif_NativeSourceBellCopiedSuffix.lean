import Theorems.Lem_QSampVerif_NativeSourceBellTerminalEvent
import Theorems.Lem_QSampVerif_NativeSourceTerminalOrder
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket IndependentEnsembleHybrid NativeMeasurement
open scoped Classical Matrix

private theorem nativeSourceBellRegister_sum {m n : ℕ} {A : Type*} [Fintype A]
    (place : Fin m ↪ Fin n) (ψ : A → QState m) :
    Steane.onRegister place (∑ a, ψ a) = ∑ a, Steane.onRegister place (ψ a) := by
  funext x
  simp only [Steane.onRegister,Finset.sum_apply]
  split <;> simp_all

/-- The original post-Bell continuation is evaluated only on
measured branches that pass the original score and Bell tests. -/
theorem nativeSourceBellCopiedSuffix_event_onPass {n tape raw p : ℕ}
    (C : Layered (n+tape)) (ok : Fin tape) (a : Qubits tape) (ψ : QState n)
    (write : Qubits raw → Qubits tape) (hWrite : Function.Injective write)
    (ket : Qubits raw → QState n) (pass : Qubits raw → Bool)
    (hBell : runLayered C (withPacket ψ a) = ∑ b, withPacket (ket b) (write b))
    (hVote : ∀ b, write b ok = pass b)
    (place : Fin (n+tape) ↪ Fin p) (W : Layered p) (accept : Qubits p → Bool)
    (E : Qubits raw → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ b, pass b = true → ∀ φ : QState n, (∑ y : Qubits p, if accept y then
      ‖runLayered W (Steane.onRegister place (withPacket φ (write b))) y‖^2 else 0) = (quad (E b) φ).re) :
    let chart := sourceTapeChartPlacement (coreWire n p) tape
    let C' := Steane.embedCircuit chart C
    let W' := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin n)) place W
    let source := coreWire n tape
    let e := (nativeSourceTerminalPlacement source ((coreWire n tape).trans place)).trans (nativeSourceTerminalOrder n tape p).toEmbedding
    let value := runLayered (C'++W') (withPacket (Steane.onRegister (coreWire n p) ψ) a)
    (∑ x : Qubits (n+p+tape), if x (packetWire (n+p) tape ok) && accept (x ∘ e) then ‖value x‖^2 else 0) =
      ∑ b, if pass b then (quad (E b) (ket b)).re else 0 := by
  intro chart C' W' source e value
  let move := coreWire n p
  have hBell' : runLayered C' (withPacket (Steane.onRegister move ψ) a) =
      ∑ b, withPacket (Steane.onRegister move (ket b)) (write b) := by
    rw [← sourceTapeChartPlacement_withPacket move ψ a]
    change runLayered (Steane.embedCircuit chart C) (Steane.onRegister chart (withPacket ψ a)) = _
    rw [Steane.run_onRegister,hBell,nativeSourceBellRegister_sum]
    exact Finset.sum_congr rfl fun b _ => sourceTapeChartPlacement_withPacket move (ket b) (write b)
  have h := nativeSourceBellTerminalEvent C' W' (fun x => accept (x ∘ e)) ok a (Steane.onRegister move ψ)
    write hWrite (fun b => Steane.onRegister move (ket b)) pass hBell' hVote
    (nativeSourceOrderedCopiedTerminal_preserves (Function.Embedding.refl (Fin n)) place W)
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  by_cases hb : pass b = true
  · simp only [hb,if_true]
    have hBody := nativeSourceOrderedCopiedTerminal_event_eq_effect (Function.Embedding.refl (Fin n)) place W accept (write b)
      (ket b) (E b) (hEffect b hb)
    refine hBody.trans ?_
    have hId : referenceMarginal (Function.Embedding.refl (Fin n)) (Matrix.vecMulVec (ket b) (star (ket b))) =
        Matrix.vecMulVec (ket b) (star (ket b)) := by
      have hReg : Steane.onRegister (Function.Embedding.refl (Fin n)) (ket b) = ket b := by
        funext x
        have hZero : Steane.outsideZero (Function.Embedding.refl (Fin n)) x := fun j hj => (hj ⟨j,rfl⟩).elim
        rw [Steane.onRegister,if_pos hZero]
        rfl
      have hId := referenceMarginal_onRegister_vecMulVec (Function.Embedding.refl (Fin n)) (ket b) (ket b)
      simpa only [hReg] using hId
    rw [hId]
    have hQuad : (E b * Matrix.vecMulVec (ket b) (star (ket b))).trace = quad (E b) (ket b) := by
      rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,quad,dotProduct_comm]
    exact congrArg Complex.re hQuad
  · simp only [if_neg hb]

/-- Apply the genuinely guarded Bell reply and the copied actual
post-Bell circuit on one common tape. The original source record and
Bell raw result remain protected while the suffix writes its work. -/
theorem nativeSourceBellCopiedSuffix_event {n tape raw p : ℕ}
    (C : Layered (n+tape)) (ok : Fin tape) (a : Qubits tape) (ψ : QState n)
    (write : Qubits raw → Qubits tape) (hWrite : Function.Injective write)
    (ket : Qubits raw → QState n) (pass : Qubits raw → Bool)
    (hBell : runLayered C (withPacket ψ a) = ∑ b, withPacket (ket b) (write b))
    (hVote : ∀ b, write b ok = pass b)
    (place : Fin (n+tape) ↪ Fin p) (W : Layered p) (accept : Qubits p → Bool)
    (E : Qubits raw → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ b (φ : QState n), (∑ y : Qubits p, if accept y then
      ‖runLayered W (Steane.onRegister place (withPacket φ (write b))) y‖^2 else 0) = (quad (E b) φ).re) :
    let chart := sourceTapeChartPlacement (coreWire n p) tape
    let C' := Steane.embedCircuit chart C
    let W' := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin n)) place W
    let source := coreWire n tape
    let e := (nativeSourceTerminalPlacement source ((coreWire n tape).trans place)).trans (nativeSourceTerminalOrder n tape p).toEmbedding
    let value := runLayered (C'++W') (withPacket (Steane.onRegister (coreWire n p) ψ) a)
    (∑ x : Qubits (n+p+tape), if x (packetWire (n+p) tape ok) && accept (x ∘ e) then ‖value x‖^2 else 0) =
      ∑ b, if pass b then (quad (E b) (ket b)).re else 0 :=
  nativeSourceBellCopiedSuffix_event_onPass C ok a ψ write hWrite ket pass hBell hVote place W accept E
    (fun b _ φ => hEffect b φ)

end QSampVerif.HNTest.NativeLabel
