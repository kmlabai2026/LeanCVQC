import Theorems.Lem_QSampVerif_NativeSourceTapeTerminalPlacement
import Theorems.Lem_QSampVerif_NativeSourceRetainedCutExperiment
import Theorems.Lem_QSampVerif_NativeSourceCopiedTerminalEffect
import Theorems.Lem_QSampVerif_NativeSourceOrderedFinalChart

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- Keep the full protected source tape at the end of the common
comparison chart while allocating the terminal compiler's workspace. -/
def nativeSourceTerminalOrder (m tape p : ℕ) : Fin (m+tape+p) ≃ Fin (m+p+tape) :=
  let left : Fin (m+tape) ⊕ Fin p ≃ (Fin m ⊕ Fin tape) ⊕ Fin p :=
    finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin p))
  let right : (Fin m ⊕ Fin p) ⊕ Fin tape ≃ Fin (m+p) ⊕ Fin tape :=
    finSumFinEquiv.sumCongr (Equiv.refl (Fin tape))
  finSumFinEquiv.symm.trans (left.trans ((Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl (Fin m)).sumCongr (Equiv.sumComm (Fin tape) (Fin p))).trans
      ((Equiv.sumAssoc _ _ _).symm.trans (right.trans finSumFinEquiv)))))

theorem nativeSourceTerminalOrder_live (m tape p : ℕ) (j : Fin m) :
    nativeSourceTerminalOrder m tape p (coreWire (m+tape) p (coreWire m tape j)) =
      coreWire (m+p) tape (coreWire m p j) := by
  change nativeSourceTerminalOrder m tape p (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl j)))) =
    finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl j)))
  simp [nativeSourceTerminalOrder]

theorem nativeSourceTerminalOrder_tape (m tape p : ℕ) (j : Fin tape) :
    nativeSourceTerminalOrder m tape p (coreWire (m+tape) p (packetWire m tape j)) = packetWire (m+p) tape j := by
  change nativeSourceTerminalOrder m tape p (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j)))) =
    finSumFinEquiv (Sum.inr j)
  simp [nativeSourceTerminalOrder]

theorem nativeSourceTerminalOrder_work (m tape p : ℕ) (j : Fin p) :
    nativeSourceTerminalOrder m tape p (packetWire (m+tape) p j) = coreWire (m+p) tape (packetWire m p j) := by
  change nativeSourceTerminalOrder m tape p (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j)))
  simp [nativeSourceTerminalOrder]

/-- The reordered native terminal reads the same physical source
coordinates and starts with exactly the same fresh zero workspace. -/
theorem nativeSourceTerminalOrder_input {m tape : ℕ} (p : ℕ) (ψ : QState m) (a : Qubits tape) :
    Steane.onRegister (nativeSourceTerminalOrder m tape p).toEmbedding
      (withPacket (n := m+tape) (withPacket ψ a) (fun _ : Fin p => false)) =
    withPacket (n := m+p) (Steane.onRegister (coreWire m p) ψ) a := by
  funext x
  let e := (nativeSourceTerminalOrder m tape p).toEmbedding
  have hOutside : Steane.outsideZero e x := fun j hj => (hj ((nativeSourceTerminalOrder m tape p).surjective j)).elim
  have hLive : ((x ∘ e) ∘ coreWire (m+tape) p) ∘ coreWire m tape = (x ∘ coreWire (m+p) tape) ∘ coreWire m p :=
    funext fun j => congrArg x (nativeSourceTerminalOrder_live m tape p j)
  have hTape : ((x ∘ e) ∘ coreWire (m+tape) p) ∘ packetWire m tape = x ∘ packetWire (m+p) tape :=
    funext fun j => congrArg x (nativeSourceTerminalOrder_tape m tape p j)
  have hWork : (x ∘ e) ∘ packetWire (m+tape) p = (x ∘ coreWire (m+p) tape) ∘ packetWire m p :=
    funext fun j => congrArg x (nativeSourceTerminalOrder_work m tape p j)
  have hBlank : Steane.outsideZero (coreWire m p) (x ∘ coreWire (m+p) tape) ↔
      (x ∘ coreWire (m+p) tape) ∘ packetWire m p = (fun _ => false) := by
    constructor
    · intro h
      funext j
      apply h
      rintro ⟨k,hk⟩
      have he := congrArg Fin.val hk
      change k.val = m+j.val at he
      omega
    · intro h j
      induction j using Fin.addCases with
      | left k => exact fun off => (off ⟨k,rfl⟩).elim
      | right k => exact fun _ => congrFun h k
  change Steane.onRegister e (withPacket (n := m+tape) (withPacket ψ a) (fun _ : Fin p => false)) x = _
  simp only [Steane.onRegister,withPacket,hOutside,if_true,hLive,hTape,hWork,hBlank]
  by_cases h : x ∘ packetWire (m+p) tape = a <;>
    by_cases hb : (x ∘ coreWire (m+p) tape) ∘ packetWire m p = (fun _ => false) <;> simp [h,hb]

/-- The protected source coordinates remain literal controls after
placing the separately compiled terminal workspace. -/
theorem nativeSourceTerminalOrder_preserves {m tape p : ℕ} (W : Layered (m+tape+p))
    (hTape : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (coreWire (m+tape) p (packetWire m tape j))) :
    ∀ l ∈ Steane.embedCircuit (nativeSourceTerminalOrder m tape p).toEmbedding W, ∀ g ∈ l, ∀ j,
      historyMixingWire g ≠ some (packetWire (m+p) tape j) := by
  intro l hl g hg j
  rw [← nativeSourceTerminalOrder_tape m tape p j]
  exact nativeSourceProtectedAddress_embed (nativeSourceTerminalOrder m tape p).toEmbedding W _
    (fun l hl g hg => hTape l hl g hg j) l hl g hg

/-- Reordering the workspace of the actual terminal neither changes
its complete Born event nor requires any independent measurement. -/
theorem nativeSourceTerminalOrder_event {m tape p : ℕ} (W : Layered (m+tape+p))
    (accept : Qubits (m+tape+p) → Bool) (ψ : QState m) (a : Qubits tape) :
    let e := (nativeSourceTerminalOrder m tape p).toEmbedding
    (∑ x : Qubits (m+p+tape), if accept (x ∘ e) then
      ‖runLayered (Steane.embedCircuit e W) (withPacket (Steane.onRegister (coreWire m p) ψ) a) x‖^2 else 0) =
      ∑ y : Qubits (m+tape+p), if accept y then
        ‖runLayered W (withPacket (n := m+tape) (withPacket ψ a) (fun _ : Fin p => false)) y‖^2 else 0 := by
  intro e
  rw [← nativeSourceTerminalOrder_input p ψ a,Steane.run_onRegister]
  have hOutside (x : Qubits (m+p+tape)) : Steane.outsideZero e x :=
    fun j hj => (hj ((nativeSourceTerminalOrder m tape p).surjective j)).elim
  simp only [Steane.onRegister,hOutside,if_true]
  let split := Equiv.arrowCongr (nativeSourceTerminalOrder m tape p).symm (Equiv.refl Bool)
  let value (y : Qubits (m+tape+p)) := if accept y then
    ‖runLayered W (withPacket (n := m+tape) (withPacket ψ a) (fun _ : Fin p => false)) y‖^2 else 0
  change (∑ x, value (split x)) = ∑ y, value y
  exact split.sum_comp value

/-- Install the original copied suffix on the common ordered chart,
sharing the actual prover core and reserving separate terminal work. -/
noncomputable def nativeSourceOrderedCopiedTerminal {r m tape p : ℕ}
    (src : Fin r ↪ Fin m) (place : Fin (r+tape) ↪ Fin p) (W : Layered p) : Layered (m+p+tape) :=
  let source := src.trans (coreWire m tape)
  let dst := (coreWire r tape).trans place
  let new := (packetWire r tape).trans place
  Steane.embedCircuit (nativeSourceTerminalOrder m tape p).toEmbedding
    (nativeSourceCopiedTerminal source dst (packetWire m tape) new W)

theorem nativeSourceOrderedCopiedTerminal_valid {r m tape p : ℕ}
    (src : Fin r ↪ Fin m) (place : Fin (r+tape) ↪ Fin p) (W : Layered p)
    (hW : ∀ l ∈ W, LayerOk l) : ∀ l ∈ nativeSourceOrderedCopiedTerminal src place W, LayerOk l := by
  unfold nativeSourceOrderedCopiedTerminal
  apply NativeRoutedLookup.embedCircuit_valid
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeWireGather.circuit_valid _ l h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ hW l h

theorem nativeSourceOrderedCopiedTerminal_size {r m tape p : ℕ}
    (src : Fin r ↪ Fin m) (place : Fin (r+tape) ↪ Fin p) (W : Layered p) :
    numInstr (nativeSourceOrderedCopiedTerminal src place W) ≤ tape+numInstr W := by
  rw [nativeSourceOrderedCopiedTerminal,NativeRoutedLookup.embedCircuit_numInstr]
  exact nativeSourceCopiedTerminal_size _ _ _ _ _

theorem nativeSourceOrderedCopiedTerminal_preserves {r m tape p : ℕ}
    (src : Fin r ↪ Fin m) (place : Fin (r+tape) ↪ Fin p) (W : Layered p) :
    ∀ l ∈ nativeSourceOrderedCopiedTerminal src place W, ∀ g ∈ l, ∀ j,
      historyMixingWire g ≠ some (packetWire (m+p) tape j) := by
  apply nativeSourceTerminalOrder_preserves
  intro l hl g hg j
  exact nativeSourceCopiedTerminal_preserves (src.trans (coreWire m tape)) ((coreWire r tape).trans place)
    (packetWire m tape) ((packetWire r tape).trans place) W (packetWire m tape j) (by
      rintro ⟨k,h⟩
      have he := congrArg Fin.val h
      change (src k).val = m+j.val at he
      have hFit := (src k).isLt
      omega) l hl g hg

/-- The common ordered terminal's exact accepted weight is the
original suffix effect on the source prover's ordered marginal. -/
theorem nativeSourceOrderedCopiedTerminal_event_eq_effect {r m tape p : ℕ}
    (src : Fin r ↪ Fin m) (place : Fin (r+tape) ↪ Fin p) (W : Layered p)
    (accept : Qubits p → Bool) (a : Qubits tape) (ψ : QState m)
    (E : Matrix (Qubits r) (Qubits r) ℂ)
    (hEffect : ∀ φ : QState r, (∑ y : Qubits p, if accept y then
      ‖runLayered W (Steane.onRegister place (withPacket φ a)) y‖^2 else 0) = (quad E φ).re) :
    let source := src.trans (coreWire m tape)
    let dst := (coreWire r tape).trans place
    let e := (nativeSourceTerminalPlacement source dst).trans (nativeSourceTerminalOrder m tape p).toEmbedding
    (∑ x : Qubits (m+p+tape), if accept (x ∘ e) then
      ‖runLayered (nativeSourceOrderedCopiedTerminal src place W) (withPacket (Steane.onRegister (coreWire m p) ψ) a) x‖^2 else 0) =
      (E * referenceMarginal src (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  intro source dst e
  let copy := nativeSourceCopiedTerminal source dst (packetWire m tape) ((packetWire r tape).trans place) W
  let decide (x : Qubits (m+tape+p)) := accept (x ∘ nativeSourceTerminalPlacement source dst)
  have hEvent := nativeSourceTerminalOrder_event copy decide ψ a
  have hBasis (x : Qubits (m+tape)) (hx : withPacket ψ a x ≠ 0) : x ∘ packetWire m tape = a := by
    by_contra h
    exact hx (by simp [withPacket,h])
  have hTerminal := nativeSourceCopiedTerminal_event_eq_effect source place (packetWire m tape) W accept a
    (withPacket ψ a) hBasis E hEffect
  have hEffect' : (E * referenceMarginal source (Matrix.vecMulVec (withPacket ψ a) (star (withPacket ψ a)))).trace.re =
      (E * referenceMarginal src (Matrix.vecMulVec ψ (star ψ))).trace.re := by
    change (E * referenceMarginal (src.trans (coreWire m tape)) _).trace.re = _
    rw [← referenceMarginal_trans,referenceMarginal_withPacket_vecMulVec]
  exact hEvent.trans (hTerminal.trans hEffect')

end QSampVerif.HNTest.NativeLabel
