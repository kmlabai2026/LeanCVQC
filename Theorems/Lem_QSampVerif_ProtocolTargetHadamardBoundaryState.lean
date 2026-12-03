import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalInvariant
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardHistory

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection NativeEvalProgram
open scoped Classical

/-- One prepared physical invariant supplies the exact authenticated
input to the literal Hadamard instrument. Every strict padded outcome
preserves the invariant in the next original live wire chart. -/
theorem targetHadamardBoundary_step {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (hNext : ∀ j, next.place (q,j) = targetHadamardResourceAddress v depth lam C i q hGate (1,j))
    (hKeep : ∀ a ≠ q, ∀ j, next.place (a,j) = chart.place (a,j))
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (resources : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (hWithin : TargetResourceWithin global support)
    (hResource : ∀ g (x y : Qubits ambient), (∀ w ∈ support g, x w = y w) → resources g x = resources g y)
    (φ : QState ambient) (hState : TargetPhysicalBoundary global resources support π i.val chart keys φ)
    (hCount : 2*(3*7^v) ≤ reports) (hSlots : 2*(3*7^v) ≤ gates) :
    let resource := (targetHadamardResourceAddress v depth lam C i q hGate).trans global
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    let command := nativeBellReadEval (pairs := 1) place
    support i = Set.range resource →
    (∀ x, resources i x = encryptedHadamardResource v π first second
      ((ambientPacketBasis resource x).1 0) ((ambientPacketBasis resource x).1 1)) →
    ∃ ξ : (TargetHadamardOutside i q hGate chart global → Bool) → ℂ,
      (∀ x : Qubits ambient, φ x =
        encodeRegister v _ π keys (fun b (_ : Unit) => targetLogicalStateAt lam C i.val b)
          (ambientPacketBasis (chart.place.trans global) x).1 () *
          encryptedHadamardResource v π first second ((ambientPacketBasis resource x).1 0) ((ambientPacketBasis resource x).1 1) *
          ξ (fun w => x w.val)) ∧
      ∀ (raw : BellRecord v) (label : BellLabel), decodeBell v π (keys q) first raw = some label →
        ∀ (hGates : command.circ.flatten.length ≤ gates),
        let record : SharedEvalRecord ambient gates reports := ⟨command,le_rfl,hGates,targetHadamardPaddedReply hCount raw⟩
        let outKeys := Function.update keys q (absorbLogicalFrame π second label.1 label.2)
        TargetPhysicalBoundary global resources support π (i.val+1) next outKeys (sharedEvalCoreStep φ record) := by
  intro resource place command hSupport hCurrent
  obtain ⟨history,hHist,hφ⟩ := hState
  let before := chart.place.trans global
  let cut := targetInstructionRosterBase lam C i.val
  let nextCut := targetInstructionRosterBase lam C (i.val+1)
  let oldFuture := targetActiveFutureWires support i.val
  let later := targetActiveFutureWires support (i.val+1)
  let future := targetRemainingResources resources (i.val+1)
  let wideHistory (x : Qubits ambient) := history (ambientPacketBasis before x).2
  have hCut : cut < nextCut := by
    unfold cut nextCut
    rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag]
    simp [gatePreparationJobs]
  have hOld (w) (hw : w ∈ oldFuture) := targetActiveFutureWires_subset global support hWithin i.val hw
  have hLater (w) (hw : w ∈ later) := targetActiveFutureWires_subset global support hWithin (i.val+1) hw
  have hOldWires (a : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v)) : before a ∉ oldFuture :=
    fun h => targetOlderWire_not_future global (chart.place a) (chart.earlier a.1 a.2) (hOld _ h)
  have hLaterOld : later ⊆ oldFuture := targetActiveFutureWires_antitone support (Nat.le_succ _)
  have hResourceOld (r : Fin 2 × Fin (3*7^v)) : resource r ∈ oldFuture := by
    refine ⟨i,le_rfl,?_⟩
    rw [hSupport]
    exact ⟨r,rfl⟩
  have hResourceLater (r : Fin 2 × Fin (3*7^v)) : resource r ∉ later := by
    intro h
    apply targetOlderWire_not_future global (targetHadamardResourceAddress v depth lam C i q hGate r) ?_ (hLater _ h)
    rw [targetHadamardResourceAddress_job]
    exact hCut
  have hWide (x y : Qubits ambient) (h : ∀ j ∉ oldFuture, x j = y j) : wideHistory x = wideHistory y := by
    apply hHist
    intro j hj
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h j.val hj
  let outside := {j : Fin ambient | j ∉ Set.range before ∧ j ∉ Set.range resource}
  have hOutside (j : Fin ambient) (h : j ∉ oldFuture) (hData : j ∉ Set.range before) : j ∈ outside := by
    refine ⟨hData,?_⟩
    rintro ⟨p,rfl⟩
    exact h (hResourceOld p)
  obtain ⟨reduced,hReduced⟩ := targetHistory_restrict outside wideHistory (fun x y h => by
    apply hHist
    intro j hj
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h j.val (hOutside j.val hj j.2))
  let rest (x : Qubits ambient) := future x * wideHistory x
  obtain ⟨ξ,hξ⟩ := targetHistory_restrict outside rest (fun x y h => by
    apply congrArg₂ (· * ·)
    · apply targetRemainingResources_futureWires resources support hResource
      intro j hj
      apply h j
      constructor
      · rintro ⟨p,rfl⟩
        exact hOldWires p (hLaterOld hj)
      · rintro ⟨p,rfl⟩
        exact hResourceLater p hj
    · exact (hReduced x).trans ((congrArg reduced (funext fun j => h j.val j.2)).trans (hReduced y).symm))
  let plain (x : Qubits ambient) :=
    encodeRegister v _ π keys (fun b (_ : Unit) => targetLogicalStateAt lam C i.val b)
      (ambientPacketBasis before x).1 () * resources i x * wideHistory x
  have hSplit : φ = fun x => future x * plain x := by
    funext x
    rw [hφ]
    change targetRemainingResources resources i.val x * (_ * wideHistory x) = _
    rw [targetRemainingResources_succ]
    dsimp only [plain,future,before]
    ac_rfl
  refine ⟨ξ,?_,?_⟩
  · intro x
    rw [hSplit]
    change future x * plain x = _
    unfold plain
    have hRef : ξ (fun w : TargetHadamardOutside i q hGate chart global => x w.val) = future x * wideHistory x :=
      (hξ x).symm
    rw [hCurrent x,hRef]
    dsimp only [before]
    ac_rfl
  intro raw label hDecode hGates record outKeys
  have hBank (p) : place p ∉ later := by
    obtain ⟨a,ha,he⟩ := targetHadamardLiveBank_beforeNext i q hGate chart global p
    intro h
    have h' := hLater _ h
    rw [← he] at h'
    exact targetOlderWire_not_future global a ha h'
  have hFuture (x y : Qubits ambient) (h : ∀ j ∉ Set.range place, x j = y j) : future x = future y := by
    apply targetRemainingResources_futureWires resources support hResource
    intro j hj
    apply h j
    rintro ⟨p,rfl⟩
    exact hBank p hj
  have hPlain (x y : Qubits ambient) (h : ∀ j ∉ later, x j = y j) : plain x = plain y := by
    have hData : (ambientPacketBasis before x).1 = (ambientPacketBasis before y).1 := by
      funext a b
      rw [ambientPacketBasis_used,ambientPacketBasis_used]
      exact congrArg packetBit (h _ (fun hj => hOldWires (a,finProdFinEquiv b) (hLaterOld hj)))
    have hH : (ambientPacketBasis resource x).1 = (ambientPacketBasis resource y).1 := by
      funext a b
      rw [ambientPacketBasis_used,ambientPacketBasis_used]
      exact congrArg packetBit (h _ (hResourceLater (a,finProdFinEquiv b)))
    unfold plain
    rw [hData,hCurrent x,hCurrent y,hH,hWide x y (fun j hj => h j (fun hk => hj (hLaterOld hk)))]
  let p (x : Qubits ambient) :=
    encodeRegister v _ π keys (fun b (_ : Unit) => targetLogicalStateAt lam C i.val b)
      (ambientPacketBasis before x).1 () * encryptedHadamardResource v π first second
      ((ambientPacketBasis resource x).1 0) ((ambientPacketBasis resource x).1 1) * reduced (fun w => x w.val)
  have hp : p = plain := by
    funext x
    unfold p plain
    rw [hCurrent, hReduced x]
  have hP (x y : Qubits ambient) (h : ∀ j ∉ later, x j = y j) : p x = p y := by
    rw [hp]
    exact hPlain x y h
  obtain ⟨newHistory,hNew,hStep⟩ := targetHadamardHistory_step i q hGate chart next global hNext hKeep π first second keys
    reduced future later raw label hDecode hCount hSlots hBank hFuture hP hGates
  rw [hSplit,← hp]
  exact ⟨newHistory,hNew,hStep⟩

end QSampVerif
