import Theorems.Lem_QSampVerif_ProtocolTargetCCZActiveGeometry
import Theorems.Lem_QSampVerif_AuthenticatedSelectedTrace
import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- The reference for the local injection retains every other logical data
packet in its original physical basis, plus the surrounding reference. -/
def targetCCZRegisterReference {Ref : Type*} {v logical ambient : ℕ}
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range place)
    (memory : AmbientPacketReference place → Ref) (r : AmbientPacketReference place) :
    (OutsideSelection operand → Report v) × Ref :=
  (fun i p => packetBit (r ⟨before (i.val,finProdFinEquiv p),hOutside i _⟩),memory r)

private theorem targetCCZFocus_replace {Ref : Type*} {v logical : ℕ} (operand : Fin 3 ↪ Fin logical)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v logical) (next : RegisterKeys v 3)
    (ψ : Qubits logical → Ref → ℂ) :
    focusSelectedRegister operand π (LivePreparedRoster.replaceKeys operand old next) ψ =
      focusSelectedRegister operand π old ψ := by
  funext b r
  unfold focusSelectedRegister
  have h (i : OutsideSelection operand) : LivePreparedRoster.replaceKeys operand old next i.val = old i.val :=
    LivePreparedRoster.replaceKeys_kept operand old next i.val (fun j he => i.2 ⟨j,he⟩)
  simp only [h]

/-- The input and output of the original target CCZ local bank rejoin the
full live-register encoding. Only the three selected physical addresses
and masks move, and the resulting gate is on the original logical slots. -/
theorem targetCCZWholeRegister_basis {Ref : Type*} {v logical ambient : ℕ}
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before after : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical) (chosen : Fin 3 → Bool)
    (hInput : ∀ (i : Fin 3) j, place (useBankPacketIndex (.inl ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr i))),j) = before (operand i,j))
    (hOutput : ∀ (i : Fin 3) j, place (useBankPacketIndex (useBankWorkingRole chosen 10 i),j) = after (operand i,j))
    (hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range place)
    (hKeep : ∀ i : OutsideSelection operand, ∀ j, after (i.val,j) = before (i.val,j))
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v logical) (next : RegisterKeys v 3)
    (ψ : Qubits logical → Ref → ℂ) (memory : AmbientPacketReference place → Ref) (x : Qubits ambient) :
    let bank := ambientPacketBasis place x
    let r := targetCCZRegisterReference place before operand hOutside memory
    let localInput (z : Qubits 3) (t : AmbientPacketReference place) := focusSelectedRegister operand π old ψ z (r t)
    let data (i : Fin 3) := bank.1 (useBankPacketIndex (.inl ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr i))))
    let work (i : Fin 3) := bank.1 (useBankPacketIndex (useBankWorkingRole chosen 10 i))
    let keys := LivePreparedRoster.replaceKeys operand old next
    (encodeRegister v logical π old ψ (ambientPacketBasis before x).1 (memory bank.2) =
      encodeRegister v 3 π (old ∘ operand) localInput data bank.2) ∧
    (encodeRegister v logical π keys (logicalInstruction (.ccz (operand 0) (operand 1) (operand 2)) ψ)
      (ambientPacketBasis after x).1 (memory bank.2) =
        encodeRegister v 3 π next (logicalInstruction (.ccz 0 1 2) localInput) work bank.2) := by
  intro bank r localInput data work keys
  have hData : (ambientPacketBasis before x).1 ∘ operand = data := by
    funext i p
    change (ambientPacketBasis before x).1 (operand i) p = bank.1 _ p
    rw [ambientPacketBasis_used,show bank.1 _ p = _ from ambientPacketBasis_used place x _ p,hInput]
  have hWork : (ambientPacketBasis after x).1 ∘ operand = work := by
    funext i p
    change (ambientPacketBasis after x).1 (operand i) p = bank.1 _ p
    rw [ambientPacketBasis_used,show bank.1 _ p = _ from ambientPacketBasis_used place x _ p,hOutput]
  have hRef : (fun i : OutsideSelection operand => (ambientPacketBasis before x).1 i.val) = (r bank.2).1 := by
    funext i p
    rw [ambientPacketBasis_used]
    let j := finProdFinEquiv p
    have h := ambientPacketBasis_unused place x ⟨before (i.val,j),hOutside i j⟩
    exact (congrArg packetBit h).symm
  have hRefAfter : (fun i : OutsideSelection operand => (ambientPacketBasis after x).1 i.val) = (r bank.2).1 := by
    rw [← hRef]
    funext i p
    rw [ambientPacketBasis_used,ambientPacketBasis_used,hKeep]
  have hMem : (r bank.2).2 = memory bank.2 := rfl
  constructor
  · rw [encodeRegister_select operand,hData,hRef,← hMem,Prod.eta]
    rfl
  · have hKeys : keys ∘ operand = next := funext fun i => LivePreparedRoster.replaceKeys_written operand old next i
    rw [encodeRegister_select operand,hKeys,hWork,hRefAfter,← hMem,Prod.eta]
    rw [targetCCZFocus_replace,focusSelectedRegister_ccz]
    rfl

end QSampVerif
