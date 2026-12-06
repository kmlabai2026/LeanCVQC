import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFreshPlacement

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 11900
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open scoped Classical

noncomputable section

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev InitialSlot (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C ⊕ (TargetCCZIndex lam C × Fin 3)

/-- Every original initialized, fresh, or retained root packet has its exact target read wire. -/
def TargetSelectedPhysicalInput.initialPacketWire {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) : InitialSlot lam C × Fin (3*7^v) → Fin ambient
  | (.inl p,u) => input.originalFreshWire (p,u)
  | (.inr (i,r),u) => input.root i (r,u)

private theorem packetBit_encode (b : ZMod 2) : packetBit (decide (b = 1)) = b := by
  fin_cases b
  · change packetBit (decide ((0 : ZMod 2) = 1)) = 0
    simp [packetBit]
  · change packetBit (decide ((1 : ZMod 2) = 1)) = 1
    simp [packetBit]

private theorem targetPhysicalFutureRead_from_cells {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (n i : ℕ) (hFit : i+n ≤ Last lam C)
    (data : targetGateFutureBasis v lam C i n) :
    ∃ cell : ∀ j : Fin (Last lam C), targetGateFreshBasis v lam C j,
      ∀ x : Qubits ambient, (∀ j : Fin (Last lam C), i ≤ j.val → j.val < i+n → targetPhysicalFreshRead input j x = cell j) →
        targetPhysicalFutureRead input x i n hFit = data := by
  induction n generalizing i with
  | zero =>
    refine ⟨fun j => targetPhysicalFreshRead input j (fun _ => false),fun _ _ => ?_⟩
    exact @Subsingleton.elim Unit inferInstance () data
  | succ n ih =>
    let j : Fin (Last lam C) := ⟨i,by omega⟩
    have hFit' : i+1+n ≤ Last lam C := by omega
    change targetGateFreshBasis v lam C i × targetGateFutureBasis v lam C (i+1) n at data
    obtain ⟨rest,hRest⟩ := ih (i+1) hFit' data.2
    let cell (a : Fin (Last lam C)) : targetGateFreshBasis v lam C a :=
      if h : a = j then cast (congrArg (fun b : Fin (Last lam C) => targetGateFreshBasis v lam C b) h.symm) data.1 else rest a
    refine ⟨cell,?_⟩
    intro x hCell
    change (targetPhysicalFreshRead input j x,targetPhysicalFutureRead input x (i+1) n hFit') = data
    apply Prod.ext
    · have hj := hCell j (by change i ≤ i; rfl) (by change i < i+(n+1); omega)
      exact hj.trans (by simp [cell])
    · apply hRest x
      intro a ha ha'
      have he : a ≠ j := fun h => by have := congrArg Fin.val h; change a.val = i at this; omega
      exact (hCell a (by omega) (by omega)).trans (dif_neg he)

private theorem targetCCZInstruction {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C) :
    ∃ a b c : Fin (Width lam C), (compiledTargetWord lam C)[i.val] = .ccz a b c := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h q => exact (i.property ((congrArg PhysicalEmitter.gateTag h).trans rfl)).elim
  | ccz a b c => exact ⟨a,b,c,rfl⟩

/-- Independent physical target packet coordinates realize every word of the chronological initial register. -/
theorem targetPhysicalInitialRead_surjective_of_packetWire {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (hWire : Function.Injective input.initialPacketWire) :
    Function.Surjective (targetPhysicalInitialRead input) := by
  intro z
  obtain ⟨cells,hFuture⟩ := targetPhysicalFutureRead_from_cells input (Last lam C) 0 (by simp) z.2.1
  let had (i : TargetHadamardIndex lam C) : BellRecord v :=
    cast (targetGateFresh_hadamard v i.val (targetHadamardOperand i) (targetHadamardOperand_gate i)) (cells i.val)
  let args (i : TargetCCZIndex lam C) := targetCCZInstruction i
  let CCZ (i : TargetCCZIndex lam C) : TargetCCZGateFreshBasis v :=
    cast (targetGateFresh_ccz v i.val (args i).choose (args i).choose_spec.choose
      (args i).choose_spec.choose_spec.choose (args i).choose_spec.choose_spec.choose_spec) (cells i.val)
  let word (slot : InitialSlot lam C) : Report v := match slot with
    | .inl (.inl (.inl q)) => z.1 q
    | .inl (.inl (.inr (i,false))) => (had i).1
    | .inl (.inl (.inr (i,true))) => (had i).2
    | .inl (.inr (i,b)) => (CCZ i).2 b
    | .inr (i,r) => (CCZ i).1 r
  let read (a : InitialSlot lam C × Fin (3*7^v)) := decide (word a.1 (finProdFinEquiv.symm a.2) = 1)
  let e := Equiv.ofInjective input.initialPacketWire hWire
  let x (w : Fin ambient) := if h : w ∈ Set.range input.initialPacketWire then read (e.symm ⟨w,h⟩) else false
  have hWord (a : InitialSlot lam C) (p : Positions v) :
      packetBit (x (input.initialPacketWire (a,finProdFinEquiv p))) = word a p := by
    have he : e.symm ⟨input.initialPacketWire (a,finProdFinEquiv p),⟨_,rfl⟩⟩ = (a,finProdFinEquiv p) := e.symm_apply_apply _
    unfold x
    rw [dif_pos ⟨_,rfl⟩,he]
    exact (packetBit_encode _).trans (congrArg (word a) (finProdFinEquiv.symm_apply_apply p))
  have hFresh (j : Fin (Last lam C)) : targetPhysicalFreshRead input j x = cells j := by
    cases hGate : (compiledTargetWord lam C)[j] with
    | h q =>
      let i : TargetHadamardIndex lam C := ⟨j,by rw [hGate]; rfl⟩
      let E := Equiv.cast (targetGateFresh_hadamard v j (targetHadamardOperand i) (targetHadamardOperand_gate i))
      apply E.injective
      refine (targetPhysicalFreshRead_hadamard input j x (targetHadamardOperand i) (targetHadamardOperand_gate i)).trans ?_
      exact Prod.ext (funext fun p => hWord (.inl (.inl (.inr (i,false)))) p)
        (funext fun p => hWord (.inl (.inl (.inr (i,true)))) p)
    | ccz a b c =>
      let i : TargetCCZIndex lam C := ⟨j,by simp [hGate,PhysicalEmitter.gateTag]⟩
      let E := Equiv.cast (targetGateFresh_ccz v j (args i).choose (args i).choose_spec.choose
        (args i).choose_spec.choose_spec.choose (args i).choose_spec.choose_spec.choose_spec)
      apply E.injective
      refine (targetPhysicalFreshRead_ccz input j x (args i).choose (args i).choose_spec.choose
        (args i).choose_spec.choose_spec.choose (args i).choose_spec.choose_spec.choose_spec).trans ?_
      exact Prod.ext (funext fun q => funext fun p => hWord (.inr (i,q)) p)
        (funext fun b => funext fun p => hWord (.inl (.inr (i,b))) p)
  refine ⟨x,Prod.ext (funext fun q => funext fun p => hWord (.inl (.inl (.inl q))) p) ?_⟩
  exact Prod.ext (hFuture x (fun i _ _ => hFresh i)) (@Subsingleton.elim Unit inferInstance () z.2.2)

end

end QSampVerif
