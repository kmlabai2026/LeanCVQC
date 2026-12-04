import Theorems.Lem_QSampVerif_NativePacketAbsoluteWords
import Theorems.Lem_QSampVerif_ProtocolTargetClearGateTrap
import Theorems.Lem_QSampVerif_ProtocolTargetClearTerminalMass

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- The strict clear factor of the complete original target history
vanishes if its earliest high-weight packet flips a checked trap. The
argument covers the same gate and terminal rows as the physical twirl. -/
theorem targetChronologicalClearMass_firstHighTrap {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : ∀ j, Word (targetReadPadWidth v lam C) j × Word (targetReadPadWidth v lam C) j)
    (first : Fin (targetReadRounds lam C).length) (fault : NativePacketHighRead v)
    (hFirst : targetEarliestHighPacket v lam C (fun j => q j) = some (first,fault))
    (hTrap : ¬fault.support.map π.symm.toEmbedding ⊆ fault.basis.unchecked) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : Word m j) := path.accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let tape := futureUseMasksEquiv m 0 count (fun j => q (0+j.val))
    (∑ y : FutureUseOutcomes m select accept 0 count,
      nativePlainMass (loadedSuffixPlain m B U select accept 0 count tape y ψ₀)) = 0 := by
  intro B m count path select accept U ψ₀ tape
  let k := Start lam C
  by_cases hg : first.val < k
  · apply Finset.sum_eq_zero
    intro y _
    obtain ⟨Y,hY,hRow⟩ := loadedSuffixPlain_absoluteWords m U select accept count q y ψ₀
    have hZero := targetClearTimeline_firstGateTrapZero R hOut π split tracks b output orders hOrder aux ξ₀
      q Y hY first fault hFirst hg hTrap
    change loadedClearTimeline U (fun j => Y j+(q j).1) ψ₀ count = 0 at hZero
    rw [hRow,show physicalReadPathEnd 0 count = count by rw [physicalReadPathEnd_eq_add,Nat.zero_add],hZero]
    simp [nativePlainMass]
  · have hk : k ≤ first.val := Nat.le_of_not_gt hg
    have hc : count = k+C.outW.length := by
      change (targetReadRounds lam C).length = _
      rw [targetReadRounds_length_eq,targetTerminalWires_length]
    have hIndex : first.val-k < C.outW.length := by
      have hLast : first.val < count := first.isLt
      omega
    let j : Fin C.outW.length := ⟨first.val-k,hIndex⟩
    have hAt : k+j.val = first.val := Nat.add_sub_of_le hk
    have hLow (a : ℕ) (ha : a < k) : targetRoundLowWeight v ((targetReadRounds lam C)[a]?) (q a) :=
      targetEarliestHighPacket_before v lam C (fun z => q z) first fault hFirst
        ⟨a,(ha.trans_le hk).trans first.isLt⟩ (ha.trans_le hk)
    have hHit : ¬targetRoundAvoidsTraps v π ((targetReadRounds lam C)[k+j.val]?) (q (k+j.val)) :=
      hAt.symm ▸ targetEarliestHighPacket_trap v lam C (fun a => q a) first fault hFirst π hTrap
    exact (targetChronologicalClearTerminalMass R hOut π split tracks cap b output step msg raw
      orders hOrder aux ξ₀ q hLow).2 j hHit

end QSampVerif
