import Theorems.Lem_QSampVerif_MBQCSharedRecords
import Theorems.Lem_QSampVerif_MBQCCopyStart

set_option autoImplicit false

namespace QSampVerif.MBQCRecordedCopy

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

def terminalAddress (d : MBQCDimensions) (h : 0 < d.2) : Fin d.1 ↪ Fin d.coreWidth :=
  MBQCNativeTerminal.address (MBQCQuantumGrid.affine d.1 d.2) ⟨d.2-1,by omega⟩

/-- The normalized keyed preparation of a real copy, expressed on its
public row count. The gate slots may depend on the private tape. -/
def fixedTarget {n : ℕ} (d : MBQCDimensions) (hRows : n+2 = d.1) (B : MBQCCopyReplay)
    (gates : List (Option (Instr n))) : QState d.1 :=
  fun x => (terminalPauli (fun r : Fin (n+2) => B.outputKey d.2 r.val) *ᵥ
    runLayered (brickworkPaddedCircuit (gates.map Option.toList)) (plusRows (n+2))) (x ∘ Fin.cast hRows)

/-- The local replay of any real fixed-size slot table gives a product
of its keyed output and a physical factor supported off that output. -/
theorem affine_fixed_output {n : ℕ} (d : MBQCDimensions) (B : MBQCCopyReplay) (hRows : B.rows = d.1)
    (gates : List (Option (Instr n))) (hD : d = (fixedGateSlotCopyPlan gates none).dimensions)
    (hChoice : B.choice = (fixedGateSlotCopyPlan gates none).choice)
    (ket : Fin d.coreWidth → Bool → ℂ)
    (hData : ∀ r c, ket ((MBQCQuantumGrid.affine d.1 d.2).data (r,c)) = MBQCRealTrajectory.freshKet B r c)
    (hWork : ∀ r c j, ket ((MBQCQuantumGrid.affine d.1 d.2).work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    let hC : 0 < d.2 := by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan]
    let hN : n+2 = d.1 := by rw [hD]; rfl
    let L := MBQCQuantumGrid.affine d.1 d.2
    let out := terminalAddress d hC
    let result := fixedTarget d hN B gates
    let measured := (edgeRecords L B).foldl replayRecord (TrapCopy.wireProduct ket)
    let done := (terminalRecords L B ⟨d.2-1,by omega⟩).foldl replayRecord measured
    bornWeight result = 1 ∧ ∃ discard : QState d.coreWidth,
      (∀ x, done x = result (x ∘ out) * discard x) ∧
      (∀ x y : Qubits d.coreWidth, (∀ q, q ∉ Set.range out → x q = y q) → discard x = discard y) := by
  subst d
  let p := fixedGateSlotCopyPlan gates none
  let cols := p.shape.columns
  let hC : 0 < cols := by simp [cols,p,fixedGateSlotCopyPlan]
  let L := MBQCQuantumGrid.affine (n+2) cols
  obtain ⟨hReady,hInput⟩ := real_start L B hC ket hData hWork
  have h := fixedSlot_outputFactor gates L B hRows hChoice ket (plusRows (n+2)) (plusRows_normalized _) hReady
  obtain ⟨hNorm,discard,hDiscard,hPassive⟩ := h
  let finish (ψ : QState (MBQCQuantumGrid.width (n+2) cols)) :=
    (terminalRecords L B ⟨cols-1,by omega⟩).foldl replayRecord ((edgeRecords L B).foldl replayRecord ψ)
  refine ⟨hNorm,discard,fun x => ?_,hPassive⟩
  exact (congrFun (congrArg finish hInput) x).trans (hDiscard x)

end

end QSampVerif.MBQCRecordedCopy
