import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalTerminalRows
import Theorems.Lem_QSampVerif_ProtocolTargetFirstHighPacket

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Start (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length
private abbrev Label (n : ℕ) := NativeMeasuredWord n × NativeMeasuredWord n

private theorem targetTerminalFault_descriptor (lam : ℕ) (C : TargetCircuit) (j : Fin C.outW.length) :
    (targetReadRounds lam C)[Start lam C+j.val]? = some (.terminalZ j.val) :=
  targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm j)

private theorem targetTerminalFault_width (v lam : ℕ) (C : TargetCircuit) (j : Fin C.outW.length) :
    targetReadPadWidth v lam C (Start lam C+j.val) = (NativeUseGroup.direct 1).width v :=
  congrArg (targetRoundPadWidth v) (targetTerminalFault_descriptor lam C j)

private theorem castNativeLabel_fst {n r : ℕ} (e : n = r) (q : Label n) :
    ((Equiv.cast (congrArg Label e)) q).1 = (Equiv.cast (congrArg NativeMeasuredWord e)) q.1 := by
  cases e
  rfl

private theorem castNativeWord_cancel {n r : ℕ} (e : n = r) (w : NativeMeasuredWord n) :
    Equiv.cast (congrArg NativeMeasuredWord e.symm) (Equiv.cast (congrArg NativeMeasuredWord e) w) = w := by
  cases e
  rfl

private theorem targetTerminalReadPacketEquiv_fault (v lam : ℕ) (C : TargetCircuit)
    (j : Fin C.outW.length) (w : NativeMeasuredWord (targetReadPadWidth v lam C (Start lam C+j.val))) :
    targetTerminalReadPacketEquiv v lam C j w =
      (useReportWord v).symm (Equiv.cast (congrArg NativeMeasuredWord (targetTerminalFault_width v lam C j)) w) := by
  apply (targetTerminalReadPacketEquiv v lam C j).symm.injective
  rw [Equiv.symm_apply_apply,targetTerminalReadPacketEquiv_symm_table,Equiv.apply_symm_apply]
  exact (castNativeWord_cancel (targetTerminalFault_width v lam C j) w).symm

/-- Flattening the terminal label tape retains the exact checked
support of the original direct Z packet at each absolute cut. -/
theorem targetTerminalFaultLabels {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v))
    (q : ∀ j : Fin C.outW.length, Label (targetReadPadWidth v lam C (Start lam C+j.val)))
    (j : Fin C.outW.length) :
    let k := Start lam C+j.val
    let desc := (targetReadRounds lam C)[k]?
    let flat := (targetTerminalReadWord v lam C (fun t => (q t).1),
      targetTerminalReadWord v lam C (fun t => (q t).2))
    let fault := nativeTerminalPauliErrors v C.outW.length flat j
    (targetRoundLowWeight v desc (q j) ↔ (MeasurementBasis.z.flipSupport fault).card < 3^v) ∧
    (targetRoundAvoidsTraps v π desc (q j) ↔
      (MeasurementBasis.z.flipSupport fault).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) := by
  intro k desc flat fault
  let e := targetTerminalFault_descriptor lam C j
  let Q := Equiv.cast (congrArg Label (targetTerminalFault_width v lam C j)) (q j)
  have hl : targetRoundLowWeight v desc (q j) ↔ nativeUseGroupLowWeight v (.direct 1) Q := by
    have h (d : Option TargetReadRound) (hd : d = some (.terminalZ j.val))
        (a : Label (targetRoundPadWidth v d)) :
        targetRoundLowWeight v d a ↔ nativeUseGroupLowWeight v (.direct 1)
          (Equiv.cast (congrArg (Label ∘ targetRoundPadWidth v) hd) a) := by
      cases hd
      exact targetRoundLowWeight_iff_group v (.terminalZ j.val) a
    exact h desc e (q j)
  have ht : targetRoundAvoidsTraps v π desc (q j) ↔ nativeUseGroupAvoidsTrap v π (.direct 1) Q := by
    have h (d : Option TargetReadRound) (hd : d = some (.terminalZ j.val))
        (a : Label (targetRoundPadWidth v d)) :
        targetRoundAvoidsTraps v π d a ↔ nativeUseGroupAvoidsTrap v π (.direct 1)
          (Equiv.cast (congrArg (Label ∘ targetRoundPadWidth v) hd) a) := by
      cases hd
      exact targetRoundAvoidsTraps_iff_group v π (.terminalZ j.val) a
    exact h desc e (q j)
  have hBasis : nativeUseFaultBasis (.direct 1) () = MeasurementBasis.z := by
    change (if (1 : Fin 3) = 0 then MeasurementBasis.x else MeasurementBasis.z) = _
    exact if_neg (by omega)
  have hx : MeasurementBasis.z.flipMask fault =
      (nativeUseFaultBasis (.direct 1) ()).flipMask (nativeUseFaultPacket v (.direct 1) Q ()) := by
    change nativeTerminalPauliReport v C.outW.length
      (targetTerminalReadWord v lam C (fun t => (q t).1)) j = _
    simp only [targetTerminalReadWord_packet]
    rw [targetTerminalReadPacketEquiv_fault,nativeUseDirectFault_flipMask]
    exact congrArg (useReportWord v).symm (castNativeLabel_fst (targetTerminalFault_width v lam C j) (q j)).symm
  have hs : (nativeUseFaultBasis (.direct 1) ()).flipSupport (nativeUseFaultPacket v (.direct 1) Q ()) =
      MeasurementBasis.z.flipSupport fault := by
    unfold MeasurementBasis.flipSupport
    rw [hx]
  constructor
  · rw [hl,nativeUseGroupLowWeight]
    constructor
    · intro h
      exact hs ▸ h ()
    · intro h i
      cases i
      exact hs.symm ▸ h
  · rw [ht,nativeUseGroupAvoidsTrap]
    constructor
    · intro h
      have hu := h ()
      rwa [hs,hBasis] at hu
    · intro h i
      cases i
      rwa [hs,hBasis]

end QSampVerif
