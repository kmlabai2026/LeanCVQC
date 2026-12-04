import Theorems.Lem_QSampVerif_ProtocolTargetGateBasis
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPauliChronology
import Theorems.Lem_QSampVerif_NativePacketTransportChart

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- The original H pad transport in next-gate coordinates, preserving its
unchanged future and retired reference. -/
theorem targetGateHadamardMaskTransport {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h r)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v (Width lam C))
    (p₀ p₁ : Pad (Positions v)) (b : BellLabel)
    (T : Matrix (TargetGateOutside v lam C R i) (TargetGateOutside v lam C R i) ℂ) :
    let Ref := TargetGateOutside v lam C R i
    let Before := TargetGateBoundaryBasis v lam C R i
    let After := TargetGateBoundaryBasis v lam C R (i.val+1)
    let e₀ := targetGateHadamardInput R i r hGate
    let e₁ := (targetGateHadamardOutput R i r hGate).symm
    let H := loadedHadamardPreparation v (Width lam C) r Ref
    let W := preparePhysicalBellRead v 1 (Equiv.refl _) H
    let frame := Function.update (fun _ : Fin (Width lam C) => (false,false)) r b
    let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
    let U := ((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ Fᴴ) * preparePhysicalBellRead v 1 π H
    let P := packetPairPadMatrix v π p₀ p₁ ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
    let key := Function.update old r (absorbLogicalFrame π p₁ b.1 b.2)
    let Q := packetBankPadMatrix π key ⊗ₖ T
    let pad := physicalBellWordPad v 1 (fun _ => old r) (fun _ => p₀)
    let rows : HWord v × After ≃ HWord v × (RegisterBasis v (Width lam C) × Ref) :=
      (Equiv.refl _).prodCongr e₁
    let W' : Matrix (HWord v × After) Before ℂ := W.submatrix rows e₀
    let U' : Matrix (HWord v × After) Before ℂ := U.submatrix rows e₀
    ∃ phase : ZMod 2, W' * P.submatrix e₀ e₀ = PauliBinary.sign phase •
      ((wordPadMatrix pad ⊗ₖ Q.submatrix e₁ e₁) * U') := by
  intro Ref Before After e₀ e₁ H W frame F U P key Q pad rows W' U'
  obtain ⟨phase,hPhase⟩ := targetHadamardNativeOriginalPad_transport v (Width lam C) π r p₀ p₁ old b T
  exact ⟨phase,nativePacketPadTransport_reindex e₀ e₁ W U P Q pad phase hPhase⟩

/-- The ten-read CCZ window has the adjacent whole-gate basis at both
ends and its exact local native loaded basis at every internal cut. -/
def TargetCCZGateWindowBasis {lam : ℕ} {C : TargetCircuit} (v : ℕ) (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (operand : Fin 3 ↪ Fin (Width lam C))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (j : ℕ) : Type :=
  if j = 0 then TargetGateBoundaryBasis v lam C R i
  else if j = 10 then TargetGateBoundaryBasis v lam C R (i.val+1)
  else TargetCCZPauliRegister v split tracks (TargetCCZGateOutside v lam C R i operand) j

noncomputable def targetCCZGateWindowEquiv {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz x y z)
    (operand : Fin 3 ↪ Fin (Width lam C)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (j : ℕ) :
    TargetCCZGateWindowBasis v R i operand split tracks j ≃
      TargetCCZPauliRegister v split tracks (TargetCCZGateOutside v lam C R i operand) j := by
  by_cases h₀ : j = 0
  · subst j
    rw [TargetCCZGateWindowBasis,if_pos rfl]
    change _ ≃ NativeUseRegister v split tracks 0 (TargetCCZGateOutside v lam C R i operand)
    exact targetGateCCZInput R i x y z hGate operand split tracks selected
  by_cases h₁ : j = 10
  · subst j
    rw [TargetCCZGateWindowBasis,if_neg h₀,if_pos rfl]
    change _ ≃ NativeUseRegister v split tracks 10 (TargetCCZGateOutside v lam C R i operand)
    exact (targetGateCCZOutput R i x y z hGate operand split tracks).symm
  simp only [TargetCCZGateWindowBasis,if_neg h₀,if_neg h₁]
  exact Equiv.refl _

noncomputable instance targetCCZGateWindowFintype {lam : ℕ} {C : TargetCircuit} (v : ℕ) (R : Type) [Fintype R]
    (i : Fin (compiledTargetWord lam C).length) (operand : Fin 3 ↪ Fin (Width lam C))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (j : ℕ) :
    Fintype (TargetCCZGateWindowBasis v R i operand split tracks j) := by
  unfold TargetCCZGateWindowBasis
  split <;> try infer_instance
  split <;> infer_instance

/-- Each original CCZ local preparation and its terminal pad can be
carried directly between the adjacent compiled gate basis types. -/
theorem targetCCZGateWindowMaskTransport {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz x y z)
    (operand : Fin 3 ↪ Fin (Width lam C)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v)
    (T : Matrix (TargetCCZGateOutside v lam C R i operand) (TargetCCZGateOutside v lam C R i operand) ℂ) :
    let Ref := TargetCCZGateOutside v lam C R i operand
    letI : Fintype Ref := targetCCZGateOutsideFintype v R i operand
    let B := TargetCCZGateWindowBasis v R i operand split tracks
    let m := nativeUseLayerGroupWidth v
    let e := targetCCZGateWindowEquiv R i x y z hGate operand split tracks selected
    let W (j : ℕ) := (targetCCZPauliPrepareAt (R := Ref) v split tracks j).submatrix ((Equiv.refl _).prodCongr (e (j+1))) (e j)
    let U (j : ℕ) := (targetCCZPauliClearAt (R := Ref) v split tracks π b j).submatrix ((Equiv.refl _).prodCongr (e (j+1))) (e j)
    let E := (targetCCZPauliPadTapeEquiv split tracks π b) p
    let P (j : ℕ) := (targetCCZPauliPadAt split tracks π b p T j).submatrix (e j) (e j)
    let Q (j : ℕ) := (targetCCZPauliFinalPadAt split tracks π E.1 E.2.2 T j).submatrix (e j) (e j)
    (∀ j < 10, (W j)ᴴ * W j = 1) ∧ loadedPadTransportAlong m B W U P Q 0 10 E.2.1 := by
  intro Ref B m e W U E P Q
  refine ⟨fun j hj => ?_,?_⟩
  · exact nativePacketPreparation_reindex_isometry (e j) (e (j+1)) _
      (targetCCZPauliPrepareAt_unitary (R := Ref) v split tracks j hj)
  · exact nativePacketPadTransportAlong_reindex m e _ _ _ _ 0 10 E.2.1
      (targetCCZPauliPadTransportAlong split tracks π b p T)

end QSampVerif
