import Theorems.Lem_QSampVerif_ProtocolTargetPadAcceptance
import Theorems.Lem_QSampVerif_NativePacketOriginalPadReplay

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

private theorem targetPathDensity_mulVec {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (u : A → ℂ) :
    K * amplitudeDensity u * Kᴴ = amplitudeDensity (K *ᵥ u) := by
  exact physicalConjugation_dyad K u u

/-- At a fixed literal ordinary H response, reindex and average the two
consumed masks from the actual live input and first resource endpoint.
The resulting density retains the original arbitrary prover operation on
its entire answer register and the original surviving encrypted state. -/
theorem targetHadamardNativeOriginalPad_bornPath {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    {ambient : ℕ} (v n cap : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel)
    (step : RoundStep ambient) (msg : Str) (raw : Qubits step.outW.length)
    (hWidth : 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length)
    (chart : HWord v × A ≃ Qubits ambient)
    (G : Matrix (Qubits ambient) (LoadedHadamardBasis v n R) ℂ)
    (ψ : LoadedHadamardBasis v n R → ℂ) (T : Matrix R R ℂ)
    (kept : Fin n → Report v × Report v) :
    let W : Matrix (HWord v × (RegisterBasis v n × R)) (LoadedHadamardBasis v n R) ℂ :=
      preparePhysicalBellRead v 1 (Equiv.refl _) (loadedHadamardPreparation v n i R)
    let U : Matrix (HWord v × (RegisterBasis v n × R)) (LoadedHadamardBasis v n R) ℂ :=
      preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R)
    let frame := Function.update (fun _ : Fin n => (false,false)) i b
    let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
    let P := packetBankPadMatrix π (padComponents _ ∘ kept) ⊗ₖ T
    let prep := ((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ (P * Fᴴ)) *ᵥ (U *ᵥ ψ)
    let e := targetHadamardOriginalPadEquiv v π i b
    let select := targetHadamardNativeSelector v cap (reports := step.outW.length)
    let accept := strictBellWords v 1 π (fun _ => b)
    let K := answerOperator step msg raw
    let outer := (G * Wᴴ).submatrix chart id
    (Fintype.card (HWord v × HWord v) : ℂ)⁻¹ •
      (∑ p : HWord v × HWord v,
        let input := e.symm (kept,p)
        let old := padComponents _ ∘ input.1
        let left := padComponents _ input.2.1
        let right := padComponents _ input.2.2
        let orig := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
        if decodeBell v π (old i) left
            (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0) = some b then
          amplitudeDensity (K *ᵥ (G *ᵥ (orig *ᵥ ψ))) else 0) =
    ∑ q : HWord v × HWord v, ∑ y ∈ accept,
      let M := measuredPauliCoeff (nativePacketRawRound step select msg chart raw * outer)
      amplitudeDensity (M q *ᵥ fun c => prep (y+q.1,c)) := by
  intro W U frame F P prep e select accept K outer
  have hOuter : outer.submatrix chart.symm id = G * Wᴴ := by
    ext x z
    change (G * Wᴴ) (chart (chart.symm x)) z = _
    rw [Equiv.apply_symm_apply]
  have hW : Wᴴ * W = 1 := by
    let prepared := loadedHadamardPreparation v n i R
    have hLoad := loadedHadamardPreparation_unitary (Ref := R) v n i
    have hRead := (preparePhysicalBellRead_unitary v 1 (Equiv.refl _) prepared (by
        constructor
        · ext a c
          have h := congrArg (fun D => D a c) hLoad.1
          by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
        · ext a c
          have h := congrArg (fun D => D a c) hLoad.2
          by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h)).1
    ext a c
    have h := congrArg (fun D => D a c) hRead
    by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
  have hStep (p : HWord v × HWord v) :
      let input := e.symm (kept,p)
      let old := padComponents _ ∘ input.1
      let left := padComponents _ input.2.1
      let right := padComponents _ input.2.2
      let orig := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
      (if decodeBell v π (old i) left
          (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0) = some b then
        amplitudeDensity (K *ᵥ (G *ᵥ (orig *ᵥ ψ))) else 0) =
      if select raw+p.1 ∈ accept then
        amplitudeDensity ((K * (G * Wᴴ) * nativePacketInputPad p) *ᵥ prep) else 0 := by
    intro input old left right orig
    have hE : e input = (kept,p) := e.apply_symm_apply _
    have hPad : (physicalBellWordPad v 1 (fun _ => old i) (fun _ => left)) = p :=
      (targetHadamardOriginalPadEquiv_measured v π i b input.1 input.2.1 input.2.2).symm.trans (congrArg Prod.snd hE)
    have hKeys : Function.update old i (absorbLogicalFrame π right b.1 b.2) = padComponents _ ∘ kept :=
      (targetHadamardOriginalPadEquiv_live v π i b input.1 input.2.1 input.2.2).symm.trans
        (congrArg (fun z => padComponents _ ∘ z.1) hE)
    have hAccept := targetHadamardOriginalPadEquiv_accept v cap π i b input.1 input.2.1 input.2.2 raw hWidth
    dsimp only at hAccept
    have hA : (select raw+p.1 ∈ accept) ↔ decodeBell v π (old i) left
        (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0) = some b := by
      rw [if_pos hWidth] at hAccept
      rwa [show targetHadamardOriginalPadEquiv v π i b (input.1,input.2.1,input.2.2) = (kept,p) from hE] at hAccept
    rw [if_congr hA.symm rfl rfl]
    by_cases h : select raw+p.1 ∈ accept
    · rw [if_pos h,if_pos h]
      obtain ⟨z,hZ⟩ := targetHadamardNativeOriginalPad_transport v n π i left right old b T
      change W * orig = PauliBinary.sign z •
        ((wordPadMatrix (physicalBellWordPad v 1 (fun _ => old i) (fun _ => left)) ⊗ₖ
          (packetBankPadMatrix π (Function.update old i (absorbLogicalFrame π right b.1 b.2)) ⊗ₖ T)) *
          (((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ Fᴴ) * U)) at hZ
      rw [hPad,hKeys] at hZ
      have hZ' : W * orig = PauliBinary.sign z •
          ((nativePacketInputPad p * ((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ (P * Fᴴ))) * U) := by
        rw [hZ,nativePacketInputPad_tensor]
        congr 1
        rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one]
      have hOrig : orig = PauliBinary.sign z •
          (Wᴴ * ((nativePacketInputPad p * ((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ (P * Fᴴ))) * U)) := by
        calc
          _ = Wᴴ * (W * orig) := by rw [← Matrix.mul_assoc,hW,Matrix.one_mul]
          _ = _ := by rw [hZ',Matrix.mul_smul]
      rw [hOrig,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_smul,amplitudeDensity_sign]
      simp only [← Matrix.mulVec_mulVec,prep]
    · rw [if_neg h,if_neg h]
  simp only [hStep]
  have hTwirl := nativePacketRawRound_originalPad_twirl step select msg chart outer raw accept (amplitudeDensity prep)
  dsimp only at hTwirl
  rw [hOuter] at hTwirl
  simp only [targetPathDensity_mulVec] at hTwirl
  rw [hTwirl]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro y _
  rw [nativePacketDecodedPauliBranch_apply,amplitudeDensity_sign]

end QSampVerif
