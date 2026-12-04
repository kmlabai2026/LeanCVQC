import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedGate
import Theorems.Lem_QSampVerif_CCZNativeLowWeightHadamardSlice
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardClearStep

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

private theorem matrix_identity_reference_apply {A B R : Type*} [Fintype B] [Fintype R] [DecidableEq R]
    (M : Matrix A B ℂ) (ψ : B × R → ℂ) (a : A) (r : R) :
    (((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) (a,r)) = ∑ b, M a b * ψ (b,r) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,mul_ite,mul_zero,mul_one,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

noncomputable def targetClearHadamardFrame (v n : ℕ) (i : Fin n) (b : BellLabel) :
    Matrix (RegisterBasis v n) (RegisterBasis v n) ℂ :=
  let frame := Function.update (fun _ : Fin n => (false,false)) i b
  packetBankPadMatrix (Equiv.refl (Positions v)) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩)

/-- One arbitrary clear hadamard row consumes the real prepared H pair,
uses its original shifted read word, and removes the decoded frame. -/
noncomputable def targetClearLoadedHadamardRow {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) (w : HWord v)
    (ψ : RegisterBasis v n × R → ℂ) : RegisterBasis v n × R → ℂ :=
  let φ (s : LoadedHadamardBasis v n R) :=
    ψ s.2 * encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2
  let output := preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ φ
  ((targetClearHadamardFrame v n i b)ᴴ ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ fun z => output (w,z)

private theorem targetClearPhysicalHadamard_mulRef {R S : Type*}
    (v n : ℕ) (i : Fin n) (w : BellRecord v) (project : R → S) (f : R → ℂ)
    (φ : RegisterBasis v n × S → ℂ) (a : RegisterBasis v n) (r : R) :
    physicalHadamardAt v n (Equiv.refl _) i ⟨0,0⟩ ⟨0,0⟩ w
        (fun live ref => f ref * φ (live,project ref)) a r =
      f r * physicalHadamardAt v n (Equiv.refl _) i ⟨0,0⟩ ⟨0,0⟩ w (fun live ref => φ (live,ref)) a (project r) := by
  unfold physicalHadamardAt TrapCode.fourier
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The exact original H row leaves an arbitrary untouched spectator
amplitude outside its physical read and decoded output frame. -/
theorem targetClearLoadedHadamardRow_mulRef {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) (w : HWord v)
    (project : R → S) (f : R → ℂ) (ψ : RegisterBasis v n × S → ℂ)
    (a : RegisterBasis v n) (r : R) :
    targetClearLoadedHadamardRow v n π i b w (fun x => f x.2 * ψ (x.1,project x.2)) (a,r) =
      f r * targetClearLoadedHadamardRow v n π i b w ψ (a,project r) := by
  unfold targetClearLoadedHadamardRow
  simp only [matrix_identity_reference_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hR := loadedHadamardPhysicalRead_apply v n π i
    (fun a r => f r * ψ (a,project r)) w t r
  have hS := loadedHadamardPhysicalRead_apply v n π i
    (fun a r => ψ (a,r)) w t (project r)
  change _ = _ at hR hS
  rw [hR,hS,targetClearPhysicalHadamard_mulRef v n i _ project f ψ]
  exact mul_left_comm _ _ _

/-- All compatible shifted H rows and their strict Bell refinements
have total mass at most the arbitrary incoming clear column. -/
theorem targetClearLoadedHadamardRow_strictMass_le {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (q : HWord v)
    (ψ : RegisterBasis v n × R → ℂ) :
    (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b),
      nativePlainMass (targetClearLoadedHadamardRow v n π i b (y+q) ψ)) ≤ nativePlainMass ψ := by
  let resource (r : BellRecord v) := encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ r.1 r.2
  let φ (z : LoadedHadamardBasis v n R) := ψ z.2 * resource z.1
  let P := loadedHadamardPreparation v n i R
  let W := preparePhysicalBellRead v 1 π P
  let u := W *ᵥ φ
  let frame (b : BellLabel) := targetClearHadamardFrame v n i b ⊗ₖ (1 : Matrix R R ℂ)
  let read (b : BellLabel) := ((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ (frame b)ᴴ) *ᵥ u
  have hRow (b : BellLabel) (w : HWord v) :
      targetClearLoadedHadamardRow v n π i b w ψ = fun r => read b (w,r) := by
    unfold targetClearLoadedHadamardRow read
    rw [nativePacket_row_tensor]
    simp only [frame,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
    rfl
  have hSum := targetHadamardDecodedRow_refinementMass_le v n π i u q
  change (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b),
    nativePlainMass (fun c => read b (y+q,c))) ≤ nativePlainMass u at hSum
  simp only [hRow]
  refine hSum.trans ?_
  have hUnit := loadedHadamardPreparation_unitary (Ref := R) v n i
  have hW : Wᴴ * W = 1 := by
    refine (preparePhysicalBellRead_unitary v 1 π P ?_).1
    constructor
    · ext a b
      have h := congrArg (fun D => D a b) hUnit.1
      by_cases e : a = b <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
    · ext a b
      have h := congrArg (fun D => D a b) hUnit.2
      by_cases e : a = b <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
  have hR : nativePlainMass resource = 1 := by
    have hRead (r : Report v) : rawZIndex (Equiv.refl (Positions v)) ⟨0,0⟩ r = r := by
      funext j
      simp [rawZIndex]
    have hZero (r : BellRecord v) : resource r = hadamardOutputResource v (Equiv.refl _) ⟨0,0⟩ r.1 r.2 := by
      unfold resource
      rw [encryptedHadamardResource_outputOnly,hRead]
      simp only [zero_dotProduct,PauliBinary.sign_zero,one_mul]
    unfold nativePlainMass
    simp only [hZero,hadamardOutputResource_weight]
  have hPlain : nativePlainMass φ = nativePlainMass ψ := by
    unfold nativePlainMass
    rw [Fintype.sum_prod_type]
    simp only [φ,norm_mul,mul_pow,←Finset.mul_sum,←Finset.sum_mul]
    change nativePlainMass ψ * nativePlainMass resource = _
    rw [hR,mul_one]
    rfl
  exact ((nativePlainMass_isometry W hW φ).trans hPlain).le

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private def targetClearHadamardRetiredEquiv {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .h wire) :
    TargetGateLivePast v lam C R (i.val+1) ≃ TargetGateLivePast v lam C R i :=
  (Equiv.refl _).prodCongr (((Equiv.cast (targetGateRetired_hadamard v i wire h)).prodCongr
    (Equiv.refl _)).trans (Equiv.uniqueProd _ Unit))

/-- Close the original H row on the actual next past register.
Its new retired factor is the single point because both incoming
packets of the Bell read were consumed. -/
noncomputable def targetClearLoadedHadamardGateBranch {v lam : ℕ} {C : TargetCircuit}
    {R : Type} [Fintype R] (π : Equiv.Perm (Positions v)) (i : Fin (Last lam C))
    (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (b : BellLabel) (w : HWord v) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    TargetGateLivePast v lam C R (i.val+1) → ℂ :=
  targetClearLoadedHadamardRow v (Width lam C) π wire b w ψ ∘
    targetClearHadamardRetiredEquiv R i wire hGate

/-- The sum of all strict original H branches is contractive on the
same arbitrary carried live and retired state. -/
theorem targetClearLoadedHadamardGateBranch_strictMass_le {v lam : ℕ} {C : TargetCircuit}
    {R : Type} [Fintype R] (π : Equiv.Perm (Positions v)) (i : Fin (Last lam C))
    (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (q : HWord v) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    (∑ b : BellLabel, ∑ w ∈ strictBellWords v 1 π (fun _ => b),
      nativePlainMass (targetClearLoadedHadamardGateBranch π i wire hGate b (w+q) ψ)) ≤ nativePlainMass ψ := by
  simp only [targetClearLoadedHadamardGateBranch,nativePlainMass_comp_equiv]
  exact targetClearLoadedHadamardRow_strictMass_le v (Width lam C) π wire q ψ

end QSampVerif
