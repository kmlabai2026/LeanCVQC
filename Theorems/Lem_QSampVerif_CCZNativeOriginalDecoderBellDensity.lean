import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRows
import Theorems.Lem_QSampVerif_CCZPhysicalBellPauliHistory
import Theorems.Lem_QSampVerif_DistillationOperatorReplay

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation PauliBinary
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev PairPad (v : ℕ) := Pad (Positions v) × Pad (Positions v)

/-- The Pauli terms of the actual measured decoder tape, in the
post-CNOT coordinates of its eleven physical Bell circuits. -/
def originalDecoderHistoryPads {v : ℕ} (q : ℕ → Word v × Word v) (j : Fin 11) : PairPad v :=
  let p := (bellFaultWordEquiv v 1).symm (q j)
  (p.1 0,p.2 0)

private theorem originalDecoderHistoryPads_word {v : ℕ} (q : ℕ → Word v × Word v) (j : Fin 11) :
    bellFaultWord v 1 (fun _ => (originalDecoderHistoryPads q j).1) (fun _ => (originalDecoderHistoryPads q j).2) = q j := by
  let E := bellFaultWordEquiv v 1
  let p := E.symm (q j)
  have h (f : Fin 1 → Pad (Positions v)) : (fun _ : Fin 1 => f 0) = f := by
    funext i
    rw [show i = 0 from Subsingleton.elim i 0]
  change bellFaultWord v 1 (fun _ => p.1 0) (fun _ => p.2 0) = _
  rw [h p.1,h p.2]
  exact E.apply_symm_apply (q j)

private theorem originalDecoderClearBell_oriented {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p s e f : Fin 11 → Pad (Positions v)) (raw : Fin 11 → BellRecord v) (j : Fin 11) :
    originalDecoderClearBell π (packBellWords v 1 (fun _ => raw j) +
      (physicalBellWordPad v 1 (fun _ => p j) (fun _ => s j)).1 +
      (bellFaultWord v 1 (fun _ => e j) (fun _ => f j)).1) =
      orientBellReports π p s (shiftBellFaultReports e f raw) j := by
  let r := fun _ : Fin 1 => (shiftBellFaultReports e f raw) j
  have h : packBellWords v 1 (fun _ => raw j) + (bellFaultWord v 1 (fun _ => e j) (fun _ => f j)).1 =
      packBellWords v 1 r := by
    rw [bellFaultWord,← packBellWords_add]
    rfl
  rw [add_right_comm,h]
  exact congrFun (physicalBellWordPad_orient v 1 π (fun _ => p j) (fun _ => s j) r) 0

private theorem originalDecoderBell_pairPhase {I : Type*} [Fintype I] (x z : I → ZMod 2) :
    (∏ i, PauliBinary.sign (x i) * PauliBinary.sign (z i)) *
      star (∏ i, PauliBinary.sign (x i) * PauliBinary.sign (z i)) = 1 := by
  rw [star_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [star_mul,show ∀ a b : ℂ, (a*b)*(star b*star a)=(a*star a)*(b*star b) by
    intros; ring,bellPhase_unit,bellPhase_unit,one_mul]

private theorem originalDecoderBell_conjugatePhase {A B : Type*} [Fintype A]
    (G : Matrix B A ℂ) (a : ℂ) (x : A → ℂ) (h : a*star a=1) :
    amplitudeDensity (G *ᵥ (a • x)) = amplitudeDensity (G *ᵥ x) := by
  rw [Matrix.mulVec_smul]
  ext i j
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul]
  calc
    _ = (a * star a) * ((G *ᵥ x) i * star ((G *ᵥ x) j)) := by ring
    _ = _ := by rw [h,one_mul]

/-- One exact native decoder Pauli trajectory is the physical
post-CNOT Bell fault on the same original complete clipped record.
The arbitrary terminal residual acts on the exact remaining reference. -/
theorem originalDecoderLoadedSuffixPlain_bellDensity {v : ℕ} {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (w0 : ℕ → Word v)
    (accept : ℕ → Word v → Finset (Word v))
    (q : ℕ → Word v × Word v) (y : FutureUseOutcomes (fun _ => Width v) w0 accept 0 11)
    (p s : Fin 11 → Pad (Positions v)) (raw : Fin 11 → BellRecord v)
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) (G : Matrix Out Ref ℂ)
    (hWord : ∀ j : Fin 11, nativePacketAbsoluteOutcomes w0 accept 11 y j =
      packBellWords v 1 (fun _ => raw j) + (physicalBellWordPad v 1 (fun _ => p j) (fun _ => s j)).1) :
    let m : ℕ → ℕ := fun _ => Width v
    let U := originalDecoderPrepareAt v Ref π
    let ξ (x : OriginalDecoderBasis v Ref 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
    let e j := (originalDecoderHistoryPads q j).1
    let f j := (originalDecoderHistoryPads q j).2
    let path := loadedSuffixPlain m (OriginalDecoderBasis v Ref) U w0 accept 0 11
      (futureUseMasksEquiv m 0 11 fun i => q i) y ξ
    amplitudeDensity (G *ᵥ (path ∘ (originalDecoderFinalBasis v Ref).symm)) =
      amplitudeDensity (G *ᵥ attackedPhysicalBellPackets v 11 e f (encryptBellPackets v 11 π p s φ) raw) := by
  intro m U ξ e f path
  let shifted := shiftBellFaultReports e f raw
  let t := ∏ j, PauliBinary.sign ((raw j).1 ⬝ᵥ (e j).x) *
    PauliBinary.sign ((f j).z ⬝ᵥ ((raw j).2 + (f j).x))
  let k j := cnotPadUpdate (p j) (s j)
  let a := ∏ j, PauliBinary.sign ((shifted j).1 ⬝ᵥ (k j).1.x) *
    PauliBinary.sign ((k j).2.z ⬝ᵥ ((shifted j).2 + (k j).2.x))
  let row := measureRawPairs v 11 φ (orientBellReports π p s shifted)
  have hPath : path ∘ (originalDecoderFinalBasis v Ref).symm = row := by
    funext r
    have h := originalDecoderLoadedSuffixPlain_eq_measureRawPairs π w0 accept q y ξ
      ((originalDecoderFinalBasis v Ref).symm r)
    have hφ : (fun b z => ξ (b ∘ Subtype.val,z)) = φ := rfl
    have hr : (fun j : Fin 11 => originalDecoderClearBell π (nativePacketAbsoluteOutcomes w0 accept 11 y j+(q j).1)) =
        orientBellReports π p s shifted := by
      funext j
      rw [hWord j,← originalDecoderHistoryPads_word q j]
      exact originalDecoderClearBell_oriented π p s e f raw j
    dsimp only at h
    rw [hφ,hr] at h
    exact h
  have hAttack : attackedPhysicalBellPackets v 11 e f (encryptBellPackets v 11 π p s φ) raw = (t*a) • row := by
    funext r
    rw [attackedPhysicalBellPackets_shiftReports,measureRawPairs_orientedPads]
    change t * (a * row r) = (t*a)*row r
    rw [mul_assoc]
  have ht : t*star t=1 := originalDecoderBell_pairPhase _ _
  have ha : a*star a=1 := originalDecoderBell_pairPhase _ _
  have hta : (t*a)*star (t*a)=1 := by
    rw [star_mul,show (t*a)*(star a*star t)=(t*star t)*(a*star a) by ring,ht,ha,one_mul]
  rw [hPath,hAttack,originalDecoderBell_conjugatePhase G _ _ hta]

end QSampVerif.TriorthogonalCCZ
