import Theorems.Lem_QSampVerif_CCZNativeLoadedTrapRejection

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace QSampVerif.CCZInjection

open TrapCode Distillation PauliBinary
open scoped Matrix Classical

private abbrev W (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- Change only the separately retained reference in a loaded input. -/
def nativeUseLoadedMapReference {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (f : R → S) :
    (g : NativeUseGroup) → g.loadedBasis v split tr R → g.loadedBasis v split tr S
  | .hadamard _, x => (x.1,x.2.1,f x.2.2)
  | .controlled _, x => (x.1,x.2.1,f x.2.2)
  | .direct _, x => (x.1,f x.2)

/-- Change only the separately retained reference in a loaded output. -/
def nativeUseLoadedMapSurvivorReference {R S : Type*} (v : ℕ) (f : R → S) :
    (g : NativeUseGroup) → g.survivingBasis v R → g.survivingBasis v S
  | .hadamard _, x => (x.1,f x.2)
  | .controlled _, x => (x.1,x.2.1,f x.2.2)
  | .direct _, x => (x.1,f x.2)

def nativeUseLoadedInputReference {R : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    (g : NativeUseGroup) → g.loadedBasis v split tr R → R
  | .hadamard _, x => x.2.2
  | .controlled _, x => x.2.2
  | .direct _, x => x.2

def nativeUseLoadedOutputReference {R : Type*} (v : ℕ) :
    (g : NativeUseGroup) → g.survivingBasis v R → R
  | .hadamard _, x => x.2
  | .controlled _, x => x.2.2
  | .direct _, x => x.2

private noncomputable instance {R : Type*} [Fintype R] (v : ℕ)
    (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v s t R) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private theorem bell_mulRef {A B : Type*} (v n : ℕ)
    (ψ : (Fin n → BellRecord v) → B → ℂ) (project : A → B) (f : A → ℂ)
    (raw : Fin n → BellRecord v) (a : A) :
    measureRawPairs v n (fun x r => f r * ψ x (project r)) raw a =
      f a * measureRawPairs v n ψ raw (project a) := by
  unfold measureRawPairs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem direct_mulRef {A B : Type*} {v : ℕ} (basis : MeasurementBasis)
    (ψ : Report v → B → ℂ) (project : A → B) (f : A → ℂ) (r : Report v) (a : A) :
    basis.amplitude (fun x y => f y * ψ x (project y)) r a =
      f a * basis.amplitude ψ r (project a) := by
  cases basis with
  | z => rfl
  | x =>
    unfold MeasurementBasis.amplitude TrapCode.fourier
    rw [← mul_assoc, mul_comm (f a), mul_assoc, Finset.mul_sum]
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- Applying the actual native loaded operator to a tensor factor leaves
that factor outside the branch amplitude, even for an otherwise arbitrary
ciphertext and a noninjective projection of the retained reference. -/
theorem nativeUseLoadedPrepare_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup)
    (ψ : g.loadedBasis v split tr S → ℂ) (project : R → S) (f : R → ℂ)
    (w : W v g) (x : g.survivingBasis v R) :
    let A := loadedNativeUseRound (Ref := R) (Out := Unit) v split tr (Equiv.refl _) g default default 0
    let B := loadedNativeUseRound (Ref := S) (Out := Unit) v split tr (Equiv.refl _) g default default 0
    let χ := fun y => f (nativeUseLoadedInputReference v split tr g y) *
      ψ (nativeUseLoadedMapReference v split tr project g y)
    (A.prepare *ᵥ χ) (w,x) = f (nativeUseLoadedOutputReference v g x) *
      (B.prepare *ᵥ ψ) (w,nativeUseLoadedMapSurvivorReference v project g x) := by
  cases g with
  | hadamard h =>
    let A := loadedHadamardPreparation v (nativeHadamardCount h) (nativeHadamardAddress h) R
    let B := loadedHadamardPreparation v (nativeHadamardCount h) (nativeHadamardAddress h) S
    let χ (y : LoadedHadamardBasis v (nativeHadamardCount h) R) := f y.2.2 * ψ (y.1,y.2.1,project y.2.2)
    change (preparePhysicalBellRead v 1 (Equiv.refl _) A *ᵥ χ) (w,x) =
      f x.2 * (preparePhysicalBellRead v 1 (Equiv.refl _) B *ᵥ ψ) (w,(x.1,project x.2))
    rw [preparePhysicalBellRead_apply,preparePhysicalBellRead_apply]
    simp only [A,B,χ,loadedHadamardPreparation_apply]
    let τ (y : Fin 1 → BellRecord v) (z : RegisterBasis v (nativeHadamardCount h) × S) :=
      ψ (((y 0).2,z.1 (nativeHadamardAddress h)),Function.update z.1 (nativeHadamardAddress h) (y 0).1,z.2)
    exact bell_mulRef v 1 τ (fun z : RegisterBasis v (nativeHadamardCount h) × R => (z.1,project z.2))
      (f ∘ Prod.snd) _ x
  | controlled c =>
    let A := loadedControlledPreparation v (nativeControlledSelect c) split tr R
    let B := loadedControlledPreparation v (nativeControlledSelect c) split tr S
    let χ (y : LoadedControlledBasis v split tr R (n := nativeControlledCount c)) := f y.2.2 * ψ (y.1,y.2.1,project y.2.2)
    change (preparePhysicalBellRead v 8 (Equiv.refl _) A *ᵥ χ) (w,x) =
      f x.2.2 * (preparePhysicalBellRead v 8 (Equiv.refl _) B *ᵥ ψ) (w,(x.1,x.2.1,project x.2.2))
    rw [preparePhysicalBellRead_apply,preparePhysicalBellRead_apply]
    simp only [A,B,χ,loadedControlledPreparation_apply]
    let τ (y : Fin 8 → BellRecord v) (z : LoadedControlledSurvivors v (nativeControlledSelect c) S) :=
      let packet := packetData (fun j => (y j).1) (fun j => (y j).2)
      ψ ((fun j : BellResourceSite (controlledInputSites split tr) => packet j.1,z.1),
        (selectedRegister (nativeControlledSelect c) (Report v)).symm (packet ∘ controlledInputSites split tr,z.2.1),z.2.2)
    exact bell_mulRef v 8 τ (fun (z : LoadedControlledSurvivors v (nativeControlledSelect c) R) =>
      (z.1,z.2.1,project z.2.2)) (fun z => f z.2.2) _ x
  | direct d =>
    let n := nativeDirectCount d
    let A := lastPacketPreparation v n R
    let B := lastPacketPreparation v n S
    let χ (y : RegisterBasis v (n+1) × R) := f y.2 * ψ (y.1,project y.2)
    change (preparePhysicalDirectRead v (nativeDirectBasis d) (Equiv.refl _) A *ᵥ χ) (w,x) =
      f x.2 * (preparePhysicalDirectRead v (nativeDirectBasis d) (Equiv.refl _) B *ᵥ ψ) (w,(x.1,project x.2))
    rw [preparePhysicalDirectRead_apply,preparePhysicalDirectRead_apply]
    have hLeft (y : Report v) (z : RegisterBasis v n × R) : (A *ᵥ χ) (y,z) =
        f z.2 * ψ (Fin.snoc z.1 y,project z.2) :=
      lastPacketPreparation_apply v n (fun a r => χ (a,r)) y z
    have hRight (y : Report v) (z : RegisterBasis v n × S) : (B *ᵥ ψ) (y,z) =
        ψ (Fin.snoc z.1 y,z.2) :=
      lastPacketPreparation_apply v n (fun a r => ψ (a,r)) y z
    simp only [hLeft,hRight]
    exact direct_mulRef (nativeDirectBasis d) (fun y (z : RegisterBasis v n × S) => ψ (Fin.snoc z.1 y,z.2))
      (fun z : RegisterBasis v n × R => (z.1,project z.2)) (f ∘ Prod.snd) _ x

end QSampVerif.CCZInjection
