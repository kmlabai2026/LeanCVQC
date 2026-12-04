import Theorems.Lem_QSampVerif_TriorthogonalSyndromePacketPads

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Classical Matrix

private def shiftedSyndromeXEquiv {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : Fin 3 → Fin 3 → Pad (Positions v)) : (Fin 3 → Fin 3 → Report v) ≃ (Fin 3 → Fin 3 → Report v) where
  toFun x := fun j c => rawZIndex π (k j c) (x j c)
  invFun y := fun j c => (y j c ∘ π.symm)+(k j c).x
  left_inv x := by
    funext j c u
    change (x j c (π (π.symm u))+(k j c).x (π (π.symm u)))+(k j c).x u = x j c u
    rw [Equiv.apply_symm_apply,add_assoc,(by decide : ∀ x : ZMod 2, x+x = 0),add_zero]
  right_inv y := by
    funext j c u
    change (y j c (π.symm (π u))+(k j c).x (π u))+(k j c).x (π u) = y j c u
    rw [Equiv.symm_apply_apply,add_assoc,(by decide : ∀ x : ZMod 2, x+x = 0),add_zero]

private theorem xKernel_phase {v : ℕ} (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (w x : Report v) :
    (plusTrapScale (Positions v)*sign (w ⬝ᵥ x))*sign (k.z ⬝ᵥ (x+k.x)) =
      sign (w ⬝ᵥ k.x)*(plusTrapScale (Positions v)*sign (rawXIndex π k w ⬝ᵥ rawZIndex π k x)) := by
  have hPerm : rawXIndex π k w ⬝ᵥ rawZIndex π k x = (w+k.z) ⬝ᵥ (x+k.x) :=
    Equiv.sum_comp π (fun u => (w+k.z) u * (x+k.x) u)
  have hPhase : (w ⬝ᵥ k.x)+(rawXIndex π k w ⬝ᵥ rawZIndex π k x) =
      (w ⬝ᵥ x)+(k.z ⬝ᵥ (x+k.x)) := by
    rw [hPerm,add_dotProduct,dotProduct_add w]
    calc
      _ = (w ⬝ᵥ x)+(k.z ⬝ᵥ (x+k.x))+((w ⬝ᵥ k.x)+(w ⬝ᵥ k.x)) := by abel
      _ = _ := by rw [(by decide : ∀ q : ZMod 2, q+q = 0),add_zero]
  calc
    _ = plusTrapScale (Positions v)*sign ((w ⬝ᵥ x)+(k.z ⬝ᵥ (x+k.x))) := by rw [sign_add,mul_assoc]
    _ = _ := by rw [← hPhase,sign_add]; ac_rfl

/-- Exact syndrome pad propagation through the actual X Fourier reads,
with no factorization assumption on the 78 packets or the reference. -/
theorem physicalSyndromeRead_applyRegisterPads {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 78) (φ : RegisterBasis v 78 → Ref → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    let d := syndromeDataKeys k
    let t := syndromeReportKeys k
    let phase (u : Pad (Positions v)) (x : Report v) := sign (u.z ⬝ᵥ (x+u.x))
    physicalSyndromeRead (applyRegisterPads π k φ) raw a r =
      ((∏ j : Fin 42, phase (d j) (a j)) * ((∏ j : Fin 3, ∏ c : Fin 9, phase (t.1 j c) (raw.1 j c)) *
        ∏ j : Fin 3, ∏ c : Fin 3, sign (raw.2 j c ⬝ᵥ (t.2 j c).x))) *
      physicalSyndromeRead φ (fun j c => rawZIndex π (t.1 j c) (raw.1 j c),
        fun j c => rawXIndex π (t.2 j c) (raw.2 j c)) (fun j => rawZIndex π (d j) (a j)) r := by
  intro d t phase
  let D := ∏ j : Fin 42, phase (d j) (a j)
  let Z := ∏ j : Fin 3, ∏ c : Fin 9, phase (t.1 j c) (raw.1 j c)
  let X := ∏ j : Fin 3, ∏ c : Fin 3, sign (raw.2 j c ⬝ᵥ (t.2 j c).x)
  let R := shiftedSyndromeXEquiv π t.2
  let E := syndromeRegisterBasis (Report v)
  let a' := fun j => rawZIndex π (d j) (a j)
  let z' := fun j c => rawZIndex π (t.1 j c) (raw.1 j c)
  let x' := fun j c => rawXIndex π (t.2 j c) (raw.2 j c)
  let F (p q : Fin 3 → Fin 3 → Report v) := ∏ j : Fin 3, ∏ c : Fin 3,
    plusTrapScale (Positions v)*sign (p j c ⬝ᵥ q j c)
  let f (x : Fin 3 → Fin 3 → Report v) := F x' x * φ (E.symm (a',x,z')) r
  change (∑ x, F raw.2 x * applyRegisterPads π k φ (E.symm (a,x,raw.1)) r) = (D*(Z*X))*∑ x, f x
  rw [← R.sum_comp f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [applyRegisterPads_syndromeCoordinates]
  let phaseX := ∏ j : Fin 3, ∏ c : Fin 3, phase (t.2 j c) (x j c)
  have hProduct : F raw.2 x * phaseX = X * F x' (R x) := by
    unfold F phaseX X
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _
    exact xKernel_phase π _ _ _
  change F raw.2 x * ((D*(phaseX*Z))*φ (E.symm (a',R x,z')) r) =
    (D*(Z*X))*(F x' (R x)*φ (E.symm (a',R x,z')) r)
  calc
    _ = (D*Z)*(F raw.2 x*phaseX)*φ (E.symm (a',R x,z')) r := by ac_rfl
    _ = _ := by rw [hProduct]; ac_rfl

end QSampVerif.TriorthogonalCCZ
