import Theorems.Lem_QSampVerif_CCZNativeClearRows
import Theorems.Lem_QSampVerif_CCZLoadedFrameTransport
import Theorems.Lem_QSampVerif_CCZLoadedSurvivorPad

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Classical

/-- Matrix of the original packet pads and trap ordering on a joint register.
The matrix has a single nonzero entry in each row, including malformed inputs. -/
noncomputable def packetBankPadMatrix {I : Type*} [Fintype I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) :
    Matrix (I → Report v) (I → Report v) ℂ :=
  Matrix.of fun a b =>
    if b = (fun i => rawZIndex π (p i) (a i)) then
      ∏ i, PauliBinary.sign ((p i).z ⬝ᵥ (a i + (p i).x))
    else 0

theorem packetBankPadMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v))
    (φ : (I → Report v) → ℂ) (a : I → Report v) :
    (packetBankPadMatrix π p *ᵥ φ) a = applyPacketPads π p (fun x (_ : Unit) => φ x) a () := by
  simp only [packetBankPadMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, applyPacketPads]
  rfl

/-- The arbitrary joint pad is a signed permutation, with an exact right inverse. -/
theorem packetBankPadMatrix_mul_conjTranspose {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) :
    packetBankPadMatrix π p * (packetBankPadMatrix π p)ᴴ = 1 := by
  let f (a : I → Report v) := fun i => rawZIndex π (p i) (a i)
  let z (a : I → Report v) := ∏ i, PauliBinary.sign ((p i).z ⬝ᵥ (a i + (p i).x))
  have inj : Function.Injective f := by
    intro a b h
    funext i j
    have he := congrFun (congrFun h i) (π.symm j)
    change (a i + (p i).x) (π (π.symm j)) = (b i + (p i).x) (π (π.symm j)) at he
    simpa only [Equiv.apply_symm_apply, Pi.add_apply, add_left_inj] using he
  have hz (a : I → Report v) : z a * star (z a) = 1 := by
    dsimp only [z]
    rw [star_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    generalize (p i).z ⬝ᵥ (a i + (p i).x) = x
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x with rfl | rfl <;> simp
  ext a b
  change (∑ c, (if c = f a then z a else 0) * star (if c = f b then z b else 0)) = (1 : Matrix _ _ ℂ) a b
  rw [Finset.sum_eq_single (f a)]
  · by_cases h : a = b
    · subst b
      simp only [if_true, Matrix.one_apply, hz]
    · have h' : f a ≠ f b := fun he => h (inj he)
      simp only [if_true, h', if_false, star_zero, mul_zero, Matrix.one_apply, h]
  · intro c _ h
    simp only [h, if_false, zero_mul]
  · simp

/-- A decoded frame changes the independent pad and factors out a single
phase from the joint operator. -/
theorem packetBankPadMatrix_absorbLogicalFrame {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (f : I → Bool × Bool) :
    packetBankPadMatrix π p =
      PauliBinary.sign (∑ i, (p i).z ⬝ᵥ logicalPhysicalMask π (f i).1) •
        (packetBankPadMatrix π (fun i => absorbLogicalFrame π (p i) (f i).1 (f i).2) *
          (packetBankPadMatrix (Equiv.refl _) (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩))ᴴ) := by
  let F := packetBankPadMatrix (v := v) (Equiv.refl _) (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩)
  let P := packetBankPadMatrix π p
  let Q := packetBankPadMatrix π (fun i => absorbLogicalFrame π (p i) (f i).1 (f i).2)
  let z := PauliBinary.sign (∑ i, (p i).z ⬝ᵥ logicalPhysicalMask π (f i).1)
  have he : P * F = z • Q := by
    apply Matrix.mulVec_injective
    funext φ a
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply, packetBankPadMatrix_mulVec,
      packetBankPadMatrix_mulVec]
    change applyPacketPads π p (fun x (_ : Unit) => (F *ᵥ φ) x) a () =
      z * applyPacketPads π (fun i => absorbLogicalFrame π (p i) (f i).1 (f i).2) (fun x (_ : Unit) => φ x) a ()
    simp_rw [F, packetBankPadMatrix_mulVec]
    exact applyPacketPads_absorbLogicalFrame π p f (fun x (_ : Unit) => φ x) a ()
  change P = z • (Q * Fᴴ)
  rw [← Matrix.smul_mul, ← he, Matrix.mul_assoc, packetBankPadMatrix_mul_conjTranspose, Matrix.mul_one]

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Classical Matrix Kronecker

private abbrev GWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- Physical logical frame on one of the four actual controlled gadget outputs. -/
def nativeUseControlledFrame (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (c : Fin 3) (lower : Bool) (j : Fin 2) :
    Bool × Bool :=
  let t := splitLayerLabels split (b.2.1 c)
  let f := gadgetOutputFrames cnotFrameUpdate (useDecodedBit b.2.2 c)
    (layerReports tr t.1) (layerReports tr t.2)
  let k := tr.symm (lower,j)
  (trackBitsEquiv tr f.2 k,trackBitsEquiv tr f.1 k)

/-- Frames after each raw group on the working packets. The Pauli instructed
between consecutive groups is included with that preceding group's frame. -/
def nativeUseWorkingFrame (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (s : Fin 10) :
    Fin (nativeUseWorkingCount s.succ) → Bool × Bool :=
  fun j => match s.val with
  | 0 => if j.val = 5 then b.1 0 else (false,false)
  | 2 => if j.val = 1 then b.1 1 else (false,false)
  | 3 => if j.val = 0 then nativeUseControlledFrame split tr b 0 false 0
         else if j.val = 1 then nativeUseControlledFrame split tr b 0 false 1 else (false,false)
  | 4 => if j.val = 1 then b.1 2 else (false,j.val == 2 && useDecodedBit b.2.2 0)
  | 6 => if j.val = 0 then nativeUseControlledFrame split tr b 1 false 0
         else if j.val = 2 then nativeUseControlledFrame split tr b 1 false 1
         else (j.val == 1 && useDecodedBit b.2.2 1,false)
  | 8 => if j.val = 1 then nativeUseControlledFrame split tr b 2 false 0
         else if j.val = 2 then nativeUseControlledFrame split tr b 2 false 1
         else (j.val == 0 && useDecodedBit b.2.2 2,false)
  | 9 => if j.val = 2 then b.1 3 else (false,false)
  | _ => (false,false)

/-- The two just-retired lower packets receive their own native output
frames, and all lower packets retired at prior cuts remain untouched. -/
def nativeUseLowerFrame (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (s : Fin 10) :
    Fin (nativeUseLowerCount s.succ) → Bool × Bool :=
  fun j => match s.val with
    | 3 => nativeUseControlledFrame split tr b 0 true ⟨j.val % 2, by omega⟩
    | 6 => if 2 ≤ j.val then nativeUseControlledFrame split tr b 1 true ⟨j.val % 2, by omega⟩
           else (false,false)
    | 8 => if 4 ≤ j.val then nativeUseControlledFrame split tr b 2 true ⟨j.val % 2, by omega⟩
           else (false,false)
    | _ => (false,false)

private def framePad (v : ℕ) (f : Bool × Bool) : Pad (Positions v) :=
  ⟨dataMask f.1,dataMask f.2⟩

/-- Fixed under-pad clear output corrections, acting on the working packets
and precisely the currently retired lower packets. The unopened resources
and all independent reference registers are carried through. -/
noncomputable def nativeUseOutputFrameMatrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    Matrix (NativeUseRegister v split tr s.succ Ref) (NativeUseRegister v split tr s.succ Ref) ℂ :=
  packetBankPadMatrix (Equiv.refl _) (framePad v ∘ nativeUseWorkingFrame split tr b s) ⊗ₖ
    ((1 : Matrix (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ)))
        (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ))) ℂ) ⊗ₖ
      (packetBankPadMatrix (Equiv.refl _) (framePad v ∘ nativeUseLowerFrame split tr b s) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)))

/-- The complete clear preparation and decoded output correction. The same
clear correction is used for every measured word in this decoded group. -/
noncomputable def nativeUsePlacedDecodedPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (b : UseDecodedRecord) :
    Matrix (GWord v (nativeUseLayerGroup s) × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  ((1 : Matrix (GWord v (nativeUseLayerGroup s)) (GWord v (nativeUseLayerGroup s)) ℂ) ⊗ₖ
    (nativeUseOutputFrameMatrix v split tr b s)ᴴ) * nativeUsePlacedClearPrepare v split tr π s

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the clear prepared group to a measured word. The entire decoded
correction then acts on its surviving clear packets, independently of the raw word. -/
theorem nativeUsePlacedDecodedPrepare_slice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (b : UseDecodedRecord) (y : GWord v (nativeUseLayerGroup s)) :
    measuredWordSlice y * nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b =
      (nativeUseOutputFrameMatrix v split tr b s)ᴴ *
        (measuredWordSlice y * nativeUsePlacedClearPrepare v split tr π s) := by
  unfold nativeUsePlacedDecodedPrepare
  rw [← Matrix.mul_assoc, measuredWordSlice_mul_survivor, Matrix.mul_assoc]

/-- Place the complete decoded preparation into the original fourteen-use
layout, keeping the other thirteen invocation registers in the reference. -/
noncomputable def nativeUseLayerDecodedPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin (14*10)) (b : Fin 14 → UseDecodedRecord) :
    Matrix (GWord v (nativeUseLayerGroup k) × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  letI : Fintype (NativeUseLayerSpectators v split tr k Ref) := by
    unfold NativeUseLayerSpectators
    infer_instance
  exact (nativeUsePlacedDecodedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref)
    v split tr π s (b i)).submatrix
      ((nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerOutputEquiv v split tr Ref k))
      (nativeUseLayerInputEquiv v split tr Ref k)

end QSampVerif.CCZInjection
