import Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderPermutation
import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeReference

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private noncomputable abbrev Encoder := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
private abbrev Ref := P.OriginalNodeLoadedReference node member

private theorem liveReference_perm_preserved {Q L R : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
    (E : Q ≃ L × R) (u : Equiv.Perm Q) (Ω : Matrix R R ℂ)
    (hLive : ∀ x y, (E x).1 = (E y).1 → (E (u x)).1 = (E (u y)).1)
    (hRef : ∀ x, (E (u x)).2 = (E x).2) :
    let ρ := (liveReference L Ω).submatrix E E
    let U := u.permMatrix ℂ
    Uᴴ * ρ * U = ρ := by
  intro ρ U
  have hL (x y : Q) : (E (u x)).1 = (E (u y)).1 ↔ (E x).1 = (E y).1 := by
    refine ⟨fun h => ?_,hLive x y⟩
    let z := E.symm ((E y).1,(E x).2)
    have hz : E z = ((E y).1,(E x).2) := E.apply_symm_apply _
    have he := hLive y z ((congrArg Prod.fst hz).symm)
    have hFirst := h.trans he
    have hSecond : (E (u x)).2 = (E (u z)).2 := by rw [hRef,hRef,hz]
    have hEq : x = z := u.injective (E.injective (Prod.ext hFirst hSecond))
    rw [hEq,hz]
  have hρ : ρ.submatrix u u = ρ := by
    ext x y
    simp only [ρ,Matrix.submatrix_apply,liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,hL,hRef]
  have hConj : U * ρ * Uᴴ = ρ := by
    simp only [U,Matrix.conjTranspose_permMatrix,Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv,Matrix.submatrix_submatrix,Function.id_comp,Function.comp_id,
      Equiv.Perm.inv_def,Equiv.symm_symm]
    exact hρ
  have hU : Uᴴ * U = 1 := by
    rw [show U = u.permMatrix ℂ from rfl,Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]
  have hPull : Uᴴ * ρ * U = (Uᴴ * U) * ρ * (Uᴴ * U) := calc
    _ = Uᴴ * (U * ρ * Uᴴ) * U := congrArg (fun X => Uᴴ * X * U) hConj.symm
    _ = _ := by simp only [Matrix.mul_assoc]
  rw [hPull,hU,Matrix.one_mul,Matrix.mul_one]

private theorem originalNodeEncoderStoredBasis_same {x y : Qubits ambient}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (h : (P.originalNodeLoadedInputBasis node member split tr x).1 =
      (P.originalNodeLoadedInputBasis node member split tr y).1) :
    ((ambientPacketBasis (P.Encoder node)) x).1 = ((ambientPacketBasis (P.Encoder node)) y).1 := by
  let A := P.originalNodeLoadedInputBasis node member split tr
  let E := nativeUseLayerInitialEquiv v split tr (P.Ref node member)
  let g : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  funext i p
  let j := (g.symm i).1
  let t := (g.symm i).2
  let r := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr j)
  have hRow : ((E (A x)).1 t).1 r p = ((E (A y)).1 t).1 r p :=
    congrArg (fun a : NativeUseLayerLive v split tr 0 => ((E (a,(A x).2)).1 t).1 r p) h
  rw [P.originalNodeLoadedInputBasis_working,P.originalNodeLoadedInputBasis_working,useInputPacket_is] at hRow
  have hr : (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r = .inr j := Equiv.symm_apply_apply _ _
  rw [hr] at hRow
  have hi : transversalAddress t j = i := g.apply_symm_apply i
  change packetBit (x (P.Encoder node (transversalAddress t j,finProdFinEquiv p))) =
    packetBit (y (P.Encoder node (transversalAddress t j,finProdFinEquiv p))) at hRow
  rw [hi] at hRow
  exact hRow

private theorem prodCongr_fst_injective {A B R : Type*} (E : A ≃ B) (x y : A × R)
    (h : ((E.prodCongr (Equiv.refl R)) x).1 = ((E.prodCongr (Equiv.refl R)) y).1) :
    x.1 = y.1 :=
  E.injective h

private theorem originalNodeEncoderWorkingBit_same
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x y : Qubits ambient)
    (h : (P.originalNodeLoadedInputBasis node member split tr x).1 =
      (P.originalNodeLoadedInputBasis node member split tr y).1)
    (i : Fin 14) (j : Fin 6) (w : Positions v) :
    let a := P.place (node.useInputPacket member i j,finProdFinEquiv w)
    packetBit (P.originalNodeEncoderPull node x a) = packetBit (P.originalNodeEncoderPull node y a) := by
  intro a
  by_cases ha : a ∈ Set.range (P.Encoder node)
  · exact congrArg packetBit (P.originalNodeEncoderPull_encoder node x y
      (P.originalNodeEncoderStoredBasis_same node member split tr h) a ha)
  · rw [P.originalNodeEncoderPull_outside node x a ha,P.originalNodeEncoderPull_outside node y a ha]
    let A := P.originalNodeLoadedInputBasis node member split tr
    let E := nativeUseLayerInitialEquiv v split tr (P.Ref node member)
    let coord (l : NativeUseLayerLive v split tr 0) := ((E (l,(A x).2)).1 i).1 j w
    have h₀ := congrArg coord h
    change ((E (A x)).1 i).1 j w = ((E (A y)).1 i).1 j w at h₀
    rw [P.originalNodeLoadedInputBasis_working,P.originalNodeLoadedInputBasis_working] at h₀
    exact h₀

private theorem originalNodeEncoderLoadedLive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x y : Qubits ambient) :
    let A := P.originalNodeLoadedInputBasis node member split tr
    let p := P.originalNodeEncoderPull node
    (A x).1 = (A y).1 → (A (p x)).1 = (A (p y)).1 := by
  intro A p h
  let E := nativeUseLayerInitialEquiv v split tr (P.Ref node member)
  have hx (z : Qubits ambient) := P.originalNodeLoadedInputBasis_encoderSpectators node member split tr
    (p z) z (P.originalNodeEncoderPull_outside node z)
  have hFirst : (E (A (p x))).1 = (E (A (p y))).1 := by
    funext i
    have hr := congrArg (fun l : NativeUseLayerLive v split tr 0 => ((E (l,(A x).2)).1 i).2) h
    refine Prod.ext ?_ (((hx x).1 i).trans (hr.trans ((hx y).1 i).symm))
    funext j w
    rw [P.originalNodeLoadedInputBasis_working,P.originalNodeLoadedInputBasis_working]
    exact P.originalNodeEncoderWorkingBit_same node member split tr x y h i j w
  unfold E nativeUseLayerInitialEquiv at hFirst
  exact prodCongr_fst_injective _ _ _ hFirst

/-- The public original encoder acts on the uniformly mixed opened data
bank. Its normalized mixed reference can be pulled through with the
entire unused original quantum reference held fixed. -/
theorem originalNodeEncoder_mixedReference
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix (P.Ref node member) (P.Ref node member) ℂ) :
    let E := P.originalNodeLoadedInputBasis node member split tr
    let W := P.originalNodeEncoderMatrix node
    let ρ := (liveReference (NativeUseLayerLive v split tr 0) Ω).submatrix E E
    Wᴴ * ρ * W = ρ := by
  intro A W ρ
  let p := P.originalNodeEncoderPull node
  have hRef (x : Qubits ambient) : (A (p x)).2 = (A x).2 :=
    (P.originalNodeLoadedInputBasis_encoderSpectators node member split tr
      (p x) x (P.originalNodeEncoderPull_outside node x)).2
  have hLive (x y : Qubits ambient) (h : (A x).1 = (A y).1) : (A (p x)).1 = (A (p y)).1 :=
    P.originalNodeEncoderLoadedLive node member split tr x y h
  have hW : W = p.permMatrix ℂ := P.originalNodeEncoderMatrix_permMatrix node
  exact (congrArg (fun U : Matrix (Qubits ambient) (Qubits ambient) ℂ => Uᴴ * ρ * U) hW).trans
    (liveReference_perm_preserved A p Ω hLive hRef)

/-- The normalized reference at entrance to the full physical node
uses its original unopened check and decoder supplies. The preceding
public encoder gives the same reference mass on this chart. -/
theorem originalNodeAdaptiveReference_encoderInvariant {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix (P.OriginalNodePassiveSpectators node member) (P.OriginalNodePassiveSpectators node member) ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let F := P.originalNodeLoadedFreshBasis node member
    let E := P.originalNodeLoadedInputBasis node member split tr
    let W := P.originalNodeEncoderMatrix node
    let Ω₀ : Matrix (P.Ref node member) (P.Ref node member) ℂ :=
      (liveReference (((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
        (RegisterBasis v 11 × RegisterBasis v 11)) Ω).submatrix F F
    let ρ := (liveReference (NativeUseLayerLive v split tr 0) Ω₀).submatrix E E
    refMass (Wᴴ * ρ * W) G = refMass ρ G := by
  intro F E W Ω₀ ρ
  exact congrArg (fun X => refMass X G) (P.originalNodeEncoder_mixedReference node member split tr Ω₀)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
