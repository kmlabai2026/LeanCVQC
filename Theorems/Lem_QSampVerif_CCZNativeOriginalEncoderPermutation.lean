import Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderResponse
import Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderSpectators

set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private noncomputable abbrev Encoder := CCZTreeNode.placePackets (cczEncoderPacket node) P.place

private def packetCnotPullPerm {v n : ℕ} (g : Fin 2 ↪ Fin n) : Equiv.Perm (RegisterBasis v n) :=
  let f (a : RegisterBasis v n) := Function.update a (g 1) (a (g 1) + a (g 0))
  have h : Function.Involutive f := by
    intro a
    funext j
    by_cases hj : j = g 1
    · subst j
      have hNe : g (0 : Fin 2) ≠ g 1 := fun he => (by decide : (0 : Fin 2) ≠ 1) (g.injective he)
      simp only [f,Function.update_self,Function.update_of_ne hNe]
      funext u
      exact (by decide : ∀ a b : ZMod 2, (a+b)+b=a) (a (g 1) u) (a (g 0) u)
    · simp only [f,Function.update_of_ne hj]
  h.toPerm f

private def packetCnotWordPullPerm (v n : ℕ) : List (Fin 2 ↪ Fin n) → Equiv.Perm (RegisterBasis v n)
  | [] => Equiv.refl _
  | g :: gs => (packetCnotWordPullPerm v n gs).trans (packetCnotPullPerm g)

private theorem packetCnotWordPullPerm_apply {v n : ℕ} {Ref : Type*}
    (gs : List (Fin 2 ↪ Fin n)) (φ : RegisterBasis v n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    runAddressedCnotCipher id gs φ a r = φ (packetCnotWordPullPerm v n gs a) r := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher id gs (physicalCNOTAt g φ) a r = _
    exact ih (physicalCNOTAt g φ)

private noncomputable def placedPacketPerm {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) : Equiv.Perm (Qubits m) :=
  let E := ambientPacketBasis place
  E.trans ((u.prodCongr (Equiv.refl _)).trans E.symm)

private theorem placedPacketPerm_chart {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) (x : Qubits m) :
    let E := ambientPacketBasis place
    E (placedPacketPerm place u x) = (u (E x).1,(E x).2) := by
  intro E
  exact E.apply_symm_apply _

private theorem placedPacketPerm_entry {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) (x : Qubits m) :
    let E := ambientPacketBasis place
    placedPacketPerm place u x = E.symm (u (E x).1,(E x).2) := rfl

private theorem placedPacketPerm_outside {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) (x : Qubits m) (w : Fin m) (hw : w ∉ Set.range place) :
    placedPacketPerm place u x w = x w := by
  let y := placedPacketPerm place u x
  have h := congrArg Prod.snd (placedPacketPerm_chart place u x)
  exact (ambientPacketBasis_unused place y ⟨w,hw⟩).symm.trans
    ((congrFun h ⟨w,hw⟩).trans (ambientPacketBasis_unused place x ⟨w,hw⟩))

private theorem placedPacketPerm_inside {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) (x y : Qubits m)
    (h : ((ambientPacketBasis place) x).1 = ((ambientPacketBasis place) y).1)
    (w : Fin m) (hw : w ∈ Set.range place) :
    placedPacketPerm place u x w = placedPacketPerm place u y w := by
  rcases hw with ⟨⟨j,w⟩,rfl⟩
  have hx := congrArg Prod.fst (placedPacketPerm_chart place u x)
  have hy := congrArg Prod.fst (placedPacketPerm_chart place u y)
  let p := (finProdFinEquiv : Positions v ≃ Fin (3*7^v)).symm w
  have hxy := congrFun (congrFun (hx.trans ((congrArg u h).trans hy.symm)) j) p
  simp only [ambientPacketBasis_used,p,Equiv.apply_symm_apply] at hxy
  exact (by decide : ∀ a b : Bool, packetBit a = packetBit b → a = b) _ _ hxy

/-- The original encoder is a permutation of only its CNOT packet bank.
Its matrix therefore acts by pulling back both fully mixed and coherent
ciphertext inputs on this same physical chart. -/
noncomputable def originalNodeEncoderPull : Equiv.Perm (Qubits ambient) :=
  placedPacketPerm (P.Encoder node) (packetCnotWordPullPerm v 42 (threeBlockCNOTWord outerEncoderGates))

theorem originalNodeEncoderMatrix_permMatrix :
    P.originalNodeEncoderMatrix node = (P.originalNodeEncoderPull node).permMatrix ℂ := by
  let p := P.Encoder node
  let E := ambientPacketBasis p
  have hAction (ψ : Qubits ambient → ℂ) :
      P.originalNodeEncoderMatrix node *ᵥ ψ = (P.originalNodeEncoderPull node).permMatrix ℂ *ᵥ ψ := by
    rw [Matrix.permMatrix_mulVec,P.originalNodeEncoderMatrix_apply]
    let φ (a : RegisterBasis v 42) (r : AmbientPacketReference p) := ψ (E.symm (a,r))
    have hψ : ambientPacketState p φ = ψ := by
      funext a
      change ψ (E.symm (E a)) = ψ a
      rw [E.symm_apply_apply]
    have hRun : runLayered (nativeOuterEncoderEval p).circ ψ =
        ambientPacketState p (runAddressedCnotCipher id (threeBlockCNOTWord outerEncoderGates) φ) := by
      exact (congrArg (runLayered (nativeOuterEncoderEval p).circ) hψ.symm).trans
        ((nativeOuterEncoderEval_run p φ).trans (congrArg (ambientPacketState p) (runThreeBlockCnot_eq_word _ φ)))
    change runLayered (nativeOuterEncoderEval p).circ ψ = _
    rw [hRun]
    funext a
    let gs := threeBlockCNOTWord outerEncoderGates
    let u := packetCnotWordPullPerm v 42 gs
    have hs : runAddressedCnotCipher id gs φ (E a).1 (E a).2 = φ (u (E a).1) (E a).2 :=
      packetCnotWordPullPerm_apply gs φ (E a).1 (E a).2
    change runAddressedCnotCipher id gs φ (E a).1 (E a).2 = ψ (placedPacketPerm p u a)
    rw [hs,placedPacketPerm_entry]
  ext a b
  have h := congrFun (hAction (Pi.single b 1)) a
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using h

theorem originalNodeEncoderPull_outside (x : Qubits ambient) (w : Fin ambient)
    (hw : w ∉ Set.range (P.Encoder node)) : P.originalNodeEncoderPull node x w = x w :=
  placedPacketPerm_outside (P.Encoder node) _ x w hw

theorem originalNodeEncoderPull_encoder (x y : Qubits ambient)
    (h : ((ambientPacketBasis (P.Encoder node)) x).1 = ((ambientPacketBasis (P.Encoder node)) y).1)
    (w : Fin ambient) (hw : w ∈ Set.range (P.Encoder node)) :
    P.originalNodeEncoderPull node x w = P.originalNodeEncoderPull node y w :=
  placedPacketPerm_inside (P.Encoder node) _ x y h w hw

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
