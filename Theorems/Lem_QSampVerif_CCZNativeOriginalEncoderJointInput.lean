import Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderGoodInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalJointChildren
import Theorems.Lem_QSampVerif_CCZNativeOriginalBareInitial

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := P.OriginalNodeLoadedReference node member
private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3

/-- The originally supplied ambient input with the actual incoming
child pads and arbitrary amplitude on the original loaded reference. -/
noncomputable def originalNodeJointCipherColumn
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (η : Children v → P.Ref node member → ℂ) : QState ambient :=
  let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
  let p := originalNodeUsePads node member tr K child
  let E := P.originalNodeLoadedInputBasis node member split tr
  let L := nativeUseLayerInitialEquiv v split tr (P.Ref node member)
  let kids (x : Qubits ambient) (i : Fin 14) (j : Fin 3) := P.decoderPacketReport x (node.childPacket member i j)
  let kidPhase (x : Qubits ambient) := ∏ i : Fin 14, ∏ j : Fin 3,
    sign ((child i j).z ⬝ᵥ (kids x i j + (child i j).x))
  let kidPull (x : Qubits ambient) (i : Fin 14) (j : Fin 3) := rawZIndex π (child i j) (kids x i j)
  let fresh (x : Qubits ambient) (i : Fin 14) :=
    nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 ((L (E x)).1 i).2
  fun x => encodeRegister v 42 π (originalNodeOuterKeys K)
    (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
    (ambientPacketBasis place x).1 () * ((kidPhase x * η (kidPull x) (L (E x)).2) * ∏ i, fresh x i)

noncomputable def originalNodeBareEncoderData (v : ℕ)
    (a : Fin 14 → RegisterBasis v 6) : ℂ :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun a (_ : Unit) => outerEncodedPlus a)
    (fun j => let f : Fin 3 × Fin 14 := finProdFinEquiv.symm j; a f.2 (f.1.natAdd 3)) ()

/-- The zero-pad encoded data and fourteen arbitrary original child
inputs, on the bare working carrier of the loaded use chronology. -/
noncomputable def originalNodeBareWorkingColumn {R : Type*} (v : ℕ)
    (η : Children v → R → ℂ) : NativeUseLayerBareRegister v 0 R → ℂ :=
  fun a =>
    let x := (nativeUseBareInitialEquiv v Unit (a.1,())).1
    originalNodeBareEncoderData v x * η (fun i j => x i (j.castAdd 3)) a.2

noncomputable def originalNodeJointLoadedBare
    (η : Children v → P.Ref node member → ℂ) : NativeUseLayerBareRegister v 0 (P.Ref node member) → ℂ :=
  fun a =>
    let x := nativeUseBareInitialEquiv v (P.Ref node member) a
    originalNodeBareEncoderData v x.1 * η (fun i j => x.1 i (j.castAdd 3)) x.2

private theorem nativeUseBareInitialEquiv_reference {R : Type*} (v : ℕ)
    (a : NativeUseLayerBareRegister v 0 R) :
    nativeUseBareInitialEquiv v R a = ((nativeUseBareInitialEquiv v Unit (a.1,())).1,a.2) := rfl

theorem originalNodeJointLoadedBare_eq_workingColumn
    (η : Children v → P.Ref node member → ℂ) :
    P.originalNodeJointLoadedBare node member η = originalNodeBareWorkingColumn v η := by
  funext a
  let f (x : (Fin 14 → RegisterBasis v 6) × P.Ref node member) :=
    originalNodeBareEncoderData v x.1 * η (fun i j => x.1 i (j.castAdd 3)) x.2
  have h := congrArg f (nativeUseBareInitialEquiv_reference v a)
  dsimp only [f] at h
  dsimp only [originalNodeJointLoadedBare,originalNodeBareWorkingColumn]
  exact h

/-- The complete original round-zero response on arbitrary jointly
loaded children and the original fresh encoder and use resources.
The same arbitrary native outer operator is applied to the actual
loaded 140-use input. -/
theorem originalNodeEncoderOuter_jointLoaded {n : ℕ}
    [Fintype (P.Ref node member)] [DecidableEq (P.Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (η : Children v → P.Ref node member → ℂ) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let p := originalNodeUsePads node member tr K child
    let E := P.originalNodeLoadedInputBasis node member split tr
    let L := nativeUseLayerInitialEquiv v split tr (P.Ref node member)
    let kids (x : Qubits ambient) (i : Fin 14) (j : Fin 3) := P.decoderPacketReport x (node.childPacket member i j)
    let kidPhase (x : Qubits ambient) := ∏ i : Fin 14, ∏ j : Fin 3,
      sign ((child i j).z ⬝ᵥ (kids x i j + (child i j).x))
    let kidPull (x : Qubits ambient) (i : Fin 14) (j : Fin 3) := rawZIndex π (child i j) (kids x i j)
    let fresh (x : Qubits ambient) (i : Fin 14) :=
      nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 ((L (E x)).1 i).2
    let resources (x : Qubits ambient) := (kidPhase x * η (kidPull x) (L (E x)).2) * (∏ i, fresh x i)
    let initial : QState ambient := fun x => encodeRegister v 42 π (originalNodeOuterKeys K)
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis place x).1 () * resources x
    let clear (a : RegisterBasis v 42) :=
      encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun a (_ : Unit) => outerEncodedPlus a) a ()
    let ψ (a : Fin 14 → Fin 6 → Report v) (r : P.Ref node member) :=
      clear (fun j => let f : Fin 3 × Fin 14 := finProdFinEquiv.symm j; a f.2 (f.1.natAdd 3)) *
        η (fun i j => a i (j.castAdd 3)) r
    let bare (a : NativeUseLayerBareRegister v 0 (P.Ref node member)) :=
      let x := nativeUseBareInitialEquiv v (P.Ref node member) a
      ψ x.1 x.2
    let padded := nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ nativeUseLayerFutureTensor v split tr b 0 bare
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ (G *ᵥ initial) =
      P.originalNodeEncoderOuter node member split tr F G *ᵥ padded := by
  intro place p E L kids kidPhase kidPull fresh resources initial clear ψ bare padded
  let B := ambientPacketBasis place
  have hIndependent (x : Qubits ambient) : resources (B.symm (0,(B x).2)) = resources x := by
    let y := B.symm (0,(B x).2)
    have hOutside (w : Fin ambient) (hw : w ∉ Set.range place) : y w = x w := by
      let s : AmbientPacketReference place := (B x).2
      have hPair : B y = (0,s) := B.apply_symm_apply (0,s)
      have hs := congrArg Prod.snd hPair
      exact (ambientPacketBasis_unused place y ⟨w,hw⟩).symm.trans
        ((congrFun hs ⟨w,hw⟩).trans (ambientPacketBasis_unused place x ⟨w,hw⟩))
    have hK (i : Fin 14) (j : Fin 3) : kids y i j = kids x i j :=
      P.originalNodeEncoder_child_fixed node member y x hOutside i j
    have hS := P.originalNodeLoadedInputBasis_encoderSpectators node member split tr y x hOutside
    have hT (i : Fin 14) : fresh y i = fresh x i :=
      congrArg (nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10) (hS.1 i)
    have hR : (L (E y)).2 = (L (E x)).2 := hS.2
    have hPull : kidPull y = kidPull x := by
      funext i j
      simp only [kidPull,hK]
    change resources y = resources x
    simp only [resources,kidPhase,hK,hT,hR,hPull]
  let enc := runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K)
  let eψ (a : Qubits 42) (_ : Unit) := outerEncodedPlus a
  let encoded : QState ambient := fun x => encodeRegister v 42 π enc eψ (B x).1 () * resources x
  have hBare : nativeUseLayerFutureTensor v split tr b 0 bare =
      fun a => ψ (fun i => ((L a).1 i).1) (L a).2 * ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((L a).1 i).2 := by
    funext a
    have h := nativeUseLayerFutureTensor_initial v split tr b bare a
    dsimp only [bare] at h
    rwa [Equiv.apply_symm_apply] at h
  have hLoaded (x : Qubits ambient) : padded (E x) = encoded x := by
    let φ (d : Children v) (a : RegisterBasis v 42) (r : P.Ref node member) := clear a * η d r
    have h := P.originalNodeInitialWorkingPad_jointChildren node member split tr π K child b φ x
    dsimp only at h
    change (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
        (fun a => ψ (fun i => ((L a).1 i).1) (L a).2 *
          ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((L a).1 i).2)) (E x) =
      kidPhase x * applyRegisterPads π enc (φ (kidPull x)) (B x).1 (L (E x)).2 * ∏ i, fresh x i at h
    unfold padded
    rw [hBare,h]
    have hEncode : applyRegisterPads π enc (φ (kidPull x)) (B x).1 (L (E x)).2 =
        encodeRegister v 42 π enc eψ (B x).1 () * η (kidPull x) (L (E x)).2 := by
      rw [← applyRegisterPads_encodeRegister]
      simp only [registerPads_explicit,φ,clear,eψ,mul_assoc]
    rw [hEncode]
    unfold encoded resources
    ring
  have hEq : encoded ∘ E.symm = padded := by
    funext a
    have h := (hLoaded (E.symm a)).symm
    rw [E.apply_symm_apply] at h
    simpa only [Function.comp_apply] using h
  have hResponse := P.originalNodeEncoderOuter_loaded node member split tr F G π (originalNodeOuterKeys K) resources hIndependent
  dsimp only at hResponse
  change _ = P.originalNodeEncoderOuter node member split tr F G *ᵥ (encoded ∘ E.symm) at hResponse
  rwa [hEq] at hResponse

/-- The original encoder equality with the loaded input named on both sides. -/
theorem originalNodeEncoderOuter_namedJointLoaded {n : ℕ}
    [Fintype (P.Ref node member)] [DecidableEq (P.Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (η : Children v → P.Ref node member → ℂ) :
    let p := originalNodeUsePads node member tr K child
    let initial := P.originalNodeJointCipherColumn node member split tr π K child b η
    let padded := nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseLayerFutureTensor v split tr b 0 (P.originalNodeJointLoadedBare node member η)
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ (G *ᵥ initial) =
    P.originalNodeEncoderOuter node member split tr F G *ᵥ padded := by
  dsimp only [originalNodeJointCipherColumn,originalNodeJointLoadedBare,originalNodeBareEncoderData]
  have H := P.originalNodeEncoderOuter_jointLoaded node member split tr π K child b F G η
  dsimp only at H
  exact H

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
