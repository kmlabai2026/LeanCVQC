import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeRetainedKeys

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5400
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open TrapCode CCZInjection Distillation GardenHose NativeFixedTranscript
open scoped Classical

/-- The original independently prepared gadget pads not opened at this node.
The chosen public member at each clock determines which endpoint is unused. -/
abbrev OriginalNodeUnopenedKeys (v : ℕ) :=
  Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Pad (Positions v)

/-- The pad variables actually used by the original 154-round node. -/
abbrev OriginalNodeOpenedKeys (v : ℕ) :=
  (Fin 14 → OriginalUsePads v) × (SyndromeRegisters (Pad (Positions v)) × DecoderPairKeys v)

private abbrev IncomingKeys (v : ℕ) := Fin 14 → RegisterKeys v 3
private abbrev FreshKeys (v : ℕ) := CCZNodeAuxPacket → Pad (Positions v)

private noncomputable def encodedOuterKeys (v : ℕ) : RegisterKeys v 42 ≃ RegisterKeys v 42 :=
  addressedCnotKeysEquiv id (threeBlockCNOTWord outerEncoderGates)

private theorem encodedOuterKeys_apply {v : ℕ} (key : RegisterKeys v 42) :
    encodedOuterKeys v key = runThreeBlockCnotKeys outerEncoderGates key :=
  (addressedCnotKeysEquiv_apply id _ key).trans (runThreeBlockCnotKeys_eq_word _ key).symm

attribute [local irreducible] encodedOuterKeys

private noncomputable def nodePhysicalKeys {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (key : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) :
    FreshKeys v × IncomingKeys v :=
  let un := (padComponents (Positions v))
  let use := key.1.1
  let outer := (encodedOuterKeys v).symm fun j =>
    let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    un ((use a.2).1 (useWire (a.1.natAdd 3)))
  let fresh (p : CCZNodeAuxPacket) : Pad (Positions v) := match p with
    | .inl (r,i) => outer (transversalAddress i r)
    | .inr (.inl (r,j)) => key.1.2.1.2 r j
    | .inr (.inr (.inl (r,j))) => key.1.2.1.1 r j
    | .inr (.inr (.inr (.inl (g,s)))) =>
      match CCZNodeAuxPacket.hadamardRoster.symm g with
      | .inl (i,h) => if s = 0 then un ((use i).2.1 h) else un ((use i).1 (useHadamardEndpoint h))
      | .inr j => if s = 0 then (key.1.2.2 j).1 else (key.1.2.2 j).2
    | .inr (.inr (.inr (.inr (.inl (i,g,(selection,half,t),s))))) =>
      if selection = member node i g then
        let j := tr.symm (t)
        let a := (use i).2.2 g
        if half then
          if s = 0 then un (a.firstLeft j) else un (a.firstRight j)
        else
          if s = 0 then un (a.secondLeft j) else un ((use i).1 (useControlledEndpoint g j))
      else key.2 i g ((half,t),s)
    | .inr (.inr (.inr (.inr (.inr (i,g,j))))) => un (((use i).2.2 g).lowerInput j)
  (fresh,fun i j => un ((use i).1 (useWire (j.castAdd 3))))

private theorem nodePhysicalKeys_outer {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (key : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) (r : Fin 3) (i : Fin 14) :
    (nodePhysicalKeys node member tr key).1 (CCZNodeAuxPacket.outer r i) =
      (encodedOuterKeys v).symm (fun j =>
        let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
        (padComponents (Positions v)) ((key.1.1 a.2).1 (useWire (a.1.natAdd 3)))) (transversalAddress i r) := by
  simp only [nodePhysicalKeys,CCZNodeAuxPacket.outer]

private theorem nodePhysicalKeys_left {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (key : FreshKeys v × IncomingKeys v) :
    nodePhysicalKeys node member tr
      ((originalNodeUsePads node member tr key.1 key.2,originalNodeCheckKeys key.1,originalNodeDecoderKeys key.1),
        fun i g a => key.1 (CCZNodeAuxPacket.gadget i g ((!(member node i g),a.1),a.2))) = key := by
  obtain ⟨K,child⟩ := key
  let p := originalNodeUsePads node member tr K child
  have hMagic (i : Fin 14) (j : Fin 3) :
      originalNodeUseInput K child i (j.castAdd 3) = child i j := by
    unfold originalNodeUseInput
    change (match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (finSumFinEquiv (.inl j)) with
      | .inl k => child i k
      | .inr k => _ ) = _
    rw [Equiv.symm_apply_apply]
  have hData (i : Fin 14) (j : Fin 3) :
      originalNodeUseInput K child i (j.natAdd 3) =
        runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i j) := by
    unfold originalNodeUseInput
    change (match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (finSumFinEquiv (.inr j)) with
      | .inl k => child i k
      | .inr k => _ ) = _
    rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · funext a
    rcases a with ⟨r,i⟩ | (⟨r,j⟩ | (⟨r,j⟩ | (⟨g,s⟩ | (⟨i,g,⟨selection,half,t⟩,s⟩ | ⟨i,g,j⟩))))
    · let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
      have h : (fun j => let a := E.symm j; (padComponents (Positions v))
          ((p a.2).1 (useWire (a.1.natAdd 3)))) = encodedOuterKeys v (originalNodeOuterKeys K) := by
        funext j
        change originalNativeUseKeys (p (E.symm j).2) (useWire ((E.symm j).1.natAdd 3)) = _
        dsimp only [p,originalNodeUsePads]
        rw [nodeUseOriginalPads_input,hData,encodedOuterKeys_apply]
        exact congrArg (runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K)) (E.apply_symm_apply j)
      change (encodedOuterKeys v).symm _ (E (r,i)) = _
      rw [h,Equiv.symm_apply_apply]
      change K (CCZNodeAuxPacket.outer (E.symm (E (r,i))).1 (E.symm (E (r,i))).2) = _
      rw [E.symm_apply_apply]
      rfl
    · rfl
    · rfl
    · obtain ⟨g,rfl⟩ := CCZNodeAuxPacket.hadamardRoster.surjective g
      rcases g with ⟨i,g⟩ | g <;> fin_cases s <;>
        simp [nodePhysicalKeys,CCZNodeAuxPacket.useH,CCZNodeAuxPacket.decoderH,CCZNodeAuxPacket.hadamard,
          originalNodeUsePads,nodeUseOriginalPads,useHadamardEndpoint,originalNodeDecoderKeys,Function.comp_def]
    · by_cases h : selection = member node i g
      · subst selection
        cases half <;> fin_cases s <;>
          simp [nodePhysicalKeys,originalNodeUsePads,nodeUseOriginalPads,useControlledEndpoint,
            CCZNodeAuxPacket.gadget,Function.comp_def]
      · have h' : (!(member node i g)) = selection := by
          cases hs : member node i g <;> cases selection <;> simp_all
        simp [nodePhysicalKeys,h,h',CCZNodeAuxPacket.gadget]
    · simp [nodePhysicalKeys,originalNodeUsePads,nodeUseOriginalPads,CCZNodeAuxPacket.lower]
  · funext i j
    change originalNativeUseKeys (p i) (useWire (j.castAdd 3)) = _
    dsimp only [p,originalNodeUsePads]
    rw [nodeUseOriginalPads_input,hMagic]

private theorem nodePhysicalKeys_right {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (key : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) :
    let q := nodePhysicalKeys node member tr key
    ((originalNodeUsePads node member tr q.1 q.2,originalNodeCheckKeys q.1,originalNodeDecoderKeys q.1),
      fun i g a => q.1 (CCZNodeAuxPacket.gadget i g ((!(member node i g),a.1),a.2))) = key := by
  intro q
  let qEnd := key.1.1
  let unpack := padComponents (Positions v)
  let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  let k (j : Fin 42) :=
    let a := E.symm j
    unpack ((qEnd a.2).1 (useWire (a.1.natAdd 3)))
  have he : originalNodeOuterKeys q.1 = (encodedOuterKeys v).symm k := by
    funext j
    change (nodePhysicalKeys node member tr key).1 (CCZNodeAuxPacket.outer (E.symm j).1 (E.symm j).2) = _
    rw [nodePhysicalKeys_outer]
    change ((encodedOuterKeys v).symm k) (E (E.symm j)) = _
    rw [E.apply_symm_apply]
  have hc : runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys q.1) = k := by
    exact (encodedOuterKeys_apply (originalNodeOuterKeys q.1)).symm.trans
      ((congrArg (encodedOuterKeys v) he).trans ((encodedOuterKeys v).apply_symm_apply k))
  have hw (i : Fin 14) (j : Fin 6) : originalNodeUseInput q.1 q.2 i j = unpack ((qEnd i).1 (useWire j)) := by
    let F : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    obtain ⟨t,rfl⟩ := F.surjective j
    unfold originalNodeUseInput
    change (match F.symm (F t) with
      | .inl j => q.2 i j
      | .inr j => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys q.1) (transversalAddress i j)) =
      unpack ((qEnd i).1 (useWire (F t)))
    rw [F.symm_apply_apply]
    cases t with
    | inl j => rfl
    | inr j =>
      change runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys q.1) (E (j,i)) =
        unpack ((qEnd i).1 (useWire (j.natAdd 3)))
      rw [hc]
      unfold k
      rw [E.symm_apply_apply]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      apply Prod.ext
      · funext a
        rcases a with j | (h | ⟨g,j⟩)
        · exact (congrArg unpack.symm (hw i j)).trans (unpack.symm_apply_apply _)
        · simp [q,originalNodeUsePads,nodeUseOriginalPads,nodePhysicalKeys,CCZNodeAuxPacket.useH,
            CCZNodeAuxPacket.hadamard,useHadamardEndpoint,Function.comp_def]
        · simp [q,originalNodeUsePads,nodeUseOriginalPads,nodePhysicalKeys,CCZNodeAuxPacket.gadget,
            useControlledEndpoint,Function.comp_def]
      · apply Prod.ext
        · funext h
          simp [q,originalNodeUsePads,nodeUseOriginalPads,nodePhysicalKeys,CCZNodeAuxPacket.useH,
            CCZNodeAuxPacket.hadamard,Function.comp_def]
        · funext g
          apply ControlledUseAuxiliaryPads.ext <;> funext j <;>
            simp [q,originalNodeUsePads,nodeUseOriginalPads,nodePhysicalKeys,CCZNodeAuxPacket.gadget,
              CCZNodeAuxPacket.lower,Function.comp_def]
    · apply Prod.ext
      · rfl
      · funext j
        apply Prod.ext <;>
          simp [q,originalNodeDecoderKeys,nodePhysicalKeys,CCZNodeAuxPacket.decoderH,CCZNodeAuxPacket.hadamard]
  · funext i g a
    have h : (!(member node i g)) ≠ member node i g := by cases member node i g <;> decide
    rcases a with ⟨⟨half,t⟩,s⟩
    simp [q,nodePhysicalKeys,CCZNodeAuxPacket.gadget,h]

/-- The entire original physical pad book decomposes into the pads
opened during this node and the retained original unopened member pads.
This includes the actual CNOT propagation of the 42 encoder keys. -/
noncomputable def originalNodeKeyTapeEquiv {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2) :
    (FreshKeys v × IncomingKeys v) ≃ OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v where
  toFun p := ((originalNodeUsePads node member tr p.1 p.2,originalNodeCheckKeys p.1,originalNodeDecoderKeys p.1),
    fun i g a => p.1 (CCZNodeAuxPacket.gadget i g ((!(member node i g),a.1),a.2)))
  invFun := nodePhysicalKeys node member tr
  left_inv := nodePhysicalKeys_left node member tr
  right_inv := nodePhysicalKeys_right node member tr

theorem originalNodeKeyTapeEquiv_opened {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (p : OriginalNodeOpenedKeys v) (u : OriginalNodeUnopenedKeys v) :
    let q := (originalNodeKeyTapeEquiv node member tr).symm (p,u)
    (originalNodeUsePads node member tr q.1 q.2,originalNodeCheckKeys q.1,originalNodeDecoderKeys q.1) = p := by
  intro q
  exact congrArg Prod.fst ((originalNodeKeyTapeEquiv node member tr).apply_symm_apply (p,u))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
