import Theorems.Lem_QSampVerif_CCZNativeTreePreparedGadgets
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalHonest

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2350000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation GardenHose PauliBinary
open scoped Classical Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth)

private abbrev CnotRows (v : ℕ) := PreparationTreeKind.cnotPair.resourceRows v

/-- Physical wire chart of one original independently selected gadget job
in its first physical leaf, exactly where the four-ary root is retained. -/
noncomputable def nodeGadgetPlace (i : Fin 14) (g : Fin 3) : Fin (CnotRows v) ↪ Fin ambient where
  toFun j :=
    let a := (gadgetTerminalLayout v).symm j
    P.place (.inr (node,CCZNodeAuxPacket.gadget i g a.1),a.2)
  inj' := by
    intro a b e
    let E := (gadgetTerminalLayout v).symm
    have hp := P.place.injective e
    apply E.injective
    have h : (E a).1 = (E b).1 := by
      have he := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst hp))
      exact congrArg (fun t : Fin 14 × Fin 3 × GadgetEndpoint 2 => t.2.2)
        (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he)))))
    have hSecond := congrArg (fun z : CCZTreePacket depth × Fin (3*7^v) => z.2) hp
    exact Prod.ext h hSecond

theorem nodeGadgetPlace_at (i : Fin 14) (g : Fin 3) (e : GadgetEndpoint 2) (j : Fin (3*7^v)) :
    P.nodeGadgetPlace node i g (gadgetTerminalLayout v (e,j)) =
      P.place (.inr (node,CCZNodeAuxPacket.gadget i g e),j) := by
  let E := gadgetTerminalLayout v
  change P.place (.inr (node,CCZNodeAuxPacket.gadget i g (E.symm (E (e,j))).1),(E.symm (E (e,j))).2) = _
  rw [Equiv.symm_apply_apply]

def nodeGadgetJob (i : Fin 14) (g : Fin 3) : Fin (cczGlobalJobs depth before after).length :=
  cczGlobalAuxJob before after node (.inr (.inr (.inr (finProdFinEquiv (i,g),((false,false,false,0),0)))))

theorem nodeGadgetJob_kind (i : Fin 14) (g : Fin 3) :
    (cczGlobalJobs depth before after)[nodeGadgetJob (before:=before) (after:=after) node i g] =
      PreparationTreeKind.cnotPair :=
  cczGlobalAuxJob_kind before after node _

private theorem nodeGadgetJob_any (i : Fin 14) (g : Fin 3) (e : GadgetEndpoint 2) :
    cczGlobalAuxJob before after node (.inr (.inr (.inr (finProdFinEquiv (i,g),e)))) =
      nodeGadgetJob (before:=before) (after:=after) node i g := rfl

/-- The native decoration acts on the exact selected roster entry assigned
to this Section 10 node, invocation and controlled cut. -/
theorem nodeGadgetPlace_originalRoster (i : Fin 14) (g : Fin 3) (j : Fin (CnotRows v)) :
    let jobs := cczGlobalJobs depth before after
    let job := nodeGadgetJob (before:=before) (after:=after) node i g
    let h := nodeGadgetJob_kind (before:=before) (after:=after) node i g
    let fit : 0 < jobs[job].realCopies depth := by rw [h]; exact Nat.pow_pos (by decide)
    P.nodeGadgetPlace node i g j =
      preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
        jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit
        ⟨job,⟨0,fit⟩,Fin.cast (congrArg (fun k => k.resourceRows v) h.symm) j⟩ := by
  intro jobs job h fit
  obtain ⟨⟨r,p⟩,rfl⟩ := (gadgetTerminalLayout v).surjective j
  exact (P.nodeGadgetPlace_at node i g r p).trans rfl

/-- The original four-ary root keys before the terminal decoration of
the selected original gadget-pair job. -/
noncomputable def nodeGadgetBareKeys (i : Fin 14) (g : Fin 3) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    RegisterKeys v 32 :=
  let p : GadgetEndpoint 2 := ((false,false,false,0),0)
  let origin := P.originalPacketKey (.inr (node,CCZNodeAuxPacket.gadget i g p)) hDigits
  distillationReplayPacketKey (PreparationTreeKind.cnotPair.distillationOrientation v) origin.bank 0 depth

private theorem preparedCnotPacketKey {kind : PreparationTreeKind} (h : kind = .cnotPair) (v : ℕ)
    (bank : List (Str × List Str)) (first height : ℕ) (row : Fin 32) :
    nativePreparedPacketKeys kind v bank first height (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) row) =
      gadgetTerminalPacketKeys
        (distillationReplayPacketKey (PreparationTreeKind.cnotPair.distillationOrientation v) bank first height) row := by
  subst kind
  rfl

/-- The verifier's original parsed auxiliary key is the exact restored
four-ary root mask followed by the literal terminal decoration update. -/
theorem nodeGadgetBareKeys_after (i : Fin 14) (g : Fin 3) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (e : GadgetEndpoint 2) :
    P.originalPacketPad (.inr (node,CCZNodeAuxPacket.gadget i g e)) hDigits =
      gadgetTerminalPacketKeys (P.nodeGadgetBareKeys node i g hDigits) (PreparationTreeKind.cnotGadgetEndpoints e) := by
  let jobs := cczGlobalJobs depth before after
  let job := nodeGadgetJob (before:=before) (after:=after) node i g
  let key := nodeGadgetJob_kind (before:=before) (after:=after) node i g
  let kind := jobs[job]
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  let bank := L.distillationBank P.keys
  let row := PreparationTreeKind.cnotGadgetEndpoints e
  change nativePreparedPacketKeys kind v bank 0 depth (Fin.cast (congrArg PreparationTreeKind.logicalWires key.symm) row) =
    gadgetTerminalPacketKeys
      (distillationReplayPacketKey (PreparationTreeKind.cnotPair.distillationOrientation v) bank 0 depth) row
  exact preparedCnotPacketKey key v bank 0 depth row

/-- The actual terminal command on this node's prepared four-ary gadget
root outputs both independently keyed controlled members consumed later
by the exact 154-command Section 10 branch. -/
theorem nodeGadgetDecoration_honest (i : Fin 14) (g : Fin 3) (order : Bool)
    (keys : RegisterKeys v 32) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range (P.nodeGadgetPlace node i g) → x j = y j) → η x = η y) :
    let q := P.nodeGadgetPlace node i g
    let flat := gadgetPermuteEndpoints (gadgetTerminalLayout v) P.π
    let before := wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ gadgetWholePairPhysicalAmplitudes flat order false
    let K (a : GadgetEndpoint 2) := gadgetTerminalPacketKeys keys (PreparationTreeKind.cnotGadgetEndpoints a)
    runLayered (gadgetTerminalEval v q).circ (fun x => before ((bitsEquiv _).symm (x ∘ q)) * η x) =
      fun x =>
        (∏ m : Bool, indexedCipherColumn (PreparationTreeKind.reportPerm v P.π)
          (fun e : GadgetMemberEndpoint 2 => K ((m,e.1),e.2))
          (decoratedRoutedMember (m ^^ order) 0 1)
          (fun e => P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((m,e.1),e.2)))) * η x := by
  intro q flat before K
  have h := gadgetTerminalEval_honestIndexedPair q P.π order keys η hη
  refine h.trans ?_
  funext x
  apply congrArg (fun a : ℂ => a * η x)
  apply Finset.prod_congr rfl
  intro m _
  apply congrArg (indexedCipherColumn (PreparationTreeKind.reportPerm v P.π)
    (fun e : GadgetMemberEndpoint 2 => K ((m,e.1),e.2)) (decoratedRoutedMember (m ^^ order) 0 1))
  funext e p
  exact congrArg (fun j : Fin ambient => packetBit (x j)) (P.nodeGadgetPlace_at node i g ((m,e.1),e.2) (finProdFinEquiv p))

/-- The literal original decoration supplies the exact two reused
member columns of the honest CCZ prepared input and the original
verifier's terminal packet keys. -/
theorem nodeGadgetDecoration_fromRoster (i : Fin 14) (g : Fin 3) (order : Bool)
    (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range (P.nodeGadgetPlace node i g) → x j = y j) → η x = η y) :
    let q := P.nodeGadgetPlace node i g
    let flat := gadgetPermuteEndpoints (gadgetTerminalLayout v) P.π
    let before := wordPadMatrix (flattenGadgetPacketKeys (P.nodeGadgetBareKeys node i g hDigits)) *ᵥ
      gadgetWholePairPhysicalAmplitudes flat order false
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    runLayered (gadgetTerminalEval v q).circ (fun x => before ((bitsEquiv _).symm (x ∘ q)) * η x) =
      fun x => (∏ m : Bool, P.placedDecoratedMember node (PreparationTreeKind.reportPerm v P.π) K i g m order x) * η x := by
  intro q flat before K
  refine (P.nodeGadgetDecoration_honest node i g order (P.nodeGadgetBareKeys node i g hDigits) η hη).trans ?_
  funext x
  apply congrArg (fun a : ℂ => a * η x)
  apply Finset.prod_congr rfl
  intro m _
  unfold placedDecoratedMember K
  simp only [P.nodeGadgetBareKeys_after node i g hDigits]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
