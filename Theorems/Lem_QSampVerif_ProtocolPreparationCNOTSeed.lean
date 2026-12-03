import Theorems.Lem_QSampVerif_ProtocolPreparationLogicalSeeds
import Theorems.Lem_QSampVerif_GadgetIndexedEncoding

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation
open scoped Classical

noncomputable section

private theorem cnotGadgetPairWire_disjoint (order : Bool) (s t : GadgetSlot 2) (h : s ≠ t) :
    Disjoint (Set.range (cnotGadgetPairWire order t)) (Set.range (cnotGadgetPairWire order s)) := by
  refine Set.disjoint_left.mpr ?_
  rintro r ⟨i,hi⟩ ⟨j,hj⟩
  have hPair := ((gadgetEndpointLayout order).trans cnotGadgetEndpoints).injective (hj.trans hi.symm)
  exact h (congrArg Prod.fst hPair)

private theorem cnotGadgetPairWire_cover (order : Bool) (r : Fin (16*2)) :
    ∃ (s : GadgetSlot 2) (i : Fin 2), cnotGadgetPairWire order s i = r := by
  obtain ⟨⟨s,i⟩,hr⟩ := ((gadgetEndpointLayout order).trans cnotGadgetEndpoints).surjective r
  exact ⟨s,i,hr⟩

private theorem cnotSeed_zeroFactors (order : Bool) :
    let bank (j : Fin 16) := cnotGadgetPairWire order (cnotGadgetSlotOrder j)
    blockProduct bank (fun _ => zeroState 2) (fun _ => 1) = zeroState (16*2) := by
  intro bank
  funext x
  change (∏ j, zeroState 2 (x ∘ bank j)) * 1 = zeroState (16*2) x
  rw [mul_one]
  by_cases hx : x = (fun _ => false)
  · subst x
    simp [zeroState]
  · obtain ⟨r,hr⟩ : ∃ r, x r ≠ false := by simpa only [funext_iff,not_forall] using hx
    obtain ⟨s,i,hr'⟩ := cnotGadgetPairWire_cover order r
    obtain ⟨j,rfl⟩ := cnotGadgetSlotOrder.surjective s
    rw [zeroState,if_neg hx]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold zeroState
    apply if_neg
    intro he
    have ht := congrFun he i
    change x (cnotGadgetPairWire order (cnotGadgetSlotOrder j) i) = false at ht
    rw [hr'] at ht
    exact hr ht

theorem logicalSeed_cnotPair_epr (order : Bool) (x : Qubits (16*2)) :
    runLayer (PreparationTreeKind.cnotPair.logicalWord order) (zeroState (16*2)) x =
      ∏ s : GadgetSlot 2, epr (x (cnotGadgetPairWire order s 0)) (x (cnotGadgetPairWire order s 1)) := by
  let bank (j : Fin 16) := cnotGadgetPairWire order (cnotGadgetSlotOrder j)
  let EPR : Layered 2 := [[Instr.h 0,Instr.cnot 0 1 (by decide)]]
  have hDisjoint (i j : Fin 16) (h : i ≠ j) : Disjoint (Set.range (bank j)) (Set.range (bank i)) :=
    cnotGadgetPairWire_disjoint order _ _ (cnotGadgetSlotOrder.injective.ne h)
  rw [logicalWord_cnotPair]
  change runLayer ((List.finRange 16).flatMap fun i => (Steane.embedCircuit (bank i) EPR).flatten) (zeroState (16*2)) x = _
  rw [← cnotSeed_zeroFactors order,runLayer_blockProduct bank EPR (fun _ => 1) hDisjoint (fun _ _ _ => rfl)
    _ (List.nodup_finRange 16)]
  simp only [List.mem_finRange,if_true,blockProduct,mul_one]
  have hEPR (j : Fin 16) : runLayered EPR (zeroState 2) (x ∘ bank j) =
      epr (x (cnotGadgetPairWire order (cnotGadgetSlotOrder j) 0)) (x (cnotGadgetPairWire order (cnotGadgetSlotOrder j) 1)) :=
    logicalSeed_epr (x ∘ bank j)
  simp only [hEPR]
  exact cnotGadgetSlotOrder.prod_comp (fun s => epr (x (cnotGadgetPairWire order s 0)) (x (cnotGadgetPairWire order s 1)))

private theorem routedPairEndpoint (order member : Bool) (s : GadgetMemberSlot 2) (i : Fin 2) :
    cnotGadgetPairWire order (member,s) i =
      cnotGadgetEndpoints ((member,(memberSwapEndpoint (member ^^ order) (s,i)).1),(memberSwapEndpoint (member ^^ order) (s,i)).2) := by
  rcases s with ⟨layer,track,q⟩
  fin_cases i <;> rfl

/-- The sixteen original pairs factor into the two ordered routed members
consumed by the controlled CNOT preparation. -/
theorem logicalSeed_cnotPair (order : Bool) (x : Qubits (16*2)) :
    runLayer (PreparationTreeKind.cnotPair.logicalWord order) (zeroState (16*2)) x =
      ∏ member : Bool, bareRoutedMember 2 (member ^^ order) false
        (fun e => x (cnotGadgetEndpoints ((member,e.1),e.2))) := by
  rw [logicalSeed_cnotPair_epr,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro member _
  unfold bareRoutedMember
  apply Finset.prod_congr rfl
  intro s _
  rw [routedPairEndpoint,routedPairEndpoint]
  have h (a b : Bool) : epr a b = bellPairLogical a b := by
    cases a <;> cases b <;> simp [epr,bellPairLogical,Complex.ofReal_inv]
  simp [slotLogical,h]

theorem terminalResourceState_cnotPair (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.cnotPair.physicalWires v+2) → RealCopyWireKey)
    (x : Qubits (PreparationTreeKind.cnotPair.resourceRows v)) :
    let pads : RegisterKeys v (16*2) := PreparationTreeKind.cnotPair.terminalRegisterPads v keys
    let report : RegisterBasis v (16*2) := PreparationTreeKind.cnotPair.resourceReportEquiv v x
    PreparationTreeKind.cnotPair.terminalResourceState v order π keys x =
      ∏ member : Bool, indexedCipherColumn (reportPerm v π) (fun e : GadgetMemberEndpoint 2 => pads (cnotGadgetEndpoints ((member,e.1),e.2)))
        (bareRoutedMember 2 (member ^^ order) false)
        (fun e => report (cnotGadgetEndpoints ((member,e.1),e.2))) := by
  intro pads report
  let e : Bool × GadgetMemberEndpoint 2 ≃ Fin (16*2) := (Equiv.prodAssoc _ _ _).symm.trans cnotGadgetEndpoints
  let ψ (x : Qubits (16*2)) := runLayer (PreparationTreeKind.cnotPair.logicalWord order) (zeroState (16*2)) x
  change indexedCipherColumn (reportPerm v π) pads ψ report = _
  rw [← indexedCipherColumn_reindex e]
  have hSeed (b : Bool × GadgetMemberEndpoint 2 → Bool) :
      ψ (b ∘ e.symm) = ∏ member : Bool, bareRoutedMember 2 (member ^^ order) false (fun p => b (member,p)) := by
    unfold ψ
    rw [logicalSeed_cnotPair]
    apply Finset.prod_congr rfl
    intro member _
    congr 1
    funext p
    change b (e.symm (e (member,p))) = _
    rw [Equiv.symm_apply_apply]
  rw [funext hSeed,indexedCipherColumn_product]
  rfl

end

end QSampVerif.PreparationTreeKind
