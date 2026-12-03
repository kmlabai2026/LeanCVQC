import Theorems.Lem_QSampVerif_CCZNativeUseWorking
import Theorems.Lem_QSampVerif_NativePlacedHonestControlled

set_option autoImplicit false
set_option maxRecDepth 5300
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose Distillation

private theorem cczControlRoleCount (g : Fin 3) : 16 = cczUseReadRoleCount (cczUseControlCut g) := by
  fin_cases g <;> rfl

private def cczControlBellIndex : Fin 8 × Bool ≃ Fin 16 :=
  ((Equiv.refl (Fin 8)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- The pre/post controlled register counts coincide. -/
def nativeUseControlledNext (g : Fin 3) : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc) ≃
    Fin (nativeUseWorkingCount (cczUseControlCut g).succ) :=
  finCongr (by fin_cases g <;> rfl)

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)

/-- The current call's fresh auxiliary packets are all outside its starting
working register. Earlier resources may already have supplied working packets. -/
theorem useWorkingBank_ne_controlResource (g : Fin 3) (j : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc))
    (e : GadgetMemberEndpoint 2 ⊕ Fin 2) :
    node.useWorkingBank member i (cczUseControlCut g).castSucc j ≠ .inr (node,CCZGlobalPreparationLayout.controlledUseResourceAddress node member i g e) := by
  intro h
  cases e with
  | inl a =>
    have hh : (i,useBankWorkingRole (member node i) (cczUseControlCut g).castSucc j) =
        ((i,Sum.inr (Sum.inr (Sum.inl (g,((member node i g,a.1),a.2))))) : Fin 14 × UseBankPacket) :=
      node.useBankPacket_injective member h
    have he := congrArg Prod.snd hh
    fin_cases g
    · change Fin 5 at j
      fin_cases j <;> cases he
    · change Fin 4 at j
      fin_cases j <;> cases he
    · change Fin 3 at j
      fin_cases j <;> cases he
  | inr r =>
    have hh : (i,useBankWorkingRole (member node i) (cczUseControlCut g).castSucc j) =
        ((i,Sum.inr (Sum.inr (Sum.inr (g,r)))) : Fin 14 × UseBankPacket) :=
      node.useBankPacket_injective member h
    have he := congrArg Prod.snd hh
    fin_cases g
    · change Fin 5 at j
      fin_cases j <;> cases he
    · change Fin 4 at j
      fin_cases j <;> cases he
    · change Fin 3 at j
      fin_cases j <;> cases he

/-- The chosen controlled call replaces its two working rows by the two
actual upper output endpoints and keeps every other working address. -/
theorem useWorkingBank_controlled_next (g : Fin 3) (j : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc)) :
    node.useWorkingBank member i (cczUseControlCut g).succ (nativeUseControlledNext g j) =
      if j = nativeUseControlledWorkingSite g 0 then .inr (node,CCZNodeAuxPacket.upper i g (member node i g) 0)
      else if j = nativeUseControlledWorkingSite g 1 then .inr (node,CCZNodeAuxPacket.upper i g (member node i g) 1)
      else node.useWorkingBank member i (cczUseControlCut g).castSucc j := by
  fin_cases g
  · change Fin 5 at j
    fin_cases j <;> rfl
  · change Fin 4 at j
    fin_cases j <;> rfl
  · change Fin 3 at j
    fin_cases j <;> rfl

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3)

noncomputable def useControlledBellPlace : Fin 16 × Fin (3*7^v) ↪ Fin ambient :=
  (((finCongr (cczControlRoleCount g)).toEmbedding).prodMap (Function.Embedding.refl _)).trans
    (P.useReadPlace node member split tracks i (cczUseControlCut g))

theorem useEval_controlled_eq :
    packetCliffordEval (cczUseReadGateWord (cczUseControlCut g)) (cczUseReadWord (cczUseControlCut g))
      (P.useReadPlace node member split tracks i (cczUseControlCut g)) =
      nativeBellReadEval (pairs := 8) (P.useControlledBellPlace node member split tracks i g) := by
  fin_cases g <;> rfl

private theorem useControlledBellPlace_index (p : Fin 8 × Bool) (j : Fin (3*7^v)) :
    P.useControlledBellPlace node member split tracks i g (cczControlBellIndex p,j) =
      P.useReadPlace node member split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p,j) := rfl

/-- The actual four output packets of the selected original controlled member. -/
def useControlledOutputPacket (s : Fin 4) : CCZTreePacket depth :=
  .inr (node,controlledUseResourceAddress node member i g (.inl ((false,tracks s),1)))

private theorem output_outside_bell (s : Fin 4) (j : Fin (3*7^v)) :
    P.place (useControlledOutputPacket node member tracks i g s,j) ∉ Set.range
      (P.useControlledBellPlace node member split tracks i g) := by
  rintro ⟨⟨r,k⟩,h⟩
  obtain ⟨p,rfl⟩ := cczControlBellIndex.surjective r
  rw [P.useControlledBellPlace_index node member split tracks i g p k] at h
  rcases hp : controlledEndpointEquiv split tracks (.inl p) with d | e
  · have hd : p = controlledInputSites split tracks d := by
      apply Sum.inl.inj
      apply (controlledEndpointEquiv split tracks).injective
      rw [hp,controlledEndpointEquiv_data]
    subst p
    rw [P.useReadPlace_controlled_data node member i split tracks g d k] at h
    exact node.useWorkingBank_ne_controlResource member i g _ (.inl ((false,tracks s),1))
      (congrArg Prod.fst (P.place.injective h))
  · rw [P.useReadPlace_controlled_resource node member i split tracks g p e hp k] at h
    have he := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst (P.place.injective h)))
    change controlledUseResourceAddress node member i g e =
      controlledUseResourceAddress node member i g (.inl ((false,tracks s),1)) at he
    have hIn : e = .inl ((false,tracks s),1) := by
      rcases e with a | l
      · change CCZNodeAuxPacket.gadget i g ((member node i g,a.1),a.2) =
          CCZNodeAuxPacket.gadget i g ((member node i g,(false,tracks s)),1) at he
        have hh := congrArg (fun p : Fin 14 × Fin 3 × GadgetEndpoint 2 => p.2.2)
          (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he)))))
        exact congrArg Sum.inl (Prod.ext (congrArg (fun p : GadgetEndpoint 2 => p.1.2) hh)
          (congrArg (fun p : GadgetEndpoint 2 => p.2) hh))
      · cases he
    have hEnds : (Sum.inl p : NativeControlledEndpoint) = .inr s := by
      apply (controlledEndpointEquiv split tracks).injective
      rw [hp,controlledEndpointEquiv_output,hIn]
    cases hEnds

private theorem working_off_control_bell
    (r : NativeControlledUnselected (nativeUseControlledWorkingSite g)) (j : Fin (3*7^v)) :
    P.useWorkingPlace node member i (cczUseControlCut g).castSucc (r.1,j) ∉ Set.range
      (P.useControlledBellPlace node member split tracks i g) := by
  rintro ⟨⟨w,k⟩,h⟩
  obtain ⟨p,rfl⟩ := cczControlBellIndex.surjective w
  rw [P.useControlledBellPlace_index node member split tracks i g p k] at h
  rcases hp : controlledEndpointEquiv split tracks (.inl p) with d | e
  · have hd : p = controlledInputSites split tracks d := by
      apply Sum.inl.inj
      apply (controlledEndpointEquiv split tracks).injective
      rw [hp,controlledEndpointEquiv_data]
    subst p
    rw [P.useReadPlace_controlled_data node member i split tracks g d k] at h
    have he := congrArg Prod.fst ((P.useWorkingPlace node member i (cczUseControlCut g).castSucc).injective h)
    exact r.2 ⟨d,he⟩
  · rw [P.useReadPlace_controlled_resource node member i split tracks g p e hp k] at h
    exact node.useWorkingBank_ne_controlResource member i g r.1 e (congrArg Prod.fst (P.place.injective h.symm))

/-- Exact physically retained reference of the actual eight Bell reads. The
four selected resource outputs and all unmeasured working rows are read
without changing or tracing their basis coordinates. -/
noncomputable def useControlledSpectators {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (r : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g)) :
    NativeControlledReference v (nativeUseControlledWorkingSite g) Ref :=
  (fun s p => packetBit (r ⟨P.place (useControlledOutputPacket node member tracks i g s,finProdFinEquiv p),
      P.output_outside_bell node member split tracks i g s _⟩),
    fun j p => packetBit (r ⟨P.useWorkingPlace node member i (cczUseControlCut g).castSucc (j.1,finProdFinEquiv p),
      P.working_off_control_bell node member split tracks i g j _⟩),memory r)

/-- The actual pre-Bell coordinates are the two selected inputs followed
by the matching member's measured fresh resources. -/
noncomputable def useControlledBellPackets (x : Qubits ambient) : Fin 8 × Bool → Report v :=
  let w := bellPacketBasis v 8 (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).1
  packetData (fun j => (w j).1) (fun j => (w j).2)

theorem useControlledBellPackets_at (x : Qubits ambient) (r : Fin 8 × Bool) (p : Positions v) :
    P.useControlledBellPackets node member split tracks i g x r p =
      packetBit (x (P.useReadPlace node member split tracks i (cczUseControlCut g)
        (cczUseControlledRoleIndex g r,finProdFinEquiv p))) := by
  have hPair : P.useControlledBellPackets node member split tracks i g x r p =
      packetBit (x (P.useControlledBellPlace node member split tracks i g (cczControlBellIndex r,finProdFinEquiv p))) := by
    rcases r with ⟨j,b⟩
    cases b <;> rfl
  exact hPair.trans (congrArg (fun a : Fin ambient => packetBit (x a))
    (P.useControlledBellPlace_index node member split tracks i g r (finProdFinEquiv p)))

/-- Reassemble the two measured working inputs and all untouched working
inputs in the exact original order before the selected controlled group. -/
theorem useControlledInputBasis_eq {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (x : Qubits ambient) :
    let z := P.useControlledSpectators node member split tracks i g memory
      (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2
    let site := nativeUseControlledWorkingSite g
    (selectedRegister site (Report v)).symm
      (P.useControlledBellPackets node member split tracks i g x ∘ controlledInputSites split tracks,z.2.1) =
      (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).castSucc) x).1 := by
  intro z site
  funext j p
  by_cases h : j ∈ Set.range site
  · obtain ⟨r,rfl⟩ := h
    rw [selectedRegister_symm_used,Function.comp_apply,P.useControlledBellPackets_at node member split tracks i g,
      P.useReadPlace_controlled_data node member i split tracks g r (finProdFinEquiv p),ambientPacketBasis_used]
  · change (selectedRegister site (Report v)).symm
      (P.useControlledBellPackets node member split tracks i g x ∘ controlledInputSites split tracks,z.2.1)
        (⟨j,h⟩ : NativeControlledUnselected site).1 p = _
    rw [selectedRegister_symm_unused,ambientPacketBasis_used]
    rfl

/-- A separated honest controlled resource is the literal input of the
physical eight-pair factor theorem, on the same entangled working basis. -/
theorem useControlledInput_product {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v)) (out : Fin 4 → Pad (Positions v))
    (φ : RegisterBasis v (nativeUseWorkingCount (cczUseControlCut g).castSucc) → Ref → ℂ) (x : Qubits ambient) :
    let bell := P.useControlledBellPlace node member split tracks i g
    let z := P.useControlledSpectators node member split tracks i g memory (ambientPacketBasis bell x).2
    ambientHonestControlledState bell (nativeUseControlledWorkingSite g)
      (P.useControlledSpectators node member split tracks i g memory) split tracks π left right out (member node i g) φ x =
        φ (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).castSucc) x).1 z.2.2 *
          controlledResourceCipher split tracks π left right out (member node i g)
            (fun j => P.useControlledBellPackets node member split tracks i g x j.1) z.1 := by
  intro bell z
  have h := P.useControlledInputBasis_eq node member split tracks i g memory x
  dsimp only at h
  unfold ambientHonestControlledState ambientPacketState
  dsimp only
  change φ ((selectedRegister (nativeUseControlledWorkingSite g) (Report v)).symm
      (P.useControlledBellPackets node member split tracks i g x ∘ controlledInputSites split tracks,z.2.1)) z.2.2 * _ = _
  rw [h]
  rfl

/-- The controlled working output is the original live register chart for
the next command, with the physical upper endpoints in their actual rows. -/
theorem useControlledWorkingBasis_eq {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (x : Qubits ambient) :
    nativeControlledWorkingBasis (nativeUseControlledWorkingSite g) tracks
      (P.useControlledSpectators node member split tracks i g memory
        (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2) =
      (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).succ) x).1 ∘ nativeUseControlledNext g := by
  let site := nativeUseControlledWorkingSite g
  let z := P.useControlledSpectators node member split tracks i g memory
    (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2
  have hSelected (j : Fin 2) (p : Positions v) :
      nativeControlledWorkingBasis site tracks z (site j) p =
      (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).succ) x).1
        (nativeUseControlledNext g (site j)) p := by
    have hUpper : node.useWorkingBank member i (cczUseControlCut g).succ
        (nativeUseControlledNext g (site j)) = .inr (node,CCZNodeAuxPacket.upper i g (member node i g) j) := by
      have hNe : site 1 ≠ site 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (site.injective h)
      fin_cases j
      · change node.useWorkingBank member i (cczUseControlCut g).succ (nativeUseControlledNext g (site 0)) = _
        rw [node.useWorkingBank_controlled_next member i g,if_pos (show site 0 = nativeUseControlledWorkingSite g 0 from rfl)]
        rfl
      · change node.useWorkingBank member i (cczUseControlCut g).succ (nativeUseControlledNext g (site 1)) = _
        rw [node.useWorkingBank_controlled_next member i g,if_neg hNe,
          if_pos (show site 1 = nativeUseControlledWorkingSite g 1 from rfl)]
        rfl
    have hPacket : node.useWorkingBank member i (cczUseControlCut g).succ (nativeUseControlledNext g (site j)) =
        useControlledOutputPacket node member tracks i g (tracks.symm (false,j)) := by
      rw [hUpper]
      unfold useControlledOutputPacket
      rw [tracks.apply_symm_apply]
      rfl
    unfold nativeControlledWorkingBasis
    rw [selectedRegister_symm_used,ambientPacketBasis_used]
    change packetBit (x (P.place (useControlledOutputPacket node member tracks i g (tracks.symm (false,j)),finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (cczUseControlCut g).succ
        (nativeUseControlledNext g (site j)),finProdFinEquiv p)))
    rw [hPacket]

  funext j p
  change nativeControlledWorkingBasis site tracks z j p = _
  by_cases hj : j ∈ Set.range site
  · obtain ⟨r,rfl⟩ := hj
    exact hSelected r p
  · have h0 : j ≠ site 0 := fun h => hj ⟨0,h.symm⟩
    have h1 : j ≠ site 1 := fun h => hj ⟨1,h.symm⟩
    have hPacket := node.useWorkingBank_controlled_next member i g j
    rw [if_neg h0,if_neg h1] at hPacket
    change nativeControlledWorkingBasis site tracks z (⟨j,hj⟩ : NativeControlledUnselected site).1 p = _
    unfold nativeControlledWorkingBasis
    rw [selectedRegister_symm_unused,Function.comp_apply,ambientPacketBasis_used]
    change packetBit (x (P.place (node.useWorkingBank member i (cczUseControlCut g).castSucc j,finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (cczUseControlCut g).succ
        (nativeUseControlledNext g j),finProdFinEquiv p)))
    rw [hPacket]

/-- The original four upper/lower output packets and the retained working
register appear with the exact fixed-key controlled branch coefficient. -/
theorem useControlledCommand_honestFactor {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (keys : RegisterKeys v (nativeUseWorkingCount (cczUseControlCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (cczUseControlCut g).castSucc) → Ref → ℂ)
    (hKeys : packetData left right ∘ controlledInputSites split tracks = keys ∘ nativeUseControlledWorkingSite g)
    (x : Qubits ambient) :
    let place := P.useControlledBellPlace node member split tracks i g
    let site := nativeUseControlledWorkingSite g
    let chart := P.useControlledSpectators node member split tracks i g memory
    let E := packetCliffordEval (cczUseReadGateWord (cczUseControlCut g)) (cczUseReadWord (cczUseControlCut g))
      (P.useReadPlace node member split tracks i (cczUseControlCut g))
    let raw := nativeBellRawPair (v := v) (pairs := 8) (HonestSourceEval.evalReport E (16*(3*7^v)) x)
    let z := chart (ambientPacketBasis place x).2
    let a := (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).succ) x).1 ∘ nativeUseControlledNext g
    let down := fun j => z.1 (tracks.symm (true,j))
    let c := member node i g
    runLayered E.circ
      (ambientHonestControlledState place site chart split tracks π left right out c (encodeRegister v _ π keys ψ)) x =
      match decodeBellPairs v 8 π left right raw with
      | none => 0
      | some label => controlledCNOTRawScalar split tracks π left right out c raw label down *
          encodeRegister v _ π (controlledRegisterKeys site split tracks π keys out c label)
            (if c then logicalCNOTAt site ψ else ψ) a z.2.2 := by
  intro place site chart E raw z a down c
  let F := nativeBellReadEval (pairs := 8) place
  have he : E = F := P.useEval_controlled_eq node member split tracks i g
  have hCommand : (E.circ : Layered ambient) = (F.circ : Layered ambient) := by
    exact congrArg Prod.fst (EvalCircuit.restrictWires_congr (ambient := ambient) (show E.N = ambient from rfl)
      (show F.N = ambient from rfl) he)
  have hRaw : raw = bellPacketBasis v 8 (ambientPacketBasis place x).1 := by
    have hReports : HonestSourceEval.evalReport E (16*(3*7^v)) x = HonestSourceEval.evalReport F (16*(3*7^v)) x := by
      exact EvalCircuit.evalReport_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl) he _ x
    have hPaired : raw = nativeBellRawPair (v := v) (pairs := 8) (HonestSourceEval.evalReport F (16*(3*7^v)) x) :=
      congrArg (nativeBellRawPair (v := v) (pairs := 8)) hReports
    exact hPaired.trans (nativeBellReadEval_rawPairs (v := v) (pairs := 8) (ambient := ambient) place x)
  have hA : a = nativeControlledWorkingBasis site tracks z :=
    (P.useControlledWorkingBasis_eq node member split tracks i g memory x).symm
  let input : QState ambient :=
    ambientHonestControlledState place site chart split tracks π left right out c (encodeRegister v _ π keys ψ)
  let result (word : Fin 8 → BellRecord v) (working : RegisterBasis v (nativeUseWorkingCount (cczUseControlCut g).castSucc)) :=
    match decodeBellPairs v 8 π left right word with
    | none => 0
    | some label => controlledCNOTRawScalar split tracks π left right out c word label down *
        encodeRegister v _ π (controlledRegisterKeys site split tracks π keys out c label)
          (if c then logicalCNOTAt site ψ else ψ) working z.2.2
  change @runLayered ambient E.circ input x = result raw a
  calc
    _ = @runLayered ambient F.circ input x := congrArg (fun C : Layered ambient => @runLayered ambient C input x) hCommand
    _ = result (bellPacketBasis v 8 (ambientPacketBasis place x).1) (nativeControlledWorkingBasis site tracks z) :=
      nativeBellReadEval_honestControlledFactor (v := v) (ambient := ambient) place site chart split tracks π left right out c keys ψ hKeys x
    _ = _ := congrArg₂ result hRaw.symm hA.symm

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
