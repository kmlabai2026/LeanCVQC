import Theorems.Lem_QSampVerif_CCZNativeUseBankSeparation

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation GardenHose

/-- Number of original injection instructions already applied at each
public read boundary, with boundary ten denoting the complete invocation. -/
def useBankBoundaryInstructions (s : Fin 11) : ℕ :=
  if h : s.val < 10 then cczUseReadInstructionCount ⟨s.val,h⟩ else nativeUseInstructions.length

private def useBankHadamardRecipient (g : Fin 4) : UseBankPacket := .inr (.inl (g,1))

private def useBankControlledUpper (member : Fin 3 → Bool) (g : Fin 3) (r : Fin 2) : UseBankPacket :=
  .inr (.inr (.inl (g,((member g,false,false,r),1))))

/-- Route working labels through the exact original instruction chronology,
using the bank's fixed original resource addresses. -/
def useBankWorkingPrefix (member : Fin 3 → Bool) (s : Fin 11) : Fin 6 → Option UseBankPacket :=
  (nativeUseInstructions.take (useBankBoundaryInstructions s)).foldl
    (CCZNodeAuxPacket.routeUseInstruction useBankHadamardRecipient (useBankControlledUpper member)) (some ∘ Sum.inl)

theorem useBankWorkingPrefix_live (member : Fin 3 → Bool) (s : Fin 11) (r : Fin 6)
    (h : r.val < nativeUseWorkingCount s) : (useBankWorkingPrefix member s r).isSome = true := by
  fin_cases s <;> fin_cases r <;> first | rfl | simp [nativeUseWorkingCount] at h

/-- Remove the already consumed trailing addresses from the live chart. -/
def useBankWorkingRole (member : Fin 3 → Bool) (s : Fin 11) (r : Fin (nativeUseWorkingCount s)) : UseBankPacket :=
  let hw : nativeUseWorkingCount s ≤ 6 := by fin_cases s <;> decide
  let j := r.castLE hw
  (useBankWorkingPrefix member s j).get (useBankWorkingPrefix_live member s j r.isLt)

/-- The cleared trailing portion of the original working label table
contains no packet after its direct physical read. -/
theorem useBankWorkingPrefix_deleted (member : Fin 3 → Bool) (s : Fin 11) (r : Fin 6)
    (h : nativeUseWorkingCount s ≤ r.val) : useBankWorkingPrefix member s r = none := by
  fin_cases s <;> fin_cases r <;> first | rfl | simp [nativeUseWorkingCount] at h

theorem useBankWorkingRole_injective (member : Fin 3 → Bool) (s : Fin 11) :
    Function.Injective (useBankWorkingRole member s) := by
  intro r t h
  apply Fin.ext
  fin_cases s
  all_goals
    first | change Fin 6 at r t | change Fin 5 at r t | change Fin 4 at r t | change Fin 3 at r t
    fin_cases r <;> fin_cases t
    all_goals first | rfl | cases h

/-- Exact live physical working roles at every cut of one original use. -/
def CCZTreeNode.useWorkingBank {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (s : Fin 11) : Fin (nativeUseWorkingCount s) ↪ CCZTreePacket depth where
  toFun r := node.useBankPacket member i (useBankWorkingRole (member node i) s r)
  inj' := fun r t h => by
    have hh : (i,useBankWorkingRole (member node i) s r) = (i,useBankWorkingRole (member node i) s t) :=
      node.useBankPacket_injective member h
    exact useBankWorkingRole_injective (member node i) s (congrArg Prod.snd hh)

private def resolveUseBankPacket (i : Fin 14) : UseBankPacket → CCZResolvedUsePacket
  | .inl r => .inl r
  | .inr (.inl (g,s)) => .inr (CCZNodeAuxPacket.useH i g s)
  | .inr (.inr (.inl (g,e))) => .inr (CCZNodeAuxPacket.gadget i g e)
  | .inr (.inr (.inr (g,s))) => .inr (CCZNodeAuxPacket.lower i g s)

abbrev useBankResolved (i : Fin 14) : UseBankPacket → CCZResolvedUsePacket := resolveUseBankPacket i

private theorem resolveUseBankWorkingPrefix (i : Fin 14) (m : Fin 14 → Fin 3 → Bool) (s : Fin 10) (r : Fin 6) :
    (useWorkingAddress i s r).map (resolveUsePacket m) =
      (useBankWorkingPrefix (m i) s.castSucc r).map (resolveUseBankPacket i) := by
  unfold useWorkingAddress
  change (usePrefixAddress i (cczUseReadInstructionCount s) r).map (resolveUsePacket m) = _
  have h₁ := congrFun (resolveUsePrefixAddress i m (cczUseReadInstructionCount s)) r
  rw [h₁]
  unfold useBankWorkingPrefix useBankBoundaryInstructions
  rw [dif_pos (show s.castSucc.val < 10 from s.isLt)]
  have h₂ := congrFun (CCZNodeAuxPacket.routeUsePrefix_map (resolveUseBankPacket i)
    useBankHadamardRecipient (useBankControlledUpper (m i)) (nativeUseInstructions.take (cczUseReadInstructionCount s))
    (some ∘ Sum.inl)) r
  exact h₂.symm

/-- An active original input role corresponds to the same live working
slot in the common relative bank. -/
theorem useWorkingRole_eq_active (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (r : Fin (nativeUseWorkingCount s.castSucc)) :
    let j := r.castLE (show nativeUseWorkingCount s.castSucc ≤ 6 from by fin_cases s <;> decide)
    resolveUsePacket m (useActiveAddress i s j) = useBankResolved i (useBankWorkingRole (m i) s.castSucc r) := by
  intro j
  let work := useBankWorkingRole (m i) s.castSucc r
  have h : useBankWorkingPrefix (m i) s.castSucc j = some work :=
    (Option.some_get (useBankWorkingPrefix_live (m i) s.castSucc j r.isLt)).symm
  have hEq := resolveUseBankWorkingPrefix i m s j
  rw [h,Option.map_some] at hEq
  unfold useActiveAddress
  cases hRaw : useWorkingAddress i s j with
  | none => simp only [hRaw,Option.map_none,reduceCtorEq] at hEq
  | some a =>
    simp only [hRaw,Option.map_some,Option.some.injEq] at hEq
    exact hEq

/-- The exact active original working label read by the native compiler
agrees with the typed live bank on every genuine work coordinate. -/
theorem CCZTreeNode.useWorkingBank_eq_active {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (s : Fin 10) (r : Fin (nativeUseWorkingCount s.castSucc)) :
    let j := r.castLE (show nativeUseWorkingCount s.castSucc ≤ 6 from by fin_cases s <;> decide)
    node.useWorkingBank member i s.castSucc r =
      node.resolveUseAddress member i (resolveUsePacket (member node) (useActiveAddress i s j)) := by
  intro j
  let m := member node
  let work := useBankWorkingRole (m i) s.castSucc r
  have hAt : resolveUsePacket m (useActiveAddress i s j) = resolveUseBankPacket i work := useWorkingRole_eq_active m i s r
  change node.useBankPacket member i work = node.resolveUseAddress member i (resolveUsePacket m (useActiveAddress i s j))
  rw [hAt]
  rcases work with r | (⟨g,t⟩ | (⟨g,e⟩ | ⟨g,t⟩)) <;> rfl

/-- Once the invocation is complete, its three live packets are exactly
the ones exposed to the next syndrome stage. -/
theorem CCZTreeNode.useWorkingBank_terminal {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 3) :
    node.useWorkingBank member i 10 r = .inr (node,CCZNodeAuxPacket.useOutput (member node i) i r) := by
  fin_cases r <;> rfl

/-- The data endpoints of a controlled call are the two working roles in
its original live register, in gate control/target order. -/
def nativeUseControlledWorkingSite (g : Fin 3) : Fin 2 ↪ Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc) :=
  (nativeControlledSelect g).trans (finCongr (by fin_cases g <;> rfl)).toEmbedding

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)

/-- Exact placed live working packet basis at an original group boundary. -/
noncomputable def useWorkingPlace (s : Fin 11) : Fin (nativeUseWorkingCount s) × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.useWorkingBank member i s) P.place

/-- The two data inputs to every controlled Bell command are exactly the
specified current working packets, including earlier teleportations. -/
theorem useReadPlace_controlled_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (g : Fin 3) (r : Fin 2) (j : Fin (3*7^v)) :
    P.useReadPlace node member split tracks i (cczUseControlCut g)
      (cczUseControlledRoleIndex g (controlledInputSites split tracks r),j) =
      P.useWorkingPlace node member i (cczUseControlCut g).castSucc (nativeUseControlledWorkingSite g r,j) := by
  change P.place (node.resolveUseAddress member i (resolveUsePacket (member node)
    (cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g (controlledInputSites split tracks r)))),j) =
    P.place (node.useWorkingBank member i (cczUseControlCut g).castSucc (nativeUseControlledWorkingSite g r),j)
  rw [cczUseReadRole_controlled,controlledEndpointEquiv_data,node.useWorkingBank_eq_active]
  rfl

def controlledUseResourceAddress (g : Fin 3) : GadgetMemberEndpoint 2 ⊕ Fin 2 → CCZNodeAuxPacket
  | .inl a => CCZNodeAuxPacket.gadget i g ((member node i g,a.1),a.2)
  | .inr r => CCZNodeAuxPacket.lower i g r

/-- All remaining measured Bell inputs use the exact selected original
member endpoints and independently initialized lower packets. -/
theorem useReadPlace_controlled_resource (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (g : Fin 3) (p : Fin 8 × Bool) (e : GadgetMemberEndpoint 2 ⊕ Fin 2)
    (h : controlledEndpointEquiv split tracks (.inl p) = .inr e) (j : Fin (3*7^v)) :
    P.useReadPlace node member split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p,j) =
      P.place (.inr (node,controlledUseResourceAddress node member i g e),j) := by
  change P.place (node.resolveUseAddress member i (resolveUsePacket (member node)
    (cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p))),j) = _
  rw [cczUseReadRole_controlled,h]
  cases e with
  | inl a =>
    change P.place (.inr (node,if member node i g then _ else _),j) = _
    unfold controlledUseResourceAddress
    cases member node i g <;> rfl
  | inr r =>
    change P.place (.inr (node,if member node 0 0 then _ else _),j) = _
    split <;> rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
