import Theorems.Lem_QSampVerif_CCZNativeRosterRetained
import Theorems.Lem_QSampVerif_CCZNativeUseLayout
import Theorems.Lem_QSampVerif_GadgetNativeResourceChart

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval CCZInjection GardenHose

/-- A port comes from one of the six already active input packets or
from a fresh auxiliary job in the same node's accepted roster. -/
abbrev CCZUsePacketChoice := Fin 6 ⊕ CCZPacketChoice

def useHadamard (i : Fin 14) (g : Fin 4) (s : Fin 2) : CCZUsePacketChoice :=
  .inr (CCZPacketChoice.fixed (CCZNodeAuxPacket.useH i g s))

def useGadget (i : Fin 14) (g : Fin 3) (e : Distillation.GadgetMemberEndpoint 2) : CCZUsePacketChoice :=
  let f (b : Bool) := CCZNodeAuxPacket.gadget i g ((b,e.1),e.2)
  .inr ⟨(i,g),f false,f true⟩

private def useUpper (i : Fin 14) (g : Fin 3) (r : Fin 2) : CCZUsePacketChoice :=
  useGadget i g ((false,false,r),1)

private def useLower (i : Fin 14) (g : Fin 3) (r : Fin 2) : CCZUsePacketChoice :=
  .inr (CCZPacketChoice.fixed (CCZNodeAuxPacket.lower i g r))

/-- The ten original measurement groups are the filtered chronology of
the actual native injection instruction word. -/
def cczUseReadGroup (s : Fin 10) : NativeUseGroup :=
  ![.hadamard 0,.direct 0,.hadamard 1,.controlled 0,.hadamard 2,
    .direct 1,.controlled 1,.direct 2,.controlled 2,.hadamard 3] s

theorem cczUseReadGroup_eq (s : Fin 10) : cczUseReadGroup s = nativeUseLayerGroup s := by
  fin_cases s <;> rfl

/-- Number of literal instructions strictly before each read, including
the CNOT prelude and any earlier verifier-only Pauli frame changes. -/
private def beforeRead (s : Fin 10) : ℕ := ![2,4,5,6,7,9,10,12,13,15] s

abbrev cczUseReadInstructionCount := beforeRead

/-- The working packet before the given chronological instruction index.
Read or teleported packets have been removed from their old working roles. -/
def usePrefixAddress (i : Fin 14) (instructions : ℕ) (w : Fin 6) : Option CCZUsePacketChoice :=
  (nativeUseInstructions.take instructions).foldl
    (CCZNodeAuxPacket.routeUseInstruction (fun g => useHadamard i g 1) (useUpper i)) (some ∘ Sum.inl) w

/-- Live working packet on entry to a grouped native read. -/
def useWorkingAddress (i : Fin 14) (s : Fin 10) (w : Fin 6) : Option CCZUsePacketChoice :=
  usePrefixAddress i (beforeRead s) w

/-- Total address query used by the native read compiler. For schedules
using this query, liveness is established separately. -/
def useActiveAddress (i : Fin 14) (s : Fin 10) (w : Fin 6) : CCZUsePacketChoice :=
  (useWorkingAddress i s w).getD (.inl w)

private def useControlledWires (g : Fin 3) (j : Fin 2) : Fin 6 := ![![0,1],![0,2],![1,2]] g j

private def useControlledReadAddress (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (g : Fin 3) (p : Fin 8 × Bool) : CCZUsePacketChoice :=
  match controlledEndpointEquiv split tracks (.inl p) with
  | .inl j => useActiveAddress i s (useControlledWires g j)
  | .inr (.inl e) => useGadget i g e
  | .inr (.inr j) => useLower i g j

private def bellSlots : Fin 16 ≃ Fin 8 × Bool :=
  (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm.trans
    ((Equiv.refl (Fin 8)).prodCongr finTwoEquiv)

private def useControlledReadAddresses (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (g : Fin 3) : List CCZUsePacketChoice :=
  List.ofFn fun j : Fin 16 => useControlledReadAddress split tracks i s g (bellSlots j)

/-- Addresses of the data, two lower input packets, and selected member
of the actual controlled Bell bank, in native `Fin 8 × Bool` order. -/
theorem useControlledReadAddress_cases (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (g : Fin 3) (p : Fin 8 × Bool) :
    useControlledReadAddress split tracks i s g p =
      Sum.elim (useActiveAddress i s ∘ useControlledWires g) (Sum.elim (useGadget i g) (useLower i g))
        (controlledEndpointEquiv split tracks (.inl p)) := by
  unfold useControlledReadAddress
  rcases controlledEndpointEquiv split tracks (.inl p) with j | (e | j) <;> rfl

private def hRows (i : Fin 14) (s : Fin 10) (w : Fin 6) (g : Fin 4) : List CCZUsePacketChoice :=
  [useActiveAddress i s w,useHadamard i g 0]

/-- Exact register operands at each of the ten actual grouped reads.
The first list has four extra roles for the two prelude CNOTs. The
second has the target role of its prelude CNOT. The measured roles at
either cut start at index zero. -/
def cczUseReadAddresses (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : List CCZUsePacketChoice :=
  ![hRows i 0 5 0 ++ [.inl 0,.inl 3,.inl 1,.inl 4],
    [useActiveAddress i 1 5,.inl 2],
    hRows i 2 1 1,
    useControlledReadAddresses split tracks i 3 0,
    hRows i 4 1 2,
    [useActiveAddress i 5 4],
    useControlledReadAddresses split tracks i 6 1,
    [useActiveAddress i 7 3],
    useControlledReadAddresses split tracks i 8 2,
    hRows i 9 2 3] s

def cczUseReadRoleCount (s : Fin 10) : ℕ := ![6,2,2,16,2,1,16,1,16,2] s

theorem cczUseReadAddresses_length (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : (cczUseReadAddresses split tracks i s).length = cczUseReadRoleCount s := by
  fin_cases s <;> rfl

def cczUseReadRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) : CCZUsePacketChoice :=
  (cczUseReadAddresses split tracks i s)[r.val]'(r.isLt.trans_eq (cczUseReadAddresses_length split tracks i s).symm)

/-- Every needed working-labelled input of a read is still active in
the literal instruction prefix. In particular the total formula using
`getD` never falls back on a deleted measured packet at these cuts. -/
theorem cczUseWorkingAddress_active_input (i : Fin 14) :
    (useWorkingAddress i 0 5).isSome ∧ (useWorkingAddress i 1 5).isSome ∧
    (useWorkingAddress i 2 1).isSome ∧ (useWorkingAddress i 3 0).isSome ∧
    (useWorkingAddress i 3 1).isSome ∧ (useWorkingAddress i 4 1).isSome ∧
    (useWorkingAddress i 5 4).isSome ∧ (useWorkingAddress i 6 0).isSome ∧
    (useWorkingAddress i 6 2).isSome ∧ (useWorkingAddress i 7 3).isSome ∧
    (useWorkingAddress i 8 1).isSome ∧ (useWorkingAddress i 8 2).isSome ∧
    (useWorkingAddress i 9 2).isSome := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The exact two CNOTs and the exact subsequent CNOT in the loaded
native preparation have these working-row pullbacks. -/
theorem cczUsePrelude_zero (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseRegister v split tracks 0 Unit) :
    (nativeUseCutPrelude v split tracks 0 Unit x).1 =
      nativeCNOTAtEquiv (n := 6) (useAddressPair 0 3 (by decide))
        (nativeCNOTAtEquiv (n := 6) (useAddressPair 1 4 (by decide)) x.1) := rfl

theorem cczUsePrelude_one (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseRegister v split tracks 1 Unit) :
    (nativeUseCutPrelude v split tracks 1 Unit x).1 =
      nativeCNOTAtEquiv (n := 6) (useAddressPair 5 2 (by decide)) x.1 := rfl

/-- An address in a resolved injection roster, before embedding into the
global selected preparation and retained child banks. -/
abbrev CCZResolvedUsePacket := Fin 6 ⊕ CCZNodeAuxPacket

def resolveUsePacket (member : Fin 14 → Fin 3 → Bool) : CCZUsePacketChoice → CCZResolvedUsePacket
  | .inl w => .inl w
  | .inr p => .inr (p.selected member)

private theorem resolve_hadamard (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 4) (s : Fin 2) :
    resolveUsePacket m (useHadamard i g s) = .inr (CCZNodeAuxPacket.useH i g s) := by
  change Sum.inr (if m 0 0 then _ else _) = _
  split <;> rfl

private theorem resolve_gadget (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3)
    (e : Distillation.GadgetMemberEndpoint 2) :
    resolveUsePacket m (useGadget i g e) = .inr (CCZNodeAuxPacket.gadget i g ((m i g,e.1),e.2)) := by
  change Sum.inr (if m i g then _ else _) = _
  cases m i g <;> rfl

private theorem resolve_lower (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    resolveUsePacket m (useLower i g r) = .inr (CCZNodeAuxPacket.lower i g r) := by
  change Sum.inr (if m 0 0 then _ else _) = _
  split <;> rfl

private theorem resolve_upper (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    resolveUsePacket m (useUpper i g r) = .inr (CCZNodeAuxPacket.upper i g (m i g) r) := by
  exact resolve_gadget m i g ((false,false,r),1)

/-- Relabeling physical packet identities commutes with a complete original
instruction prefix, including deletion of measured working labels. -/
theorem CCZNodeAuxPacket.routeUsePrefix_map {A B : Type*} (F : A → B)
    (H : Fin 4 → A) (U : Fin 3 → Fin 2 → A) (ls : List NativeUseInstruction) (a : Fin 6 → Option A) :
    (fun w => ((ls.foldl (routeUseInstruction H U) a) w).map F) =
      ls.foldl (routeUseInstruction (F ∘ H) (fun g r => F (U g r))) (fun w => (a w).map F) := by
  have mapUpdate (x : Fin 6 → Option A) (j : Fin 6) (z : Option A) :
      (fun r => (Function.update x j z r).map F) = Function.update (fun r => (x r).map F) j (z.map F) := by
    funext r
    by_cases h : r = j
    · subst r; rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
  have hOp (op : NativeUseInstruction) (x : Fin 6 → Option A) :
      (fun w => (routeUseInstruction H U x op w).map F) =
        routeUseInstruction (F ∘ H) (fun g r => F (U g r)) (fun w => (x w).map F) op := by
    cases op <;> simp only [routeUseInstruction,mapUpdate,Option.map_some,Option.map_none,Function.comp_apply]
  induction ls generalizing a with
  | nil => rfl
  | cons t ls ih =>
    simp only [List.foldl_cons]
    rw [ih (routeUseInstruction H U a t),hOp t a]

/-- Resolve the original dynamic-choice prefix on its actual member bits. -/
theorem resolveUsePrefixAddress (i : Fin 14) (m : Fin 14 → Fin 3 → Bool) (instructions : ℕ) :
    (fun w => (usePrefixAddress i instructions w).map (resolveUsePacket m)) =
      (nativeUseInstructions.take instructions).foldl (CCZNodeAuxPacket.routeUseInstruction
        (fun g => Sum.inr (CCZNodeAuxPacket.useH i g 1)) (fun g r => Sum.inr (CCZNodeAuxPacket.upper i g (m i g) r)))
        (some ∘ Sum.inl) := by
  unfold usePrefixAddress
  rw [CCZNodeAuxPacket.routeUsePrefix_map]
  have hH : resolveUsePacket m ∘ (fun g => useHadamard i g 1) =
      fun g => Sum.inr (CCZNodeAuxPacket.useH i g 1) := funext fun g => resolve_hadamard m i g 1
  have hU : (fun g r => resolveUsePacket m (useUpper i g r)) =
      fun g r => Sum.inr (CCZNodeAuxPacket.upper i g (m i g) r) := funext fun g => funext (resolve_upper m i g)
  rw [hH,hU]
  rfl

/-- The three controlled Bell cuts in collection order. -/
def cczUseControlCut (g : Fin 3) : Fin 10 := ![3,6,8] g

private def controlledLive (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (j : Fin 2) : CCZResolvedUsePacket :=
  ![![.inl 0,.inr (CCZNodeAuxPacket.useH i 1 1)],
    ![.inr (CCZNodeAuxPacket.upper i 0 (m i 0) 0),.inl 2],
    ![.inr (CCZNodeAuxPacket.useH i 2 1),.inr (CCZNodeAuxPacket.upper i 1 (m i 1) 1)]] g j

private theorem resolve_controlledLive (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (j : Fin 2) :
    resolveUsePacket m (useActiveAddress i (cczUseControlCut g) (useControlledWires g j)) = controlledLive m i g j := by
  fin_cases g <;> fin_cases j
  · rfl
  · exact resolve_hadamard m i 1 1
  · exact resolve_gadget m i 0 ((false,false,0),1)
  · rfl
  · exact resolve_hadamard m i 2 1
  · exact resolve_gadget m i 1 ((false,false,1),1)

private theorem controlledLive_injective (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    Function.Injective (controlledLive m i g) := by
  intro a b h
  fin_cases g <;> fin_cases a <;> fin_cases b <;> first | rfl | cases h

private theorem controlledLive_ne_gadget (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (j : Fin 2)
    (e : Distillation.GadgetMemberEndpoint 2) :
    controlledLive m i g j ≠ .inr (CCZNodeAuxPacket.gadget i g ((m i g,e.1),e.2)) := by
  intro h
  fin_cases g <;> fin_cases j <;> cases h

private theorem controlledLive_ne_lower (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (j r : Fin 2) :
    controlledLive m i g j ≠ .inr (CCZNodeAuxPacket.lower i g r) := by
  intro h
  fin_cases g <;> fin_cases j <;> cases h

private def controlledResolved (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    OrderedControlledEndpoint → CCZResolvedUsePacket
  | .inl j => controlledLive m i g j
  | .inr (.inl e) => .inr (CCZNodeAuxPacket.gadget i g ((m i g,e.1),e.2))
  | .inr (.inr j) => .inr (CCZNodeAuxPacket.lower i g j)

private theorem resolve_controlled (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (p : Fin 8 × Bool) :
    resolveUsePacket m (useControlledReadAddress split tracks i (cczUseControlCut g) g p) =
      controlledResolved m i g (controlledEndpointEquiv split tracks (.inl p)) := by
  rw [useControlledReadAddress_cases]
  rcases controlledEndpointEquiv split tracks (.inl p) with j | (e | r)
  · exact resolve_controlledLive m i g j
  · exact resolve_gadget m i g e
  · exact resolve_lower m i g r

private theorem controlledResolved_injective (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    Function.Injective (controlledResolved m i g) := by
  rintro (a | (e | a)) (b | (f | b)) h
  · exact congrArg Sum.inl (controlledLive_injective m i g h)
  · exact (controlledLive_ne_gadget m i g a f h).elim
  · exact (controlledLive_ne_lower m i g a b h).elim
  · exact (controlledLive_ne_gadget m i g b e h.symm).elim
  · simp [controlledResolved,CCZNodeAuxPacket.gadget] at h ⊢
    exact Prod.ext h.1 h.2
  · cases h
  · exact (controlledLive_ne_lower m i g b a h.symm).elim
  · cases h
  · simpa [controlledResolved,CCZNodeAuxPacket.lower] using h

private theorem controlledAddress_injective (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    Function.Injective (fun p : Fin 16 => resolveUsePacket m
      (useControlledReadAddress split tracks i (cczUseControlCut g) g (bellSlots p))) := by
  intro a b h
  change resolveUsePacket m (useControlledReadAddress split tracks i (cczUseControlCut g) g (bellSlots a)) =
    resolveUsePacket m (useControlledReadAddress split tracks i (cczUseControlCut g) g (bellSlots b)) at h
  rw [resolve_controlled,resolve_controlled] at h
  exact bellSlots.injective (Sum.inl.inj ((controlledEndpointEquiv split tracks).injective
    (controlledResolved_injective m i g h)))

private theorem readRole_controlled (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (g : Fin 3) (j : Fin 16) :
    cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast (by fin_cases g <;> rfl) j) =
      useControlledReadAddress split tracks i (cczUseControlCut g) g (bellSlots j) := by
  fin_cases g <;> exact List.getElem_ofFn _

/-- The original interleaved X/Z report index of each controlled Bell pair. -/
def cczUseControlledRoleIndex (g : Fin 3) : Fin 8 × Bool ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) :=
  bellSlots.symm.trans (finCongr (by fin_cases g <;> rfl))

private theorem nativeControlledCount_le (g : Fin 3) : nativeControlledCount g ≤ 6 := by
  fin_cases g <;> decide

/-- Recover the physical source of each controlled read using the exact
ordered data/resource/lower convention of the circuit analysis. -/
theorem cczUseReadRole_controlled (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (g : Fin 3) (p : Fin 8 × Bool) :
    cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p) =
      match controlledEndpointEquiv split tracks (.inl p) with
      | .inl r => useActiveAddress i (cczUseControlCut g)
          ((nativeControlledSelect g r).castLE (nativeControlledCount_le g))
      | .inr (.inl e) => useGadget i g e
      | .inr (.inr r) => .inr (CCZPacketChoice.fixed (CCZNodeAuxPacket.lower i g r)) := by
  have h := readRole_controlled split tracks i g (bellSlots.symm p)
  change cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p) = _ at h
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  have hw (r : Fin 2) : useControlledWires g r =
      (nativeControlledSelect g r).castLE (nativeControlledCount_le g) := by fin_cases g <;> fin_cases r <;> rfl
  unfold useControlledReadAddress
  rcases controlledEndpointEquiv split tracks (.inl p) with r | (e | r)
  · exact congrArg (useActiveAddress i (cczUseControlCut g)) (hw r)
  all_goals rfl

/-- Pairwise distinct instruction addresses for all ten groups, for
either physical member in each controlled gadget. This is independent
of the placement of the six incoming and fresh auxiliary packets. -/
theorem cczUseReadRole_injective (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) :
    Function.Injective (fun r => resolveUsePacket m (cczUseReadRole split tracks i s r)) := by
  have hControlled (g : Fin 3) : Function.Injective (fun r => resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) r)) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    intro a b h
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    have hAt (j : Fin 16) := readRole_controlled split tracks i g j
    change resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen a)) =
      resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen b)) at h
    rw [hAt,hAt] at h
    exact congrArg e (controlledAddress_injective split tracks m i g h)
  fin_cases s
  · let row : Fin 6 → CCZResolvedUsePacket := ![.inl 5,.inr (CCZNodeAuxPacket.useH i 0 0),.inl 0,.inl 3,.inl 1,.inl 4]
    have hRow (r : Fin 6) : resolveUsePacket m (cczUseReadRole split tracks i 0 r) = row r := by
      fin_cases r <;> first | rfl | exact resolve_hadamard m i 0 0
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he
  · let row : Fin 2 → CCZResolvedUsePacket := ![.inr (CCZNodeAuxPacket.useH i 0 1),.inl 2]
    have hRow (r : Fin 2) : resolveUsePacket m (cczUseReadRole split tracks i 1 r) = row r := by
      fin_cases r <;> first | rfl | exact resolve_hadamard m i 0 1
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he
  · let row : Fin 2 → CCZResolvedUsePacket := ![.inl 1,.inr (CCZNodeAuxPacket.useH i 1 0)]
    have hRow (r : Fin 2) : resolveUsePacket m (cczUseReadRole split tracks i 2 r) = row r := by
      fin_cases r <;> first | rfl | exact resolve_hadamard m i 1 0
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he
  · exact hControlled 0
  · let row : Fin 2 → CCZResolvedUsePacket := ![.inr (CCZNodeAuxPacket.upper i 0 (m i 0) 1),.inr (CCZNodeAuxPacket.useH i 2 0)]
    have hRow (r : Fin 2) : resolveUsePacket m (cczUseReadRole split tracks i 4 r) = row r := by
      fin_cases r
      · exact resolve_gadget m i 0 ((false,false,1),1)
      · exact resolve_hadamard m i 2 0
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he
  · intro a b _
    exact Subsingleton.elim (α := Fin 1) a b
  · exact hControlled 1
  · intro a b _
    exact Subsingleton.elim (α := Fin 1) a b
  · exact hControlled 2
  · let row : Fin 2 → CCZResolvedUsePacket := ![.inr (CCZNodeAuxPacket.upper i 2 (m i 2) 1),.inr (CCZNodeAuxPacket.useH i 3 0)]
    have hRow (r : Fin 2) : resolveUsePacket m (cczUseReadRole split tracks i 9 r) = row r := by
      fin_cases r
      · exact resolve_gadget m i 2 ((false,false,1),1)
      · exact resolve_hadamard m i 3 0
    intro a b h
    have he : row a = row b := (hRow a).symm.trans (h.trans (hRow b))
    fin_cases a <;> fin_cases b <;> first | rfl | cases he

/-- The outer data are loaded through the six live input roles. No
additional operand of these cuts is an outer packet in the same node. -/
theorem cczUseReadRole_ne_outer (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s))
    (a : Fin 3) (b : Fin 14) :
    resolveUsePacket m (cczUseReadRole split tracks i s r) ≠ .inr (CCZNodeAuxPacket.outer a b) := by
  have hControlled (g : Fin 3) (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j) ≠ .inr (CCZNodeAuxPacket.outer a b) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    obtain ⟨k,rfl⟩ := e.surjective j
    change resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen k)) ≠ _
    rw [readRole_controlled,resolve_controlled]
    rcases controlledEndpointEquiv split tracks (.inl (bellSlots k)) with x | (x | x)
    · intro h
      fin_cases g <;> fin_cases x <;> cases h
    all_goals intro h; cases h
  fin_cases s
  · change Fin 6 at r
    fin_cases r
    · intro h; cases h
    · intro h
      have hRole := (resolve_hadamard m i 0 0).symm.trans h
      cases hRole
    all_goals intro h; cases h
  · change Fin 2 at r
    fin_cases r
    · intro h
      have hRole := (resolve_hadamard m i 0 1).symm.trans h
      cases hRole
    · intro h; cases h
  · change Fin 2 at r
    fin_cases r
    · intro h; cases h
    · intro h
      have hRole := (resolve_hadamard m i 1 0).symm.trans h
      cases hRole
  · exact hControlled 0 r
  · change Fin 2 at r
    fin_cases r
    · intro h
      have hRole := (resolve_gadget m i 0 ((false,false,1),1)).symm.trans h
      cases hRole
    · intro h
      have hRole := (resolve_hadamard m i 2 0).symm.trans h
      cases hRole
  · change Fin 1 at r
    fin_cases r
    intro h; cases h
  · exact hControlled 1 r
  · change Fin 1 at r
    fin_cases r
    intro h; cases h
  · exact hControlled 2 r
  · change Fin 2 at r
    fin_cases r
    · intro h
      have hRole := (resolve_gadget m i 2 ((false,false,1),1)).symm.trans h
      cases hRole
    · intro h
      have hRole := (resolve_hadamard m i 3 0).symm.trans h
      cases hRole

/-- Replacing the selected physical member in each controlled group only
renames that member's actual packet coordinates. -/
theorem cczUseReadRole_pair_cases (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m m' : Fin 14 → Fin 3 → Bool) (i : Fin 14) (P : CCZResolvedUsePacket → CCZResolvedUsePacket → Prop)
    (hIncoming : ∀ r, P (.inl r) (.inl r))
    (hHadamard : ∀ g e, P (.inr (CCZNodeAuxPacket.useH i g e)) (.inr (CCZNodeAuxPacket.useH i g e)))
    (hGadget : ∀ (g : Fin 3) (e : Distillation.GadgetMemberEndpoint 2),
      P (.inr (CCZNodeAuxPacket.gadget i g ((m i g,e.1),e.2)))
        (.inr (CCZNodeAuxPacket.gadget i g ((m' i g,e.1),e.2))))
    (hLower : ∀ g r, P (.inr (CCZNodeAuxPacket.lower i g r)) (.inr (CCZNodeAuxPacket.lower i g r)))
    (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    P (resolveUsePacket m (cczUseReadRole split tracks i s r))
      (resolveUsePacket m' (cczUseReadRole split tracks i s r)) := by
  have H (g : Fin 4) (e : Fin 2) :
      P (resolveUsePacket m (useHadamard i g e)) (resolveUsePacket m' (useHadamard i g e)) := by
    rw [resolve_hadamard,resolve_hadamard]
    exact hHadamard g e
  have G (g : Fin 3) (e : Distillation.GadgetMemberEndpoint 2) :
      P (resolveUsePacket m (useGadget i g e)) (resolveUsePacket m' (useGadget i g e)) := by
    rw [resolve_gadget,resolve_gadget]
    exact hGadget g e
  have C (g : Fin 3) (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      P (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j))
        (resolveUsePacket m' (cczUseReadRole split tracks i (cczUseControlCut g) j)) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    obtain ⟨k,rfl⟩ := e.surjective j
    change P (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen k)))
      (resolveUsePacket m' (cczUseReadRole split tracks i (cczUseControlCut g) (Fin.cast hLen k)))
    simp only [readRole_controlled,resolve_controlled]
    rcases controlledEndpointEquiv split tracks (.inl (bellSlots k)) with x | (x | x)
    · fin_cases g <;> fin_cases x
      · exact hIncoming 0
      · exact hHadamard 1 1
      · exact hGadget 0 ((false,false,0),1)
      · exact hIncoming 2
      · exact hHadamard 2 1
      · exact hGadget 1 ((false,false,1),1)
    · exact hGadget _ _
    · exact hLower _ _
  fin_cases s
  · change Fin 6 at r
    fin_cases r <;> first | exact hIncoming _ | exact H 0 0
  · change Fin 2 at r
    fin_cases r <;> first | exact hIncoming _ | exact H 0 1
  · change Fin 2 at r
    fin_cases r <;> first | exact hIncoming _ | exact H 1 0
  · exact C 0 r
  · change Fin 2 at r
    fin_cases r
    · exact G 0 ((false,false,1),1)
    · exact H 2 0
  · change Fin 1 at r
    fin_cases r
    exact hIncoming _
  · exact C 1 r
  · change Fin 1 at r
    fin_cases r
    exact hIncoming _
  · exact C 2 r
  · change Fin 2 at r
    fin_cases r
    · exact G 2 ((false,false,1),1)
    · exact H 3 0

/-- Every controlled-gadget operand belongs to its actually selected
member. A command never changes the alternative member bank. -/
theorem cczUseReadRole_selected_cases (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 14 → Fin 3 → Bool) (i : Fin 14) (P : CCZResolvedUsePacket → Prop)
    (hIncoming : ∀ r, P (.inl r))
    (hHadamard : ∀ g e, P (.inr (CCZNodeAuxPacket.useH i g e)))
    (hGadget : ∀ (g : Fin 3) (e : Distillation.GadgetMemberEndpoint 2),
      P (.inr (CCZNodeAuxPacket.gadget i g ((member i g,e.1),e.2))))
    (hLower : ∀ g r, P (.inr (CCZNodeAuxPacket.lower i g r)))
    (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    P (resolveUsePacket member (cczUseReadRole split tracks i s r)) :=
  cczUseReadRole_pair_cases split tracks member member i (fun q _ => P q) hIncoming hHadamard hGadget hLower s r

/-- Each resolved read role uses an incoming packet or one of the exact
fresh injection auxiliaries at the current use coordinate. -/
theorem cczUseReadRole_cases (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 14 → Fin 3 → Bool) (i : Fin 14) (P : CCZResolvedUsePacket → Prop)
    (hIncoming : ∀ r, P (.inl r))
    (hHadamard : ∀ g e, P (.inr (CCZNodeAuxPacket.useH i g e)))
    (hGadget : ∀ g e, P (.inr (CCZNodeAuxPacket.gadget i g e)))
    (hLower : ∀ g r, P (.inr (CCZNodeAuxPacket.lower i g r)))
    (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    P (resolveUsePacket member (cczUseReadRole split tracks i s r)) :=
  cczUseReadRole_selected_cases split tracks member i P hIncoming hHadamard
    (fun g e => hGadget g ((member i g,e.1),e.2)) hLower s r

/-- A native H pair is opened exactly at its Bell group. -/
def cczUseOpenHadamard (g : Fin 4) : Fin 10 := ![0,2,4,9] g

/-- All operands are incoming packets or resources that are opened by this
point in the original chronology. The same statement covers the CNOT
preludes, so unopened auxiliary pairs remain coherent. -/
inductive CCZUseOpened (i : Fin 14) (s : Fin 10) : CCZResolvedUsePacket → Prop where
  | incoming (r : Fin 6) : CCZUseOpened i s (.inl r)
  | hadamard (g : Fin 4) (e : Fin 2) (h : (cczUseOpenHadamard g).val ≤ s.val) :
      CCZUseOpened i s (.inr (CCZNodeAuxPacket.useH i g e))
  | gadget (g : Fin 3) (e : Distillation.GadgetEndpoint 2) (h : (cczUseControlCut g).val ≤ s.val) :
      CCZUseOpened i s (.inr (CCZNodeAuxPacket.gadget i g e))
  | lower (g : Fin 3) (r : Fin 2) (h : (cczUseControlCut g).val ≤ s.val) :
      CCZUseOpened i s (.inr (CCZNodeAuxPacket.lower i g r))

theorem cczUseReadRole_opened (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    CCZUseOpened i s (resolveUsePacket m (cczUseReadRole split tracks i s r)) := by
  have hControlled (g : Fin 3) (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      CCZUseOpened i (cczUseControlCut g) (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j)) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    obtain ⟨k,hk⟩ := e.surjective j
    have hRead : cczUseReadRole split tracks i (cczUseControlCut g) (e k) = _ := readRole_controlled split tracks i g k
    rw [← hk,hRead,resolve_controlled]
    clear hRead hk j e hLen
    rcases controlledEndpointEquiv split tracks (.inl (bellSlots k)) with x | (x | x)
    · fin_cases g <;> fin_cases x
      · exact .incoming _
      · exact .hadamard 1 1 (by decide)
      · exact .gadget 0 ((m i 0,false,false,0),1) (by decide)
      · exact .incoming _
      · exact .hadamard 2 1 (by decide)
      · exact .gadget 1 ((m i 1,false,false,1),1) (by decide)
    · exact .gadget g ((m i g,x.1),x.2) le_rfl
    · exact .lower g x le_rfl
  fin_cases s
  · change Fin 6 at r
    fin_cases r <;> first | exact .incoming _ | exact (resolve_hadamard m i 0 0) ▸ CCZUseOpened.hadamard 0 0 (by decide)
  · change Fin 2 at r
    fin_cases r <;> first | exact .incoming _ | exact (resolve_hadamard m i 0 1) ▸ CCZUseOpened.hadamard 0 1 (by decide)
  · change Fin 2 at r
    fin_cases r <;> first | exact .incoming _ | exact (resolve_hadamard m i 1 0) ▸ CCZUseOpened.hadamard 1 0 (by decide)
  · exact hControlled 0 r
  · change Fin 2 at r
    fin_cases r
    · exact (resolve_gadget m i 0 ((false,false,1),1)) ▸ CCZUseOpened.gadget 0 _ (by decide)
    · exact (resolve_hadamard m i 2 0) ▸ CCZUseOpened.hadamard 2 0 (by decide)
  · change Fin 1 at r
    fin_cases r
    exact .incoming _
  · exact hControlled 1 r
  · change Fin 1 at r
    fin_cases r
    exact .incoming _
  · exact hControlled 2 r
  · change Fin 2 at r
    fin_cases r
    · exact (resolve_gadget m i 2 ((false,false,1),1)) ▸ CCZUseOpened.gadget 2 _ (by decide)
    · exact (resolve_hadamard m i 3 0) ▸ CCZUseOpened.hadamard 3 0 (by decide)

private def firstHRecipientRead (g : Fin 4) : Option (Fin 10) := ![some 1,some 3,some 8,none] g

private def controlledUpperRead (g : Fin 3) (r : Fin 2) : Option (Fin 10) :=
  ![![some 6,some 4],![none,some 8],![none,some 9]] g r

private def controlledPacketRead (g : Fin 3) (e : Distillation.GadgetEndpoint 2) : Option (Fin 10) :=
  let (_,input,lower,r) := e.1
  if e.2 = 0 ∨ input = true then some (cczUseControlCut g)
  else if lower then none else controlledUpperRead g r

/-- The original cut at which a physical packet can be reported. Recipient
packets receive their later measurement time, and retained lower tracks
and final output packets have no later report. -/
def cczUsePacketReadTime : CCZResolvedUsePacket → Option (Fin 10)
  | .inl r => some (![3,2,6,7,5,0] r)
  | .inr (.inr (.inr (.inr (.inl (g,e))))) =>
      match CCZNodeAuxPacket.hadamardRoster.symm g with
      | .inl (_,h) => if e = 0 then some (cczUseOpenHadamard h) else firstHRecipientRead h
      | .inr _ => none
  | .inr (.inr (.inr (.inr (.inr (.inl (_,g,e)))))) => controlledPacketRead g e
  | .inr (.inr (.inr (.inr (.inr (.inr (_,g,_)))))) => some (cczUseControlCut g)
  | _ => none

private theorem cczUsePacketReadTime_hadamard (i : Fin 14) (g : Fin 4) (e : Fin 2) :
    cczUsePacketReadTime (.inr (CCZNodeAuxPacket.useH i g e)) =
      if e = 0 then some (cczUseOpenHadamard g) else firstHRecipientRead g := by
  change (match CCZNodeAuxPacket.hadamardRoster.symm (CCZNodeAuxPacket.hadamardRoster (.inl (i,g))) with
    | .inl (_,h) => if e = 0 then some (cczUseOpenHadamard h) else firstHRecipientRead h
    | .inr _ => none) = _
  rw [Equiv.symm_apply_apply]

/-- The number of measured operands in each original group. Prelude-only
operands follow those coordinates in the original packet word. -/
def cczUseMeasuredCount (s : Fin 10) : ℕ := ![2,1,2,16,2,1,16,1,16,2] s

def cczUseMeasuredRole (s : Fin 10) : Fin (cczUseMeasuredCount s) ↪ Fin (cczUseReadRoleCount s) :=
  Fin.castLEEmb (by fin_cases s <;> decide)

/-- Every measured packet belongs to just this original report group.
Reusing a resource output as a later working input therefore preserves
all previous report coordinates. -/
theorem cczUseMeasuredRole_time (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseMeasuredCount s)) :
    cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i s (cczUseMeasuredRole s r))) = some s := by
  have hControlled (g : Fin 3) (p : Fin 8 × Bool) :
      cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g)
        (cczUseControlledRoleIndex g p))) = some (cczUseControlCut g) := by
    change cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g)
      (Fin.cast (by fin_cases g <;> rfl) (bellSlots.symm p)))) = _
    rw [readRole_controlled,bellSlots.apply_symm_apply,resolve_controlled]
    rcases he : controlledEndpointEquiv split tracks (.inl p) with z | (⟨⟨input,lower,r⟩,j⟩ | z)
    · fin_cases g <;> fin_cases z <;> first | rfl | (
        change cczUsePacketReadTime (.inr (CCZNodeAuxPacket.useH i _ 1)) = _
        rw [cczUsePacketReadTime_hadamard]
        rfl)
    · by_cases h : j = 0 ∨ input = true
      · change (if j = 0 ∨ input = true then some (cczUseControlCut g)
          else if lower then none else controlledUpperRead g r) = _
        rw [if_pos h]
      · have hj : j = 1 := by fin_cases j <;> first | rfl | exact (h (Or.inl rfl)).elim
        have hi : input = false := Bool.eq_false_of_not_eq_true fun hI => h (Or.inr hI)
        subst input j
        have he' : controlledEndpointEquiv split tracks (.inr (tracks.symm (lower,r))) =
            .inr (.inl ((false,lower,r),1)) := by
          rw [controlledEndpointEquiv_output,tracks.apply_symm_apply]
        have hn := (controlledEndpointEquiv split tracks).injective (he.trans he'.symm)
        cases hn
    · rfl
  have hControlled' (g : Fin 3) (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j)) = some (cczUseControlCut g) := by
    obtain ⟨p,rfl⟩ := (cczUseControlledRoleIndex g).surjective j
    exact hControlled g p
  fin_cases s
  · change Fin 2 at r
    fin_cases r
    · rfl
    · change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 0 0)) = _
      rw [resolve_hadamard,cczUsePacketReadTime_hadamard]
      rfl
  · change Fin 1 at r
    have hr : r = 0 := Subsingleton.elim _ _
    rw [hr]
    change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 0 1)) = _
    rw [resolve_hadamard,cczUsePacketReadTime_hadamard]
    rfl
  · change Fin 2 at r
    fin_cases r
    · rfl
    · change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 1 0)) = _
      rw [resolve_hadamard,cczUsePacketReadTime_hadamard]
      rfl
  · exact hControlled' 0 _
  · change Fin 2 at r
    fin_cases r
    · change cczUsePacketReadTime (resolveUsePacket m (useGadget i 0 ((false,false,1),1))) = _
      rw [resolve_gadget]
      rfl
    · change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 2 0)) = _
      rw [resolve_hadamard,cczUsePacketReadTime_hadamard]
      rfl
  · change Fin 1 at r
    have hr : r = 0 := Subsingleton.elim _ _
    rw [hr]
    rfl
  · exact hControlled' 1 _
  · change Fin 1 at r
    have hr : r = 0 := Subsingleton.elim _ _
    rw [hr]
    rfl
  · exact hControlled' 2 _
  · change Fin 2 at r
    fin_cases r
    · change cczUsePacketReadTime (resolveUsePacket m (useGadget i 2 ((false,false,1),1))) = _
      rw [resolve_gadget]
      rfl
    · change cczUsePacketReadTime (resolveUsePacket m (useHadamard i 3 0)) = _
      rw [resolve_hadamard,cczUsePacketReadTime_hadamard]
      rfl

/-- The later native command never touches packet coordinates already
reported at a prior group, including its extra prelude CNOT target. -/
theorem cczUseReadRole_preserves_prior (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (past now : Fin 10) (h : past.val < now.val)
    (r : Fin (cczUseReadRoleCount now)) :
    cczUsePacketReadTime (resolveUsePacket m (cczUseReadRole split tracks i now r)) ≠ some past := by
  intro he
  have hMeasured (j : Fin (cczUseMeasuredCount now)) (hj : cczUseMeasuredRole now j = r) : False := by
    rw [← hj,cczUseMeasuredRole_time] at he
    exact (Nat.ne_of_lt h) (congrArg Fin.val (Option.some.inj he)).symm
  have hFull : ∀ s : Fin 10, 2 ≤ s.val → cczUseMeasuredCount s = cczUseReadRoleCount s := by
    intro s hs
    fin_cases s
    · change 2 ≤ 0 at hs
      omega
    · change 2 ≤ 1 at hs
      omega
    all_goals rfl
  by_cases hLarge : 2 ≤ now.val
  · exact hMeasured (r.cast (hFull now hLarge).symm) (Fin.ext rfl)
  · have hn : now = 1 := Fin.ext (by omega)
    subst now
    change Fin 2 at r
    fin_cases r
    · exact hMeasured (0 : Fin 1) rfl
    · have ho : past = 0 := Fin.ext (by omega)
      subst past
      cases he

/-- A grouped read consumes only the public member choices already
announced for this invocation by its current controlled Bell cut. -/
theorem cczUseReadRole_agrees (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (m m' : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → m i g = m' i g)
    (r : Fin (cczUseReadRoleCount s)) :
    resolveUsePacket m (cczUseReadRole split tracks i s r) = resolveUsePacket m' (cczUseReadRole split tracks i s r) := by
  have hControlled (g : Fin 3) (h : ∀ t, (cczUseControlCut t).val ≤ (cczUseControlCut g).val → m i t = m' i t)
      (j : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      resolveUsePacket m (cczUseReadRole split tracks i (cczUseControlCut g) j) =
        resolveUsePacket m' (cczUseReadRole split tracks i (cczUseControlCut g) j) := by
    have hLen : 16 = cczUseReadRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    let e : Fin 16 ≃ Fin (cczUseReadRoleCount (cczUseControlCut g)) := finCongr hLen
    obtain ⟨k,hk⟩ := e.surjective j
    have hh : cczUseReadRole split tracks i (cczUseControlCut g) (e k) = _ := readRole_controlled split tracks i g k
    rw [← hk,hh,resolve_controlled,resolve_controlled]
    rcases controlledEndpointEquiv split tracks (.inl (bellSlots k)) with x | (x | x)
    · fin_cases g <;> fin_cases x <;> try rfl
      · change Sum.inr (CCZNodeAuxPacket.upper i 0 (m i 0) 0) = Sum.inr (CCZNodeAuxPacket.upper i 0 (m' i 0) 0)
        rw [h 0 (by decide)]
      · change Sum.inr (CCZNodeAuxPacket.upper i 1 (m i 1) 1) = Sum.inr (CCZNodeAuxPacket.upper i 1 (m' i 1) 1)
        rw [h 1 (by decide)]
    · change Sum.inr (CCZNodeAuxPacket.gadget i g ((m i g,x.1),x.2)) =
        Sum.inr (CCZNodeAuxPacket.gadget i g ((m' i g,x.1),x.2))
      rw [h g le_rfl]
    · rfl
  fin_cases s
  · change Fin 6 at r
    fin_cases r <;> first | rfl | exact (resolve_hadamard m i 0 0).trans (resolve_hadamard m' i 0 0).symm
  · change Fin 2 at r
    fin_cases r <;> first | rfl | exact (resolve_hadamard m i 0 1).trans (resolve_hadamard m' i 0 1).symm
  · change Fin 2 at r
    fin_cases r <;> first | rfl | exact (resolve_hadamard m i 1 0).trans (resolve_hadamard m' i 1 0).symm
  · exact hControlled 0 hKnown r
  · change Fin 2 at r
    fin_cases r
    · refine (resolve_gadget m i 0 ((false,false,1),1)).trans ?_
      rw [hKnown 0 (by decide)]
      exact (resolve_gadget m' i 0 ((false,false,1),1)).symm
    · exact (resolve_hadamard m i 2 0).trans (resolve_hadamard m' i 2 0).symm
  · change Fin 1 at r
    fin_cases r
    rfl
  · exact hControlled 1 hKnown r
  · change Fin 1 at r
    fin_cases r
    rfl
  · exact hControlled 2 hKnown r
  · change Fin 2 at r
    fin_cases r
    · refine (resolve_gadget m i 2 ((false,false,1),1)).trans ?_
      rw [hKnown 2 (by decide)]
      exact (resolve_gadget m' i 2 ((false,false,1),1)).symm
    · exact (resolve_hadamard m i 3 0).trans (resolve_hadamard m' i 3 0).symm

end QSampVerif.TriorthogonalCCZ
