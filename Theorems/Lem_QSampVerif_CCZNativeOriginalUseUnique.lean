import Theorems.Lem_QSampVerif_CCZNativeTreeRosterPads
import Theorems.Lem_QSampVerif_CCZNativeUseKeyRestriction

set_option autoImplicit false
set_option maxRecDepth 10600
set_option maxHeartbeats 5400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v : ℕ}

private def commonSlots (left right : Fin 3 → Bool) : Set UsePadSlot
  | .inr (.inr (g,_)) => left g = right g
  | _ => True

private theorem padAgree_cnot (left right : Fin 3 → Bool) {k l : NativeUseKeys v}
    (h : Set.EqOn k l (commonSlots left right)) (a b : Fin 6) (hne : a ≠ b) :
    Set.EqOn (useCNOTKeys a b hne k) (useCNOTKeys a b hne l) (commonSlots left right) := by
  apply ((useCNOTKeys_support (I := Positions v) a b hne).mono ?_).inside _ _ h
  intro x hx
  rcases hx with eq | eq <;> subst x <;> trivial

private theorem padAgree_hadamard (left right : Fin 3 → Bool) {k l : NativeUseKeys v}
    (h : Set.EqOn k l (commonSlots left right)) (π : Equiv.Perm (Positions v)) (a : Fin 6) (g : Fin 4) (label : BellLabel) :
    Set.EqOn (useHKeys π a g label k) (useHKeys π a g label l) (commonSlots left right) := by
  apply ((useHadamardKeys_support π a g label).mono ?_).inside _ _ h
  intro x hx
  rcases hx with eq | eq <;> subst x <;> trivial

private theorem padAgree_pauli (left right : Fin 3 → Bool) {k l : NativeUseKeys v}
    (h : Set.EqOn k l (commonSlots left right)) (π : Equiv.Perm (Positions v)) (a : Fin 6) (x z : Bool) :
    Set.EqOn (usePauliKeys π a x z k) (usePauliKeys π a x z l) (commonSlots left right) := by
  apply ((useLogicalPauliKeys_support π a x z).mono ?_).inside _ _ h
  rintro x' rfl
  trivial

private theorem padAgree_control (left right : Fin 3 → Bool) {k l : NativeUseKeys v}
    (h : Set.EqOn k l (commonSlots left right)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3) (hg : left g = right g)
    (a b : Fin 6) (hne : a ≠ b) (c : Bool) (label : Fin 8 → BellLabel) :
    Set.EqOn (useControlledCNOTKeys split tracks π g a b c label k)
      (useControlledCNOTKeys split tracks π g a b c label l) (commonSlots left right) := by
  apply ((useControlledCNOTKeys_support split tracks π g a b hne c label).mono ?_).inside _ _ h
  intro x hx
  rcases hx with (eq | eq) | ⟨j,rfl⟩
  · subst x
    trivial
  · subst x
    trivial
  · exact hg

private theorem nativeControlled_decode_agree (left right : Fin 3 → Bool) {k l : NativeUseKeys v}
    (h : Set.EqOn k l (commonSlots left right)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (a b : Fin 6) (raw : Fin 8 → BellRecord v) :
    decodeNativeControlledCNOT split tracks π aux k a b raw = decodeNativeControlledCNOT split tracks π aux l a b raw := by
  unfold decodeNativeControlledCNOT nativeControlledReadKeys
  apply congrArg (fun data => decodeBellPairs v 8 π data _ raw)
  funext i
  dsimp only
  cases he : split i with
  | inl j =>
    change (if (tracks j).1 then _ else _) = (if (tracks j).1 then _ else _)
    split
    · rfl
    · exact h (show useWire (![a,b] (tracks j).2) ∈ commonSlots left right from trivial)
  | inr j => rfl

/-- The actual strict ten-report decoder determines a unique logical
record even when each hypothesized output control triple supplies its
own originally prepared routed packet keys. -/
theorem originalUseDecoded_unique (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (order : Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (raw : UseRawRecord v) (a b : UseDecodedRecord) :
    let selected (q : UseDecodedRecord) := orderedNativeUseMembers (useDecodedBit q.2.2) order
    let pads (q : UseDecodedRecord) := nodeUseOriginalPads tracks (selected q) i K incoming
    let key := originalNativeUseKeys ∘ pads
    let aux := originalNativeUseAux ∘ pads
    decodeNativeUse split tracks π (aux a) (key a) raw = some a →
    decodeNativeUse split tracks π (aux b) (key b) raw = some b → a = b := by
  intro selected pads key aux hA hB
  let J := commonSlots (selected a) (selected b)
  have base : Set.EqOn (key a) (key b) J := by
    intro p hp
    rcases p with r | (g | ⟨g,r⟩)
    · rfl
    · rfl
    · change selected a g = selected b g at hp
      simp only [key,pads,Function.comp_apply,originalNativeUseKeys,nodeUseOriginalPads,hp]
  have auxH (g : Fin 4) : (aux a).1 g = (aux b).1 g := rfl
  have auxC (g : Fin 3) (h : selected a g = selected b g) : (aux a).2 g = (aux b).2 g := by
    simp only [aux,pads,originalNativeUseAux,Function.comp_apply,nodeUseOriginalPads,h]
  have chooseAgree (g : Fin 3) (h : useDecodedBit a.2.2 g = useDecodedBit b.2.2 g) : selected a g = selected b g :=
    congrArg (fun q => xor q (order g)) h
  have work {k l : NativeUseKeys v} (h : Set.EqOn k l J) (j : Fin 6) : k (useWire j) = l (useWire j) :=
    h (show useWire j ∈ J from trivial)
  have checksA := (decodeNativeUse_eq_some_iff_groups split tracks π (aux a) (key a) raw a).mp hA
  have checksB := (decodeNativeUse_eq_some_iff_groups split tracks π (aux b) (key b) raw b).mp hB
  let p2 (q : UseDecodedRecord) := useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) (key q))
  have p2eq : Set.EqOn (p2 a) (p2 b) J :=
    padAgree_cnot _ _ (padAgree_cnot _ _ base 0 3 (by decide)) 1 4 (by decide)
  have H0 : a.1 0 = b.1 0 := by
    have h₁ := checksA (.hadamard 0)
    have h₂ := checksB (.hadamard 0)
    change decodeBell v π (p2 a (useWire 5)) ((aux a).1 0) (raw.1 0) = some (a.1 0) at h₁
    change decodeBell v π (p2 b (useWire 5)) ((aux b).1 0) (raw.1 0) = some (b.1 0) at h₂
    rw [work p2eq 5,auxH 0,h₂] at h₁
    exact (Option.some.inj h₁).symm
  let p4 (q : UseDecodedRecord) := useCNOTKeys 5 2 (by decide) (useHKeys π 5 0 (q.1 0) (p2 q))
  have p4eq : Set.EqOn (p4 a) (p4 b) J := by
    unfold p4
    rw [H0]
    exact padAgree_cnot _ _ (padAgree_hadamard _ _ p2eq π 5 0 (b.1 0)) 5 2 (by decide)
  have u : a.2.2.1 = b.2.2.1 := by
    have h₁ := checksA (.direct 0)
    have h₂ := checksB (.direct 0)
    change decodeRawX (strictDecX (Steane.checks v)) π (p4 a (useWire 5)) (raw.2.2 0) = some a.2.2.1 at h₁
    change decodeRawX (strictDecX (Steane.checks v)) π (p4 b (useWire 5)) (raw.2.2 0) = some b.2.2.1 at h₂
    rw [work p4eq 5,h₂] at h₁
    exact (Option.some.inj h₁).symm
  have H1 : a.1 1 = b.1 1 := by
    have h₁ := checksA (.hadamard 1)
    have h₂ := checksB (.hadamard 1)
    change decodeBell v π (p4 a (useWire 1)) ((aux a).1 1) (raw.1 1) = some (a.1 1) at h₁
    change decodeBell v π (p4 b (useWire 1)) ((aux b).1 1) (raw.1 1) = some (b.1 1) at h₂
    rw [work p4eq 1,auxH 1,h₂] at h₁
    exact (Option.some.inj h₁).symm
  let p5 (q : UseDecodedRecord) := useHKeys π 1 1 (q.1 1) (p4 q)
  have p5eq : Set.EqOn (p5 a) (p5 b) J := by
    unfold p5
    rw [H1]
    exact padAgree_hadamard _ _ p4eq π 1 1 (b.1 1)
  have C0 : a.2.1 0 = b.2.1 0 := by
    have h₁ := checksA (.controlled 0)
    have h₂ := checksB (.controlled 0)
    change decodeNativeControlledCNOT split tracks π ((aux a).2 0) (p5 a) 0 1 (raw.2.1 0) = some (a.2.1 0) at h₁
    change decodeNativeControlledCNOT split tracks π ((aux b).2 0) (p5 b) 0 1 (raw.2.1 0) = some (b.2.1 0) at h₂
    rw [auxC 0 (chooseAgree 0 u),nativeControlled_decode_agree _ _ p5eq split tracks π _ 0 1 _,h₂] at h₁
    exact (Option.some.inj h₁).symm
  let p6 (q : UseDecodedRecord) := useControlledCNOTKeys split tracks π 0 0 1 q.2.2.1 (q.2.1 0) (p5 q)
  have p6eq : Set.EqOn (p6 a) (p6 b) J := by
    unfold p6
    rw [u,C0]
    exact padAgree_control _ _ p5eq split tracks π 0 (chooseAgree 0 u) 0 1 (by decide) _ _
  have H2 : a.1 2 = b.1 2 := by
    have h₁ := checksA (.hadamard 2)
    have h₂ := checksB (.hadamard 2)
    change decodeBell v π (p6 a (useWire 1)) ((aux a).1 2) (raw.1 2) = some (a.1 2) at h₁
    change decodeBell v π (p6 b (useWire 1)) ((aux b).1 2) (raw.1 2) = some (b.1 2) at h₂
    rw [work p6eq 1,auxH 2,h₂] at h₁
    exact (Option.some.inj h₁).symm
  let p8 (q : UseDecodedRecord) := usePauliKeys π 2 false q.2.2.1 (useHKeys π 1 2 (q.1 2) (p6 q))
  have p8eq : Set.EqOn (p8 a) (p8 b) J := by
    unfold p8
    rw [u,H2]
    exact padAgree_pauli _ _ (padAgree_hadamard _ _ p6eq π 1 2 (b.1 2)) π 2 false _
  have z1 : a.2.2.2.1 = b.2.2.2.1 := by
    have h₁ := checksA (.direct 1)
    have h₂ := checksB (.direct 1)
    change decodeRawZ (strictDecZ (Steane.checks v)) π (p8 a (useWire 4)) (raw.2.2 1) = some a.2.2.2.1 at h₁
    change decodeRawZ (strictDecZ (Steane.checks v)) π (p8 b (useWire 4)) (raw.2.2 1) = some b.2.2.2.1 at h₂
    rw [work p8eq 4,h₂] at h₁
    exact (Option.some.inj h₁).symm
  have C1 : a.2.1 1 = b.2.1 1 := by
    have h₁ := checksA (.controlled 1)
    have h₂ := checksB (.controlled 1)
    change decodeNativeControlledCNOT split tracks π ((aux a).2 1) (p8 a) 0 2 (raw.2.1 1) = some (a.2.1 1) at h₁
    change decodeNativeControlledCNOT split tracks π ((aux b).2 1) (p8 b) 0 2 (raw.2.1 1) = some (b.2.1 1) at h₂
    rw [auxC 1 (chooseAgree 1 z1),nativeControlled_decode_agree _ _ p8eq split tracks π _ 0 2 _,h₂] at h₁
    exact (Option.some.inj h₁).symm
  let p10 (q : UseDecodedRecord) := usePauliKeys π 1 q.2.2.2.1 false
    (useControlledCNOTKeys split tracks π 1 0 2 q.2.2.2.1 (q.2.1 1) (p8 q))
  have p10eq : Set.EqOn (p10 a) (p10 b) J := by
    unfold p10
    rw [z1,C1]
    exact padAgree_pauli _ _ (padAgree_control _ _ p8eq split tracks π 1 (chooseAgree 1 z1) 0 2 (by decide) _ _) π 1 _ false
  have z2 : a.2.2.2.2 = b.2.2.2.2 := by
    have h₁ := checksA (.direct 2)
    have h₂ := checksB (.direct 2)
    change decodeRawZ (strictDecZ (Steane.checks v)) π (p10 a (useWire 3)) (raw.2.2 2) = some a.2.2.2.2 at h₁
    change decodeRawZ (strictDecZ (Steane.checks v)) π (p10 b (useWire 3)) (raw.2.2 2) = some b.2.2.2.2 at h₂
    rw [work p10eq 3,h₂] at h₁
    exact (Option.some.inj h₁).symm
  have hBits : a.2.2 = b.2.2 := Prod.ext u (Prod.ext z1 z2)
  have hSelected : selected a = selected b := congrArg (fun q => orderedNativeUseMembers (useDecodedBit q) order) hBits
  have hPads : pads a = pads b := congrArg (fun s => nodeUseOriginalPads tracks s i K incoming) hSelected
  have hGeneral : aux a = aux b ∧ key a = key b :=
    ⟨congrArg originalNativeUseAux hPads,congrArg originalNativeUseKeys hPads⟩
  rw [hGeneral.1,hGeneral.2,hB] at hA
  exact (Option.some.inj hA).symm

end

end QSampVerif.TriorthogonalCCZ
