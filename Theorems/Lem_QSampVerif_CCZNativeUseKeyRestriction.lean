import Theorems.Lem_QSampVerif_CCZNativeGroupedVerifier

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose
open scoped Classical

/-- Coordinates outside a key update's support are unchanged. The changed
coordinates depend only on the keys inside the update's support. -/
structure KeyUpdateSupport {S K : Type*} (E : Equiv.Perm (S → K)) (J : Set S) : Prop where
  outside : ∀ p s, s ∉ J → E p s = p s
  inside : ∀ p q, Set.EqOn p q J → Set.EqOn (E p) (E q) J

theorem KeyUpdateSupport.mono {S K : Type*} {E : Equiv.Perm (S → K)} {J L : Set S}
    (h : KeyUpdateSupport E J) (hsub : J ⊆ L) : KeyUpdateSupport E L := by
  refine ⟨fun p s hs => h.outside p s (fun hj => hs (hsub hj)),?_⟩
  intro p q agree s hs
  by_cases hj : s ∈ J
  · exact h.inside p q (fun _ ht => agree (hsub ht)) hj
  · rw [h.outside p s hj, h.outside q s hj]
    exact agree hs

theorem KeyUpdateSupport.trans {S K : Type*} {E F : Equiv.Perm (S → K)} {J : Set S}
    (hE : KeyUpdateSupport E J) (hF : KeyUpdateSupport F J) :
    KeyUpdateSupport (E.trans F) J where
  outside p s hs := by rw [Equiv.trans_apply, hF.outside (E p) s hs, hE.outside p s hs]
  inside p q h := hF.inside (E p) (E q) (hE.inside p q h)

/-- A reversible local pad update also has a local inverse. This lets the
verifier recover its live keys from only the remaining coordinates. -/
theorem KeyUpdateSupport.symm {S K : Type*} {E : Equiv.Perm (S → K)} {J : Set S}
    (h : KeyUpdateSupport E J) : KeyUpdateSupport E.symm J := by
  refine ⟨?_,?_⟩
  · intro p s hs
    rw [← h.outside (E.symm p) s hs, Equiv.apply_symm_apply]
  · intro p q hp s hs
    let r (j : S) := if j ∈ J then E.symm p j else E.symm q j
    have hr : Set.EqOn r (E.symm p) J := by
      intro j hj
      simp [r, hj]
    have hEq : E r = q := by
      funext j
      by_cases hj : j ∈ J
      · exact (h.inside r (E.symm p) hr hj).trans ((congrFun (E.apply_symm_apply p) j).trans (hp hj))
      · rw [h.outside r j hj]
        simp only [r, if_neg hj]
        exact (h.outside (E.symm q) j hj).symm.trans (congrFun (E.apply_symm_apply q) j)
    have hR : r = E.symm q := E.injective (hEq.trans (E.apply_symm_apply q).symm)
    exact (hr hs).symm.trans (congrFun hR s)

private theorem pairKeySupport {S K : Type*} (E : Equiv.Perm (S → K))
    (a b : S) (f g : K → K → K)
    (ha : ∀ p, E p a = f (p a) (p b))
    (hb : ∀ p, E p b = g (p a) (p b))
    (hOther : ∀ p s, s ≠ a → s ≠ b → E p s = p s) :
    KeyUpdateSupport E {a,b} := by
  refine ⟨?_,?_⟩
  · intro p s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
    exact hOther p s hs.1 hs.2
  · intro p q eq s hs
    have ea : p a = q a := eq (by simp)
    have eb : p b = q b := eq (by simp)
    rcases (show s = a ∨ s = b by simpa using hs) with rfl | rfl
    · rw [ha, ha, ea, eb]
    · rw [hb, hb, ea, eb]

theorem useCNOTKeys_support {I : Type*} (a b : Fin 6) (h : a ≠ b) :
    KeyUpdateSupport (useCNOTKeys (ι := I) a b h) {useWire a,useWire b} :=
  pairKeySupport _ _ _ (fun p q => (cnotPadUpdate p q).1) (fun p q => (cnotPadUpdate p q).2)
    (useCNOTKeys_left a b h) (useCNOTKeys_right a b h) (useCNOTKeys_away a b h)

theorem useHadamardKeys_support {I : Type*} (π : Equiv.Perm (Fin 3 × I))
    (a : Fin 6) (g : Fin 4) (b : BellLabel) :
    KeyUpdateSupport (useHKeys π a g b) {useWire a,useHadamardEndpoint g} :=
  pairKeySupport _ _ _ (fun _ q => absorbLogicalFrame π q b.1 b.2) (fun p _ => p)
    (useHKeys_live π a g b) (useHKeys_consumed π a g b) (useHKeys_away π a g b)

theorem useLogicalPauliKeys_support {I : Type*} (π : Equiv.Perm (Fin 3 × I))
    (a : Fin 6) (x z : Bool) : KeyUpdateSupport (usePauliKeys π a x z) {useWire a} := by
  refine ⟨fun p s hs => usePauliKeys_away π a x z p s hs,?_⟩
  intro p q eq s hs
  have e : s = useWire a := hs
  have ea : p (useWire a) = q (useWire a) := eq (by simp)
  subst s
  rw [usePauliKeys_at, usePauliKeys_at, ea]

/-- A controlled gadget's pad update reads only its two working wires and
its own four new output endpoint keys. -/
theorem useControlledCNOTKeys_support {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : Fin 3) (a b : Fin 6) (hab : a ≠ b) (c : Bool)
    (t : Fin 8 → BellLabel) :
    KeyUpdateSupport (useControlledCNOTKeys split tr π g a b c t)
      ({useWire a,useWire b} ∪ Set.range (useControlledEndpoint g)) := by
  refine ⟨?_,?_⟩
  · intro p s hs
    apply useControlledCNOTKeys_away
    · intro h
      exact hs (Or.inl (Or.inl h))
    · intro h
      exact hs (Or.inl (Or.inr h))
    · intro j h
      exact hs (Or.inr ⟨j,h.symm⟩)
  · intro p q eq s hs
    have ea : p (useWire a) = q (useWire a) := eq (by simp)
    have eb : p (useWire b) = q (useWire b) := eq (by simp)
    have er : (fun k => p (useControlledEndpoint g k)) = fun k => q (useControlledEndpoint g k) :=
      funext fun k => eq (Or.inr ⟨k,rfl⟩)
    have hLive := useControlledCNOTKeys_live split tr π g a b hab c t
    rcases hs with (ha | hb) | ⟨j,rfl⟩
    · have es : s = useWire a := ha
      subst s
      have hp := congrArg Prod.fst (hLive p)
      have hq := congrArg Prod.fst (hLive q)
      dsimp only at hp hq
      rw [hp, hq, er]
    · have es : s = useWire b := hb
      subst s
      have hp := congrArg Prod.snd (hLive p)
      have hq := congrArg Prod.snd (hLive q)
      dsimp only at hp hq
      rw [hp, hq, er]
    · rcases hframe : tr j with ⟨track,f⟩
      have eqj : tr.symm (track,f) = j := by rw [← hframe, Equiv.symm_apply_apply]
      rw [← eqj]
      cases track with
      | false =>
        let hConsume := useControlledCNOTKeys_consumed split tr π g a b hab c t
        have hpq := (hConsume p).trans ((Prod.ext ea eb).trans (hConsume q).symm)
        fin_cases f
        · exact congrArg Prod.fst hpq
        · exact congrArg Prod.snd hpq
      | true =>
        simp only [useControlledCNOTKeys_lower, er]


/-- Last update that can touch a native verifier key slot. Direct measurements
consume their existing slots and never perform a key update. -/
def usePadLastStage : UsePadSlot → ℕ
  | .inl a => ![11,10,12,0,1,3] a
  | .inr (.inl g) => ![2,4,6,12] g
  | .inr (.inr (g,_)) => ![5,8,10] g

set_option backward.isDefEq.respectTransparency false in
private theorem useKeyStage_support {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) (j : Fin 13) :
    KeyUpdateSupport ((useKeyStages split tr π h c t)[j.val]'(by
      simpa only [useKeyStages, List.length_cons, List.length_nil] using j.isLt))
      {s | j.val ≤ usePadLastStage s} := by
  fin_cases j
  all_goals
    first
    | apply (useCNOTKeys_support _ _ _).mono
    | apply (useHadamardKeys_support _ _ _ _).mono
    | apply (useControlledCNOTKeys_support _ _ _ _ _ _ _ _ _).mono
    | apply (useLogicalPauliKeys_support _ _ _ _).mono
  all_goals try decide +revert
  all_goals
    intro s hs
    rcases hs with (rfl | rfl) | ⟨u,rfl⟩ <;> decide +revert

private theorem fold_key_support {S K : Type*} (J : Set S)
    (l : List (Equiv.Perm (S → K))) (initial : Equiv.Perm (S → K))
    (h : KeyUpdateSupport initial J) (support : ∀ E ∈ l, KeyUpdateSupport E J) :
    KeyUpdateSupport (l.foldl Equiv.trans initial) J := by
  induction l generalizing initial with
  | nil => exact h
  | cons a l ih =>
    exact ih (initial.trans a) (h.trans (support a (by simp)))
      (fun E hE => support E (List.mem_cons_of_mem _ hE))

/-- Native key recovery reverses only future gates. The recovered key on each
still live slot depends solely on the final slots outside the already
consumed set, provided those retired slots have seen their last update. -/
theorem nativeUseKeySuffix_support {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (frame : ℕ) (retired : Set UsePadSlot) (hRetired : ∀ s ∈ retired, usePadLastStage s < frame) :
    KeyUpdateSupport
      (((useKeyStages split tr π h c t).drop frame).foldl Equiv.trans (Equiv.refl _)).symm retiredᶜ := by
  apply KeyUpdateSupport.symm
  apply fold_key_support
  · exact ⟨fun _ _ _ => rfl,fun _ _ h => h⟩
  · intro E he
    let all := useKeyStages split tr π h c t
    have hLen : all.length = 13 := rfl
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp he
    have hIndex : frame + i < all.length := by
      change i < (all.drop frame).length at hi
      rw [List.length_drop] at hi
      omega
    let j : Fin 13 := ⟨frame+i,hLen ▸ hIndex⟩
    have he' : all[frame+i] = E := by
      change (all.drop frame)[i] = E at heq
      rwa [List.getElem_drop] at heq
    rw [← he']
    apply (useKeyStage_support split tr π h c t j).mono
    intro s hs hGone
    have hLast := hRetired s hGone
    change frame + i ≤ usePadLastStage s at hs
    omega

private theorem fold_key_trans {S K : Type*} (L : List (Equiv.Perm (S → K)))
    (E : Equiv.Perm (S → K)) :
    L.foldl Equiv.trans E = E.trans (L.foldl Equiv.trans (Equiv.refl _)) := by
  induction L generalizing E with
  | nil => simp
  | cons F L ih =>
    rw [List.foldl_cons, List.foldl_cons, Equiv.refl_trans, ih (E.trans F), ih F, Equiv.trans_assoc]

/-- Recover the actual partial verifier key table from its final table and
the prescribed suffix, including the affine decoded corrections. -/
theorem recoverNativeUseKeyPrefix {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) (frame : ℕ)
    (p : NativeUseKeys v) :
    let L := useKeyStages split tr π h c t
    (((L.drop frame).foldl Equiv.trans (Equiv.refl _)).symm)
        (useKeyTrajectory split tr π h c t p) =
      ((L.take frame).foldl Equiv.trans (Equiv.refl _)) p := by
  let L := useKeyStages split tr π h c t
  let E := (L.drop frame).foldl Equiv.trans (Equiv.refl _)
  let C := (L.take frame).foldl Equiv.trans (Equiv.refl _)
  have hComplete : useKeyTrajectory split tr π h c t = C.trans E := by
    change L.foldl Equiv.trans (Equiv.refl _) = C.trans E
    conv_lhs => rw [← List.take_append_drop frame L, List.foldl_append]
    exact fold_key_trans _ _
  change E.symm (useKeyTrajectory split tr π h c t p) = C p
  rw [hComplete, Equiv.trans_apply, Equiv.symm_apply_apply]


/-- The ten groups' positions in the native measurement order. -/
def NativeUseGroup.ordinal : NativeUseGroup → Fin 10
  | .hadamard h => ![0,2,4,9] h
  | .controlled c => ![3,6,8] c
  | .direct d => ![1,5,7] d

theorem NativeUseGroup.ordinal_eq_nativeIndex (g : NativeUseGroup) :
    g.ordinal = nativeUseGroupEquiv.symm g := by
  apply nativeUseGroupEquiv.injective
  rw [Equiv.apply_symm_apply]
  cases g with
  | hadamard h => fin_cases h <;> rfl
  | controlled c => fin_cases c <;> rfl
  | direct d => fin_cases d <;> rfl

/-- The original virtual keys already consumed before an actual loaded
measurement group. The discarded lower keys remain separate spectators. -/
def nativeUseRetiredSlots (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) : Set UsePadSlot := fun s =>
  match s with
  | .inl a => ∃ d : Fin 3, a = Fin.natAdd 3 d.rev ∧ (NativeUseGroup.direct d).ordinal < g.ordinal
  | .inr (.inl h) => (NativeUseGroup.hadamard h).ordinal < g.ordinal
  | .inr (.inr (c,j)) => (tr j).1 = false ∧ (NativeUseGroup.controlled c).ordinal < g.ordinal

private theorem retiredHadamard_bound : ∀ (h : Fin 4) (g : NativeUseGroup),
    (NativeUseGroup.hadamard h).ordinal < g.ordinal →
      usePadLastStage (useHadamardEndpoint h) < g.keyStage := by decide

private theorem retiredControlled_bound : ∀ (c : Fin 3) (j : Fin 4) (g : NativeUseGroup),
    (NativeUseGroup.controlled c).ordinal < g.ordinal →
      usePadLastStage (useControlledEndpoint c j) < g.keyStage := by decide

private theorem retiredDirect_bound : ∀ (d : Fin 3) (g : NativeUseGroup),
    (NativeUseGroup.direct d).ordinal < g.ordinal →
      usePadLastStage (useWire (Fin.natAdd 3 d.rev)) < g.keyStage := by decide

theorem nativeUseRetiredSlots_lastStage_lt (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup)
    (s : UsePadSlot) (hs : s ∈ nativeUseRetiredSlots tr g) : usePadLastStage s < g.keyStage := by
  rcases s with a | (h | ⟨c,j⟩)
  · obtain ⟨d,rfl,hd⟩ := hs
    exact retiredDirect_bound d g hd
  · exact retiredHadamard_bound h g hs
  · exact retiredControlled_bound c j g hs.2

/-- The actual pre-group key table on all live slots can be recovered from
only the final live pads, discarded pads, and future consumed pads. Changing
any previously measured parked coordinate leaves every live key fixed. -/
theorem nativeUsePreGroupKeys_agree_of_final_agree {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p q : NativeUseKeys v)
    (h : Set.EqOn
      (useKeyTrajectory split tr π b.1 b.2.1 b.2.2 p)
      (useKeyTrajectory split tr π b.1 b.2.1 b.2.2 q)
      (nativeUseRetiredSlots tr g)ᶜ) :
    Set.EqOn (nativeUsePreGroupKeys split tr π b p g) (nativeUsePreGroupKeys split tr π b q g)
      (nativeUseRetiredSlots tr g)ᶜ := by
  let retired := nativeUseRetiredSlots tr g
  let frame := g.keyStage
  let E := (((useKeyStages split tr π b.1 b.2.1 b.2.2).drop frame).foldl Equiv.trans (Equiv.refl _)).symm
  let P := useKeyTrajectory split tr π b.1 b.2.1 b.2.2 p
  let Q := useKeyTrajectory split tr π b.1 b.2.1 b.2.2 q
  have hh : KeyUpdateSupport E retiredᶜ :=
    nativeUseKeySuffix_support split tr π b.1 b.2.1 b.2.2 frame retired
      (nativeUseRetiredSlots_lastStage_lt tr g)
  have hp : E P = nativeUsePreGroupKeys split tr π b p g :=
    recoverNativeUseKeyPrefix split tr π b.1 b.2.1 b.2.2 frame p
  have hq : E Q = nativeUsePreGroupKeys split tr π b q g :=
    recoverNativeUseKeyPrefix split tr π b.1 b.2.1 b.2.2 frame q
  rw [← hp, ← hq]
  exact hh.inside P Q h


/-- Equality of the independent retained/discarded keys and the remaining
consumed groups fixes every physical key that is still live at the cut. -/
theorem nativeUsePreGroupKeys_eqOn_remaining {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p q : OriginalUsePads v)
    (hLive : (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).1 =
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).1)
    (hDiscard : (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.2 =
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.2)
    (hFuture : ∀ j : NativeUseGroup, g.ordinal ≤ j.ordinal →
      j.componentPads v (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.1 =
        j.componentPads v (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.1) :
    Set.EqOn (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) g)
      (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys q) g)
      (nativeUseRetiredSlots tr g)ᶜ := by
  let E := useKeyTrajectory split tr π b.1 b.2.1 b.2.2
  let K := padComponents (Positions v)
  let T := useKeyTables split tr π b.1 b.2.1 b.2.2
  have hPark (s : UseParkedSlot) (u : OriginalUsePads v) :
      K ((T u.1).2 s) = E (originalNativeUseKeys u) (useLiveSlots.symm (.inr s)) := by
    change K (K.symm (E (originalNativeUseKeys u) (useLiveSlots.symm (.inr s)))) = _
    rw [Equiv.apply_symm_apply]
  have hPark_eq (s : UseParkedSlot) (hs : K ((T p.1).2 s) = K ((T q.1).2 s)) :
      E (originalNativeUseKeys p) (useLiveSlots.symm (.inr s)) =
        E (originalNativeUseKeys q) (useLiveSlots.symm (.inr s)) :=
    (hPark s p).symm.trans (hs.trans (hPark s q))
  apply nativeUsePreGroupKeys_agree_of_final_agree split tr π b g
  intro s hs
  change E (originalNativeUseKeys p) s = E (originalNativeUseKeys q) s
  rcases s with a | (h | ⟨c,j⟩)
  · let F : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    obtain ⟨x,rfl⟩ := F.surjective a
    rcases x with i | i
    · change E (originalNativeUseKeys p) (useWire (i.castAdd 3)) =
        E (originalNativeUseKeys q) (useWire (i.castAdd 3))
      have hp := useKeyTables_live split tr π b.1 b.2.1 b.2.2 p.1 i
      have hq := useKeyTables_live split tr π b.1 b.2.1 b.2.2 q.1 i
      exact hp.symm.trans ((congrArg K (congrFun hLive i)).trans hq)
    · let d := i.rev
      have hi : F (.inr i) = Fin.natAdd 3 d.rev := by
        have hd : d.rev = i := Fin.rev_rev i
        rw [hd]
        exact finSumFinEquiv_apply_right (m := 3) i
      have hLater : g.ordinal ≤ (NativeUseGroup.direct d).ordinal := le_of_not_gt
        (fun he => hs ⟨d,hi,he⟩)
      have he := hFuture (.direct d) hLater
      change K ((T p.1).2 (.inl d.rev)) = K ((T q.1).2 (.inl d.rev)) at he
      rw [hi]
      exact hPark_eq (.inl d.rev) he
  · have hLater : g.ordinal ≤ (NativeUseGroup.hadamard h).ordinal := le_of_not_gt hs
    have he := congrArg Prod.fst (hFuture (.hadamard h) hLater)
    exact hPark_eq (.inr (.inl h)) he
  · cases hh : (tr j).1 with
    | false =>
      have hLater : g.ordinal ≤ (NativeUseGroup.controlled c).ordinal := le_of_not_gt
        (fun he => hs ⟨hh,he⟩)
      have he := congrFun (congrArg Prod.fst (hFuture (.controlled c) hLater)) (split.symm (.inl j))
      change K ((match split (split.symm (.inl j)) with
        | .inl k => (if (tr k).1 then (p.2.2 c).lowerInput (tr k).2 else (T p.1).2 (.inr (.inr (c,k))),
          (p.2.2 c).firstLeft k)
        | .inr k => ((p.2.2 c).firstRight k,(p.2.2 c).secondLeft k)).1) =
        K ((match split (split.symm (.inl j)) with
        | .inl k => (if (tr k).1 then (q.2.2 c).lowerInput (tr k).2 else (T q.1).2 (.inr (.inr (c,k))),
          (q.2.2 c).firstLeft k)
        | .inr k => ((q.2.2 c).firstRight k,(q.2.2 c).secondLeft k)).1) at he
      simp only [Equiv.apply_symm_apply, hh, Bool.false_eq_true, if_false] at he
      exact hPark_eq (.inr (.inr (c,j))) he
    | true =>
      have hj : tr.symm (true,(tr j).2) = j := by
        apply tr.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hh.symm rfl
      have he := congrArg K (congrFun (congrFun hDiscard c) (tr j).2)
      change K ((T p.1).2 (.inr (.inr (c,tr.symm (true,(tr j).2))))) =
        K ((T q.1).2 (.inr (.inr (c,tr.symm (true,(tr j).2))))) at he
      rw [hj] at he
      exact hPark_eq (.inr (.inr (c,j))) he


/-- The original measurement word preserves both coordinates of the native
consumed pad, including before-Bell to after-CNOT transport. -/
theorem nativeUseGroup_physicalWordPad_injective (v : ℕ) (g : NativeUseGroup) :
    Function.Injective (g.physicalWordPad v) := by
  cases g with
  | hadamard h =>
    intro p q hp
    have he : (physicalBellPadEquiv v 1)
        ((fun _ : Fin 1 => p.1),fun _ : Fin 1 => p.2) =
        (physicalBellPadEquiv v 1) ((fun _ : Fin 1 => q.1),fun _ : Fin 1 => q.2) := by
      rw [physicalBellPadEquiv_apply, physicalBellPadEquiv_apply]
      exact hp
    have hEq := (physicalBellPadEquiv v 1).injective he
    exact Prod.ext (congrFun (congrArg Prod.fst hEq) 0) (congrFun (congrArg Prod.snd hEq) 0)
  | controlled c =>
    intro p q hp
    apply (physicalBellPadEquiv v 8).injective
    rw [← Prod.eta p, ← Prod.eta q, physicalBellPadEquiv_apply, physicalBellPadEquiv_apply]
    exact hp
  | direct r =>
    exact (directWordPadEquiv v (if r = 0 then .x else .z)).injective

/-- Equality of the remaining original grouped computational pad words
determines each native live key even after all previous reports have been
forgotten. -/
theorem nativeUsePreGroupKeys_eqOn_remaining_words {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p q : OriginalUsePads v)
    (hLive : (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).1 =
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).1)
    (hDiscard : (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.2 =
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.2)
    (hWords : ∀ j : NativeUseGroup, g.ordinal ≤ j.ordinal →
      packNativeUseGroupPads v (useConsumedMeasurementBasis v
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.1) j =
        packNativeUseGroupPads v (useConsumedMeasurementBasis v
          (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.1) j) :
    Set.EqOn (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) g)
      (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys q) g)
      (nativeUseRetiredSlots tr g)ᶜ := by
  apply nativeUsePreGroupKeys_eqOn_remaining split tr π b g p q hLive hDiscard
  intro j hj
  apply nativeUseGroup_physicalWordPad_injective v j
  rw [nativeUseGroup_physicalWordPad_eq_packed, nativeUseGroup_physicalWordPad_eq_packed]
  exact hWords j hj


/-- Every not-yet-measured auxiliary key is recovered from its own remaining
group. Earlier auxiliary keys have no role in subsequent pad operators. -/
theorem nativeUseAuxKeys_agree_of_remaining {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p q : OriginalUsePads v)
    (hFuture : ∀ j : NativeUseGroup, g.ordinal ≤ j.ordinal →
      j.componentPads v (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.1 =
        j.componentPads v (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.1) :
    (∀ h : Fin 4, g.ordinal ≤ (NativeUseGroup.hadamard h).ordinal →
      (originalNativeUseAux p).1 h = (originalNativeUseAux q).1 h) ∧
    (∀ c : Fin 3, g.ordinal ≤ (NativeUseGroup.controlled c).ordinal →
      (originalNativeUseAux p).2 c = (originalNativeUseAux q).2 c) := by
  have hMeasured (j : NativeUseGroup) (hj : g.ordinal ≤ j.ordinal) :
      nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) j =
        nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys q) (originalNativeUseAux q) j := by
    rw [← nativeUseGroupMeasuredPads_eq_original split tr π b p j,
      ← nativeUseGroupMeasuredPads_eq_original split tr π b q j]
    exact hFuture j hj
  constructor
  · intro h hh
    exact congrArg Prod.snd (hMeasured (.hadamard h) hh)
  · intro c hc
    have he := hMeasured (.controlled c) hc
    apply ControlledUseAuxiliaryPads.ext
    · funext i
      have hk := congrFun (congrArg Prod.fst he) (split.symm (.inl (tr.symm (true,i))))
      simpa only [nativeUseGroupMeasuredPads, nativeControlledReadKeys, Equiv.apply_symm_apply,
        if_true] using hk
    · funext i
      have hk := congrFun (congrArg Prod.snd he) (split.symm (.inl i))
      simpa only [nativeUseGroupMeasuredPads, nativeControlledReadKeys, Equiv.apply_symm_apply] using hk
    · funext i
      have hk := congrFun (congrArg Prod.fst he) (split.symm (.inr i))
      simpa only [nativeUseGroupMeasuredPads, nativeControlledReadKeys, Equiv.apply_symm_apply] using hk
    · funext i
      have hk := congrFun (congrArg Prod.snd he) (split.symm (.inr i))
      simpa only [nativeUseGroupMeasuredPads, nativeControlledReadKeys, Equiv.apply_symm_apply] using hk

end QSampVerif.CCZInjection
