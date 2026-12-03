import Theorems.Lem_QSampVerif_CCZNativeLoadedRounds

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

/-- Position of the measuring group in the literal verifier key-update list. -/
def NativeUseGroup.keyStage : NativeUseGroup → ℕ
  | .hadamard h => ![2,4,6,12] h
  | .controlled c => ![5,8,10] c
  | .direct d => ![4,8,10] d

/-- The actual verifier's key frame just before the specified group. -/
def nativeUsePreGroupKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v)
    (g : NativeUseGroup) : NativeUseKeys v :=
  (((useKeyStages split tr π b.1 b.2.1 b.2.2).take g.keyStage).foldl Equiv.trans (Equiv.refl _)) key

/-- The keys consumed by a loaded native cut, with the data pads from the
actual running key frame and the auxiliary pads from the original table. -/
def nativeUseGroupMeasuredPads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (g : NativeUseGroup) : g.measuredPads v :=
  let before := nativeUsePreGroupKeys split tr π b key g
  match g with
  | .hadamard h => (before (useWire (![5,1,1,2] h)),aux.1 h)
  | .controlled c => nativeControlledReadKeys split tr (aux.2 c) before (![0,0,1] c) (![1,2,2] c)
  | .direct d => before (useWire (Fin.natAdd 3 d.rev))

private theorem nativeUseVerifierChecks_iff {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (key : NativeUseKeys v) (raw : UseRawRecord v) (b : UseDecodedRecord) :
    (∀ g : NativeUseGroup,
      g.verifierAccepts v π raw b (nativeUseGroupMeasuredPads split tr π b key aux g)) ↔
    (NativeUseGroup.hadamard 0).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.hadamard 0)) ∧
    (NativeUseGroup.direct 0).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.direct 0)) ∧
    (NativeUseGroup.hadamard 1).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.hadamard 1)) ∧
    (NativeUseGroup.controlled 0).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.controlled 0)) ∧
    (NativeUseGroup.hadamard 2).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.hadamard 2)) ∧
    (NativeUseGroup.direct 1).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.direct 1)) ∧
    (NativeUseGroup.controlled 1).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.controlled 1)) ∧
    (NativeUseGroup.direct 2).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.direct 2)) ∧
    (NativeUseGroup.controlled 2).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.controlled 2)) ∧
    (NativeUseGroup.hadamard 3).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.hadamard 3)) := by
  constructor
  · intro h
    exact ⟨h _,h _,h _,h _,h _,h _,h _,h _,h _,h _⟩
  · rintro ⟨h0,hx,h1,c0,h2,hz1,c1,hz2,c2,h3⟩ g
    cases g with
    | hadamard j => fin_cases j <;> assumption
    | controlled j => fin_cases j <;> assumption
    | direct j => fin_cases j <;> assumption

private theorem useDecodedRecord_eta (b : UseDecodedRecord) :
    (![b.1 0,b.1 1,b.1 2,b.1 3], ![b.2.1 0,b.2.1 1,b.2.1 2], b.2.2) = b := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl

/-- All ten grouped strict read predicates hold exactly for the verifier's
successful original raw report, with the selected decoded transcript fixed. -/
theorem decodeNativeUse_eq_some_iff_groups {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (key : NativeUseKeys v) (raw : UseRawRecord v) (b : UseDecodedRecord) :
    decodeNativeUse split tr π aux key raw = some b ↔ ∀ g : NativeUseGroup,
      g.verifierAccepts v π raw b (nativeUseGroupMeasuredPads split tr π b key aux g) := by
  rw [nativeUseVerifierChecks_iff split tr π aux key raw b]
  dsimp only [decodeNativeUse, Option.bind_eq_bind, NativeUseGroup.verifierAccepts,
    nativeUseGroupMeasuredPads, nativeUsePreGroupKeys, NativeUseGroup.keyStage, useKeyStages,
    decodeNativeControlledCNOT, useDecodedBit, List.take, List.foldl_cons, List.foldl_nil,
    Equiv.trans_apply, Equiv.refl_apply]
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨h0,hh0,u,hu,h1,hh1,c0,hc0,h2,hh2,z1,hz1,c1,hc1,z2,hz2,c2,hc2,h3,hh3,rfl⟩
    exact ⟨hh0,hu,hh1,hc0,hh2,hz1,hc1,hz2,hc2,hh3⟩
  · rintro ⟨h0,hu,h1,c0,h2,hz1,c1,hz2,c2,h3⟩
    exact ⟨b.1 0,h0,b.2.2.1,hu,b.1 1,h1,b.2.1 0,c0,b.1 2,h2,b.2.2.2.1,hz1,b.2.1 1,c1,
      b.2.2.2.2,hz2,b.2.1 2,c2,b.1 3,h3,useDecodedRecord_eta b⟩

private abbrev PacketPad (v : ℕ) := Report v × Report v

/-- Extract each native measurement group's packet pads without the Bell
propagation and basis orientation that the word matrix handles separately. -/
def NativeUseGroup.componentPads (v : ℕ) (p : UseConsumedPads (PacketPad v))
    (g : NativeUseGroup) : g.measuredPads v :=
  let K := padComponents (Positions v)
  match g with
  | .hadamard h => (K (p.1 h).1,K (p.1 h).2)
  | .controlled c => (fun i => K (p.2.1 c i).1,fun i => K (p.2.1 c i).2)
  | .direct d => K (p.2.2 d)

/-- The grouped coordinate equivalence supplies the exact physical word pad
used by the native cut, including its gate-specific basis orientation. -/
theorem nativeUseGroup_physicalWordPad_eq_packed (v : ℕ) (p : UseConsumedPads (PacketPad v))
    (g : NativeUseGroup) :
    g.physicalWordPad v (g.componentPads v p) =
      packNativeUseGroupPads v (useConsumedMeasurementBasis v p) g := by
  cases g with
  | hadamard h =>
    let K := padComponents (Positions v)
    change physicalBellWordPad v 1 (fun _ => K (p.1 h).1) (fun _ => K (p.1 h).2) =
      packBellPadCoordinates v 1 (fun _ => useBellMeasuredPad v (p.1 h))
    simpa only [K, Equiv.symm_apply_apply, Prod.eta] using
      (packBellPadCoordinates_native v 1 (fun _ => K (p.1 h).1) (fun _ => K (p.1 h).2)).symm
  | controlled c =>
    let K := padComponents (Positions v)
    change physicalBellWordPad v 8 (fun j => K (p.2.1 c j).1) (fun j => K (p.2.1 c j).2) =
      packBellPadCoordinates v 8 (fun j => useBellMeasuredPad v (p.2.1 c j))
    simpa only [K, Equiv.symm_apply_apply, Prod.eta] using
      (packBellPadCoordinates_native v 8 (fun j => K (p.2.1 c j).1) (fun j => K (p.2.1 c j).2)).symm
  | direct d =>
    let K := padComponents (Positions v)
    change ((useReportWord v).prodCongr (useReportWord v))
        (useBasisPad v (if d = 0 then .x else .z) (K.symm (K (p.2.2 d)))) =
      ((useReportWord v).prodCongr (useReportWord v))
        (useBasisPad v (if d = 0 then .x else .z) (p.2.2 d))
    rw [Equiv.symm_apply_apply]

private theorem directGroup_preKey_eq {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v)
    (d : Fin 3) :
    useKeyTrajectory split tr π b.1 b.2.1 b.2.2 key (useWire (Fin.natAdd 3 d.rev)) =
      nativeUsePreGroupKeys split tr π b key (.direct d) (useWire (Fin.natAdd 3 d.rev)) := by
  rw [useKeyTrajectory_directChronologicalConsumed]
  fin_cases d
  · rfl
  · simp only [nativeUsePreGroupKeys, NativeUseGroup.keyStage, useKeyStages]
    change _ = (usePauliKeys π 2 false b.2.2.1
      (useHKeys π 1 2 (b.1 2)
        (useControlledCNOTKeys split tr π 0 0 1 b.2.2.1 (b.2.1 0)
          (useHKeys π 1 1 (b.1 1) _))) (useWire 4))
    repeat first | rw [usePauliKeys_away] | rw [useHKeys_away] | rw [useControlledCNOTKeys_away]
    all_goals first | rfl | decide +revert
  · have hwire : Fin.natAdd 3 ((2 : Fin 3).rev) = 3 := by decide
    let j := useWire (Fin.natAdd 3 ((2 : Fin 3).rev))
    change (((useKeyStages split tr π b.1 b.2.1 b.2.2).take 4).foldl Equiv.trans (Equiv.refl _)) key j =
      nativeUsePreGroupKeys split tr π b key (.direct 2) j
    have hj : j = useWire 3 := congrArg useWire hwire
    rw [hj]
    have hpref : (![4,8,10] (2 : Fin 3) : ℕ) = 10 := by decide
    simp only [nativeUsePreGroupKeys, NativeUseGroup.keyStage, hpref, useKeyStages]
    simp only [List.take, List.foldl_cons, List.foldl_nil, Equiv.trans_apply, Equiv.refl_apply]
    repeat first | rw [usePauliKeys_away] | rw [useHKeys_away] | rw [useControlledCNOTKeys_away]
    all_goals first | rfl | decide +revert
/-- Interpret the original sampled pad table as native physical packet keys. -/
def originalNativeUseKeys {v : ℕ} (p : OriginalUsePads v) : NativeUseKeys v :=
  fun s => padComponents (Positions v) (p.1 s)

/-- Auxiliary original samples are interpreted with the same ordering as the
literal verifier and both controlled-gadget layers. -/
def originalNativeUseAux {v : ℕ} (p : OriginalUsePads v) : UseAuxiliaryPads (Pad (Positions v)) :=
  let K := padComponents (Positions v)
  (fun h => K (p.2.1 h), fun c => {
    lowerInput := fun j => K ((p.2.2 c).lowerInput j)
    firstLeft := fun j => K ((p.2.2 c).firstLeft j)
    firstRight := fun j => K ((p.2.2 c).firstRight j)
    secondLeft := fun j => K ((p.2.2 c).secondLeft j) })

/-- The exact original-pad permutation gives each native physical packet its
key at consumption, even if that packet was an earlier gate's output. -/
theorem nativeUseGroupMeasuredPads_eq_original {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) (g : NativeUseGroup) :
    let a := originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p
    g.componentPads v a.2.1 =
      nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) g := by
  let K := padComponents (Positions v)
  let key := originalNativeUseKeys p
  let T := useKeyTables split tr π b.1 b.2.1 b.2.2 p.1
  let traj := useKeyTrajectory split tr π b.1 b.2.1 b.2.2
  have hPark (s : UseParkedSlot) : K (T.2 s) = traj key (useLiveSlots.symm (.inr s)) := by
    change K (K.symm (traj key (useLiveSlots.symm (.inr s)))) = _
    rw [Equiv.apply_symm_apply]
  cases g with
  | hadamard h =>
    change (K (T.2 (.inr (.inl h))),K (p.2.1 h)) =
      (nativeUsePreGroupKeys split tr π b key (.hadamard h) (useWire (![5,1,1,2] h)), K (p.2.1 h))
    refine Prod.ext ((hPark (.inr (.inl h))).trans ?_) rfl
    exact useKeyTrajectory_hChronologicalConsumed split tr π b.1 b.2.1 b.2.2 key h
  | direct d =>
    change K (T.2 (.inl d.rev)) =
      nativeUsePreGroupKeys split tr π b key (.direct d) (useWire (Fin.natAdd 3 d.rev))
    exact (hPark (.inl d.rev)).trans (directGroup_preKey_eq split tr π b key d)
  | controlled c =>
    let pre := nativeUsePreGroupKeys split tr π b key (.controlled c)
    have hC (j : Fin 2) : K (T.2 (.inr (.inr (c,tr.symm (false,j))))) =
        pre (useWire (![![0,0,1] c, ![1,2,2] c] j)) := by
      refine (hPark (.inr (.inr (c,tr.symm (false,j))))).trans ?_
      have h := useKeyTrajectory_controlledChronologicalConsumed split tr π b.1 b.2.1 b.2.2 key c
      fin_cases j
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    change
      ((fun i => K ((match split i with
        | .inl j => (if (tr j).1 then (p.2.2 c).lowerInput (tr j).2 else T.2 (.inr (.inr (c,j))),
          (p.2.2 c).firstLeft j)
        | .inr j => ((p.2.2 c).firstRight j,(p.2.2 c).secondLeft j)).1)),
       fun i => K ((match split i with
        | .inl j => (if (tr j).1 then (p.2.2 c).lowerInput (tr j).2 else T.2 (.inr (.inr (c,j))),
          (p.2.2 c).firstLeft j)
        | .inr j => ((p.2.2 c).firstRight j,(p.2.2 c).secondLeft j)).2)) =
      nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 c) pre (![0,0,1] c) (![1,2,2] c)
    apply Prod.ext
    · funext i
      cases hs : split i with
      | inl j =>
        simp only [nativeControlledReadKeys, hs, originalNativeUseAux, K]
        cases hb : (tr j).1 with
        | false =>
          have hj : tr.symm (false,(tr j).2) = j := by
            apply tr.injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext hb.symm rfl
          simpa only [hb, Bool.false_eq_true, if_false, hj, K] using hC (tr j).2
        | true => simp only [if_true]
      | inr j => simp only [nativeControlledReadKeys, hs, originalNativeUseAux, K]
    · funext i
      cases hs : split i <;> simp only [nativeControlledReadKeys, hs, originalNativeUseAux, K]

/-- Each flattened cut gets exactly the physical word pad used by the original
verifier, with no dependence on how the full prover operation is factored. -/
theorem originalUseGroupedPadEquiv_physicalPad {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (p : Fin 14 → OriginalUsePads v) (cut : Fin (14 * 10)) :
    let i : Fin 14 := (finProdFinEquiv.symm cut : Fin 14 × Fin 10).1
    let g := nativeUseLayerGroup cut
    let measured := nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i))
      (originalNativeUseAux (p i)) g
    g.physicalWordPad v measured =
      (originalUseGroupedPadEquiv split tr π (fun j => (b j).1)
        (fun j => (b j).2.1) (fun j => (b j).2.2) p).2.1 cut := by
  let i : Fin 14 := (finProdFinEquiv.symm cut : Fin 14 × Fin 10).1
  let g := nativeUseLayerGroup cut
  let original := originalUsePadEquiv split tr π (b i).1 (b i).2.1 (b i).2.2 (p i)
  refine (congrArg (g.physicalWordPad v)
    (nativeUseGroupMeasuredPads_eq_original split tr π (b i) (p i) g).symm).trans ?_
  exact nativeUseGroup_physicalWordPad_eq_packed v original.2.1 g

/-- The native verifier accepts exactly the complete selected raw history
tested by all 140 loaded matrix cuts with their reindexed original pads.
This holds for arbitrary malicious matrices on each cut's live reference. -/
theorem decodeNativeUseLayer_eq_some_iff_groupRounds {v : ℕ}
    {Out Ref : Fin (14 * 10) → Type*} [∀ k, Fintype (Ref k)] [∀ k, DecidableEq (Ref k)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (M : ∀ k : Fin (14 * 10), let g := nativeUseLayerGroup k
      Matrix ((Fin (g.width v) → ZMod 2) × Out k)
        ((Fin (g.width v) → ZMod 2) × g.survivingBasis v (Ref k)) ℂ) :
    (∀ i, decodeNativeUse split tr π (originalNativeUseAux (p i))
      (originalNativeUseKeys (p i)) (raw i) = some (b i)) ↔
    ∀ k : Fin (14 * 10),
      let i : Fin 14 := (finProdFinEquiv.symm k : Fin 14 × Fin 10).1
      let g := nativeUseLayerGroup k
      let a := loadedNativeUseRound (Ref := Ref k) (Out := Out k) v split tr π g (raw i) (b i) (M k)
      let key : (Fin (g.width v) → ZMod 2) × (Fin (g.width v) → ZMod 2) :=
        (originalUseGroupedPadEquiv split tr π (fun j => (b j).1)
        (fun j => (b j).2.1) (fun j => (b j).2.2) p).2.1 k
      a.raw + key.1 ∈ a.accept a.raw := by
  let valid (i : Fin 14) (g : NativeUseGroup) :=
    g.verifierAccepts v π (raw i) (b i)
      (nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i))
        (originalNativeUseAux (p i)) g)
  have h (k : Fin (14 * 10)) :
      let i : Fin 14 := (finProdFinEquiv.symm k : Fin 14 × Fin 10).1
      let g := nativeUseLayerGroup k
      let a := loadedNativeUseRound (Ref := Ref k) (Out := Out k) v split tr π g (raw i) (b i) (M k)
      let key : (Fin (g.width v) → ZMod 2) × (Fin (g.width v) → ZMod 2) :=
        (originalUseGroupedPadEquiv split tr π (fun j => (b j).1)
        (fun j => (b j).2.1) (fun j => (b j).2.2) p).2.1 k
      a.raw + key.1 ∈ a.accept a.raw ↔ valid i g := by
    dsimp only
    rw [← originalUseGroupedPadEquiv_physicalPad split tr π b p k]
    exact loadedNativeUseRound_accept v split tr π _ _ _ (M k) _
  constructor
  · intro accept k
    exact (h k).2 ((decodeNativeUse_eq_some_iff_groups split tr π _ _ _ _).1 (accept _) _)
  · intro accept i
    apply (decodeNativeUse_eq_some_iff_groups split tr π _ _ _ _).2
    intro g
    let k : Fin (14 * 10) := finProdFinEquiv (i,nativeUseGroupEquiv.symm g)
    have accepted := (h k).1 (accept k)
    change valid (finProdFinEquiv.symm k : Fin 14 × Fin 10).1
      (nativeUseGroupEquiv (finProdFinEquiv.symm k : Fin 14 × Fin 10).2) at accepted
    simpa only [k, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using accepted

end QSampVerif.CCZInjection
