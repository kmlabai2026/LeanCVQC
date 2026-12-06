import Theorems.Lem_QSampVerif_NativeFourOriginalRosterRoots
import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterChart
import Theorems.Lem_QSampVerif_ProtocolPreparedRosterSelection
import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryCoordinates

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 16000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Last (jobs : List PreparationTreeKind) (depth : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder depth).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → Word (jobs[j].resourceRows v) → ℂ

theorem originalRosterJobIndex_four {jobs : List PreparationTreeKind} (i : FourJobs jobs) :
    jobs[originalRosterJobIndex jobs i] ≠ .ccz := by
  have h := (fourPreparationJobIndices_valid jobs _ (List.getElem_mem i.isLt)).2
  change jobs.getD (originalRosterJobIndex jobs i).val .ccz ≠ .ccz at h
  rwa [List.getD_eq_getElem _ _ (originalRosterJobIndex jobs i).isLt] at h

/-- The original mixed-width chronology indexes exactly the selected
non-CCZ jobs of the preparation roster. -/
def originalRosterJobEquiv (jobs : List PreparationTreeKind) :
    FourJobs jobs ≃ {j : Fin jobs.length // jobs[j] ≠ .ccz} :=
  Equiv.ofBijective (fun i => ⟨originalRosterJobIndex jobs i,originalRosterJobIndex_four i⟩) (by
    constructor
    · intro i j h
      have hIndex : (fourPreparationJobIndices jobs)[i] = (fourPreparationJobIndices jobs)[j] :=
        congrArg (fun a : {j : Fin jobs.length // jobs[j] ≠ .ccz} => a.val.val) h
      have hNodup : (fourPreparationJobIndices jobs).Nodup := List.nodup_range.filter _
      exact List.nodup_iff_injective_getElem.mp hNodup hIndex
    · intro j
      have hm : j.val.val ∈ fourPreparationJobIndices jobs := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr j.val.isLt,?_⟩
        rw [List.getD_eq_getElem _ _ j.val.isLt]
        exact decide_eq_true j.property
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨i,hi⟩,Subtype.ext (Fin.ext he)⟩)

/-- The zero-indexed physical survivor of every scheduled Four job. -/
def originalRosterRootLeaf {jobs : List PreparationTreeKind} (depth : ℕ) (i : FourJobs jobs) :
    Fin ((jobs[originalRosterJobIndex jobs i]).realCopies depth) :=
  ⟨0,by
    rw [jobs[originalRosterJobIndex jobs i].realCopies_of_four depth (originalRosterJobIndex_four i)]
    positivity⟩

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The independent root key is exactly the original propagated pad
on the physical surviving row of the corresponding roster job. -/
theorem originalRosterKeyTape_kept (i : FourJobs jobs) :
    R.originalRosterKeyTape.1 i = distillationReplayKey (jobs[originalRosterJobIndex jobs i].distillationOrientation v)
      (R.originalLeafPads (originalRosterJobIndex jobs i)) 0 depth := by
  change (fourOriginalFullKeyTape (jobs[originalRosterJobIndex jobs i].distillationOrientation v)
    (R.originalRosterLeafPads i)).1 = _
  exact fourOriginalFullKeyTape_root _ _ _ (fun _ => rfl)

/-- Every surviving original Four word has its own physical wires.
The placement is the original selected roster placement at copy zero. -/
def originalRosterRootPlace : (Σ i : FourJobs jobs, Fin (originalRosterWidth jobs v i)) ↪ Fin ambient where
  toFun q := R.originalWirePlacement ⟨originalRosterJobIndex jobs q.1,originalRosterRootLeaf depth q.1,q.2⟩
  inj' := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have he := R.originalWirePlacement.injective h
    have hj : i = j := (originalRosterJobEquiv jobs).injective
      (Subtype.ext (congrArg Sigma.fst he))
    subst j
    have hp : p.val = q.val := congrArg (fun a => a.2.2.val) he
    exact congrArg (Sigma.mk i) (Fin.ext hp)

theorem originalRosterRootPlace_range :
    Set.range R.originalRosterRootPlace =
      forestSelectedWires R.originalWirePlacement (fun a => jobs[a.1] ≠ .ccz ∧ a.2.val = 0) := by
  ext w
  constructor
  · rintro ⟨⟨i,r⟩,rfl⟩
    exact ⟨⟨originalRosterJobIndex jobs i,originalRosterRootLeaf depth i,r⟩,
      ⟨originalRosterJobIndex_four i,rfl⟩,rfl⟩
  · rintro ⟨⟨j,l,r⟩,⟨hFour,hZero⟩,rfl⟩
    obtain ⟨i,hi⟩ := (originalRosterJobEquiv jobs).surjective ⟨j,hFour⟩
    have hj : originalRosterJobIndex jobs i = j := congrArg Subtype.val hi
    subst j
    have hl : l = originalRosterRootLeaf depth i := Fin.ext hZero
    subst l
    exact ⟨⟨i,r⟩,rfl⟩

/-- Read every final mixed-width root at its original selected
physical register before decorating the original CNOT auxiliaries. -/
def originalRosterRootWord (i : FourJobs jobs) (x : Qubits ambient) :
    Word (originalRosterWidth jobs v i) :=
  (bitsEquiv _).symm (fun w =>
    x (R.originalWirePlacement ⟨originalRosterJobIndex jobs i,originalRosterRootLeaf depth i,w⟩))

def originalRosterTerminalWords (x : Qubits ambient) :
    FourOriginalRosterWords depth (originalRosterWidth jobs v) (Last jobs depth) :=
  fun i _ => R.originalRosterRootWord i x

private def fourRosterFinalLive {jobs : List PreparationTreeKind} (depth : ℕ) (i : FourJobs jobs) :
    FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take (fourOriginalRosterProgress depth (Last jobs depth) i)) ≃ Unit :=
  (Equiv.cast (congrArg (fun k => FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take k))
      (fourOriginalRosterProgress_end depth i))).trans
    ((Equiv.cast (congrArg FourOriginalLiveLeaf (List.take_length (l := fourTreeNodeOrder depth)))).trans
      (fourOriginalLiveLeaf_done depth))

private def fourRosterFinalWords (jobs : List PreparationTreeKind) (v depth : ℕ) :
    ((Σ i : FourJobs jobs, Fin (originalRosterWidth jobs v i)) → Bool) ≃
      FourOriginalRosterWords depth (originalRosterWidth jobs v) (Last jobs depth) where
  toFun b i _ := (bitsEquiv _).symm (fun w => b ⟨i,w⟩)
  invFun z q := bitsEquiv _ (z q.1 ((fourRosterFinalLive depth q.1).symm ())) q.2
  left_inv b := by
    funext ⟨i,w⟩
    exact congrFun ((bitsEquiv (originalRosterWidth jobs v i)).apply_symm_apply (fun w => b ⟨i,w⟩)) w
  right_inv z := by
    funext i l
    let e := fourRosterFinalLive depth i
    have hl : e.symm () = l := e.injective ((e.apply_symm_apply ()).trans (Subsingleton.elim () (e l)))
    change (bitsEquiv _).symm (bitsEquiv _ (z i (e.symm ()))) = z i l
    rw [Equiv.symm_apply_apply,hl]

/-- The terminal original Four register has exactly one word for every retained root job. -/
def fourOriginalRosterTerminalWordEquiv (jobs : List PreparationTreeKind) (v depth : ℕ) :
    (∀ i : FourJobs jobs, Word (originalRosterWidth jobs v i)) ≃
      FourOriginalRosterWords depth (originalRosterWidth jobs v) (Last jobs depth) :=
  let split := Equiv.piCongrRight (fun i : FourJobs jobs => bitsEquiv (originalRosterWidth jobs v i))
  (split.trans (Equiv.piCurry (fun (_ : FourJobs jobs) _ => Bool)).symm).trans (fourRosterFinalWords jobs v depth)

/-- The final original Four chart keeps all surviving words and the
complete reference on the complement of those word positions. -/
def originalRosterRootPhysicalBasis :
    Qubits ambient ≃ FourOriginalRosterWords depth (originalRosterWidth jobs v) (Last jobs depth) ×
      ({w : Fin ambient // w ∉ Set.range R.originalRosterRootPlace} → Bool) :=
  (targetLoadedBasis R.originalRosterRootPlace).trans
    ((fourRosterFinalWords jobs v depth).prodCongr (Equiv.refl _))

theorem originalRosterRootPhysicalBasis_words (x : Qubits ambient) :
    (R.originalRosterRootPhysicalBasis x).1 = R.originalRosterTerminalWords x := rfl

theorem originalRosterRootPhysicalBasis_outside (x : Qubits ambient)
    (w : {w : Fin ambient // w ∉ Set.range R.originalRosterRootPlace}) :
    (R.originalRosterRootPhysicalBasis x).2 w = x w.val := rfl

/-- The normalized physical survivor in its public preparation frame,
before applying the original terminal decoration. -/
def originalRosterPaddedRoot (i : FourJobs jobs) : Word (originalRosterWidth jobs v i) → ℂ :=
  wordPadMatrix (R.originalRosterKeyTape.1 i) *ᵥ
    jobs[originalRosterJobIndex jobs i].plainResourceColumn v (R.originalJobSecret (originalRosterJobIndex jobs i)) π

/-- The declared CSS description agrees with the physical original
preparation column for every scheduled mixed-width Four job. -/
theorem originalRosterCSS_exists :
    let width := originalRosterWidth jobs v
    let pattern (i : FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    ∃ (V : ∀ i, AddSubgroup (Word (width i))) (s : FourJobs jobs → ℂ),
      ∀ i, let j := originalRosterJobIndex jobs i
        mixedSingleWalsh (publicFrameSplit (pattern i))
          (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) = cssAmplitudes (V i) (s i) ∧
        ∀ r : Fin 3 → Word (width i),
          preparationDistillationDecodedChecks jobs[j] (R.originalJobSecret j) (PreparationTreeKind.reportPerm v π) r ↔
            r 0 ∈ V i ∧ r 1 ∈ cssPhaseStabilizers (V i) ∧ r 2 ∈ V i := by
  intro width pattern
  have hCSS (i : FourJobs jobs) := exists_preparationDistillationCSS jobs[originalRosterJobIndex jobs i]
    (originalRosterJobIndex_four i) v (PreparationTreeKind.reportPerm v π) (R.originalJobSecret (originalRosterJobIndex jobs i))
  choose V s hFrame hChecks using hCSS
  refine ⟨V,s,fun i => ⟨?_,hChecks i⟩⟩
  have h := hFrame i
  rw [flatTrapPermutation_reportPerm] at h
  exact h

/-- The normalized final Four vector is the product of the genuine
kept original ciphertext columns on the actual physical basis. All
untouched CCZ and private spectator data remain in the supplied slot. -/
theorem originalRosterIdealRoots_onOriginalWords
    (V : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i)))
    (s : FourJobs jobs → ℂ)
    (hFrame : ∀ i, let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (jobs[j].distillationOrientation v))
        (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) = cssAmplitudes (V i) (s i))
    {S : Type*} (aux : S → ℂ) (x : Qubits ambient) (r : S) :
    let pattern (i : FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    ((fourOriginalRosterIdealRoots depth (originalRosterWidth jobs v) pattern V s).padded
      (fun i _ => R.originalRosterKeyTape.1 i) aux) (R.originalRosterTerminalWords x,r) =
      (∏ i : FourJobs jobs, R.originalRosterPaddedRoot i (R.originalRosterRootWord i x)) * aux r := by
  intro pattern
  have hPlain (i : FourJobs jobs) :
      mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i)) =
        jobs[originalRosterJobIndex jobs i].plainResourceColumn v (R.originalJobSecret (originalRosterJobIndex jobs i)) π := by
    let W : (Word (originalRosterWidth jobs v i) → ℂ) → Word (originalRosterWidth jobs v i) → ℂ :=
      mixedSingleWalsh (publicFrameSplit (pattern i))
    let clear := jobs[originalRosterJobIndex jobs i].plainResourceColumn v (R.originalJobSecret (originalRosterJobIndex jobs i)) π
    have hh : W clear = cssAmplitudes (V i) (s i) := hFrame i
    exact (congrArg W hh).symm.trans (mixedSingleWalsh_involutive _ clear)
  unfold FourOriginalRosterClear.padded
  apply congrArg (· * aux r)
  apply Finset.prod_congr rfl
  intro i _
  let e := fourRosterFinalLive depth i
  have hProd (z : ℂ) : (∏ _ : FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take
      (fourOriginalRosterProgress depth (Last jobs depth) i)), z) = z := by
    rw [← e.symm.prod_comp]
    exact Fintype.prod_unique _
  change (∏ _ : FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take
      (fourOriginalRosterProgress depth (Last jobs depth) i)),
    (wordPadMatrix (R.originalRosterKeyTape.1 i) *ᵥ
      mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))) (R.originalRosterRootWord i x)) * 1 =
      R.originalRosterPaddedRoot i (R.originalRosterRootWord i x)
  rw [mul_one,hProd]
  exact congrFun (congrArg (wordPadMatrix (R.originalRosterKeyTape.1 i) *ᵥ ·) (hPlain i)) (R.originalRosterRootWord i x)

/-- The below-threshold original mixed-width Four branch passes its
one complex scalar to the genuine physical kept-root chart, without
changing the shared outside vector. -/
theorem originalRosterClear_terminal_onPhysicalBasis
    (V : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i)))
    (s : FourJobs jobs → ℂ)
    (hFrame : ∀ i, let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (jobs[j].distillationOrientation v))
        (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) = cssAmplitudes (V i) (s i))
    (aux : ({w : Fin ambient // w ∉ Set.range R.originalRosterRootPlace} → Bool) → ℂ) :
    let width := originalRosterWidth jobs v
    let pattern (i : FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    ∀ (F : FourOriginalRosterClear depth width pattern V s (Last jobs depth))
      (fault : FourJobs jobs → Fin (4^depth) → Bool),
      (∀ i, (F i).SupportBound (fault i)) →
      (∀ i, (Finset.univ.filter fun j => fault i j = true).card < 2^depth) →
      ∃ c : ℂ, F.weight = ‖c‖^2 ∧ ∀ x : Qubits ambient,
        F.padded (fun i _ => R.originalRosterKeyTape.1 i) aux (R.originalRosterRootPhysicalBasis x) =
          c * ((∏ i : FourJobs jobs, R.originalRosterPaddedRoot i (R.originalRosterRootWord i x)) *
            aux (R.originalRosterRootPhysicalBasis x).2) := by
  intro width pattern F fault hF hLow
  have hUnit (i : FourJobs jobs) :
      vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))) = 1 := by
    let W : (Word (width i) → ℂ) → Word (width i) → ℂ := mixedSingleWalsh (publicFrameSplit (pattern i))
    let j := originalRosterJobIndex jobs i
    let clear := jobs[j].plainResourceColumn v (R.originalJobSecret j) π
    have h : W clear = cssAmplitudes (V i) (s i) := hFrame i
    have he := (congrArg W h).symm.trans (mixedSingleWalsh_involutive _ clear)
    exact (congrArg vectorWeight he).trans (jobs[j].plainResourceColumn_weight v (R.originalJobSecret j) π)
  obtain ⟨c,hWeight,hProduct⟩ := F.padded_terminal_eq fault hF hLow hUnit
  refine ⟨c,hWeight,fun x => ?_⟩
  have h := congrFun (hProduct R.originalRosterKeyTape.1 aux) (R.originalRosterRootPhysicalBasis x)
  refine h.trans (congrArg (c * ·) ?_)
  change ((fourOriginalRosterIdealRoots depth width pattern V s).padded
    (fun i _ => R.originalRosterKeyTape.1 i) aux)
    (R.originalRosterTerminalWords x,(R.originalRosterRootPhysicalBasis x).2) = _
  exact R.originalRosterIdealRoots_onOriginalWords V s hFrame aux x _

theorem originalRosterPreparedLeaf_kept (i : FourJobs jobs) :
    let j := originalRosterJobIndex jobs i
    R.preparedLeaf j (originalRosterRootLeaf depth i) =
      if h : jobs[j] = .cnotPair then
        R.originalRosterPaddedRoot i ∘ terminalPullback v (congrArg (fun z => z.resourceRows v) h.symm)
      else R.originalRosterPaddedRoot i := by
  intro j
  have hFour : jobs[j] ≠ .ccz := originalRosterJobIndex_four i
  unfold preparedLeaf originalRosterPaddedRoot
  dsimp only
  simp only [if_neg hFour,R.originalRosterKeyTape_kept]
  rfl

private theorem decorateRoster_cnot_kept {v depth : ℕ} {jobs : List PreparationTreeKind}
    (columns : Columns v depth jobs) (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth))
    (hKind : jobs[j] = .cnotPair) (hZero : l.val = 0) :
    decorateRoster columns j l = columns j l ∘ terminalPullback v (congrArg (fun z => z.resourceRows v) hKind.symm) := by
  have hm : j.val ∈ gadgetTerminalJobIndices jobs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr j.isLt,?_⟩
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact decide_eq_true hKind
  obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp hm
  let i : Fin (gadgetTerminalJobIndices jobs).length := ⟨n,hn⟩
  have hj : terminalJob i = j := Fin.ext he
  subst j
  have hl : l = terminalJobRoot (depth := depth) i := Fin.ext hZero
  subst l
  exact decorateRoster_root columns i

/-- The prescribed actual CNOT decoration turns the clean bare Four
survivors into their original prepared columns. The input columns
at the other roster addresses can carry arbitrary amplitudes. -/
theorem originalRosterDecorated_keptRoot (columns : Columns v depth jobs)
    (hRoots : ∀ i : FourJobs jobs, columns (originalRosterJobIndex jobs i) (originalRosterRootLeaf depth i) =
      R.originalRosterPaddedRoot i) (i : FourJobs jobs) :
    let j := originalRosterJobIndex jobs i
    let leaf := originalRosterRootLeaf depth i
    decorateRoster columns j leaf = R.preparedLeaf j leaf := by
  intro j leaf
  rw [R.originalRosterPreparedLeaf_kept i]
  by_cases hKind : jobs[j] = .cnotPair
  · rw [dif_pos hKind,decorateRoster_cnot_kept columns j leaf hKind rfl,hRoots i]
    rfl
  · rw [dif_neg hKind,decorateRoster_other columns j hKind,hRoots i]

theorem originalRosterDecorated_selectedFour (columns : Columns v depth jobs)
    (hRoots : ∀ i : FourJobs jobs, columns (originalRosterJobIndex jobs i) (originalRosterRootLeaf depth i) =
      R.originalRosterPaddedRoot i) (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth))
    (hFour : jobs[j] ≠ .ccz) (hKeep : l.val = 0) :
    decorateRoster columns j l = R.preparedLeaf j l := by
  obtain ⟨i,hi⟩ := (originalRosterJobEquiv jobs).surjective ⟨j,hFour⟩
  have hj : originalRosterJobIndex jobs i = j := congrArg Subtype.val hi
  subst j
  have hl : l = originalRosterRootLeaf depth i := Fin.ext hKeep
  subst l
  exact R.originalRosterDecorated_keptRoot columns hRoots i

/-- At any actual roster interval, original terminal decoration
supplies the authenticated kept Four factors and preserves every
original CCZ leaf column. -/
theorem originalRosterDecorated_jointProduct (columns : Columns v depth jobs)
    (hRoots : ∀ i : FourJobs jobs, columns (originalRosterJobIndex jobs i) (originalRosterRootLeaf depth i) =
      R.originalRosterPaddedRoot i)
    (keep : (Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)) → Prop) (x : Qubits ambient) :
    forestSelectedProduct R.originalWirePlacement (fun a => isPreparedLeaf a ∧ keep a) (decorateRoster columns) x =
      forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] ≠ .ccz ∧ a.2.val = 0 ∧ keep a) R.preparedLeaf x *
        forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz ∧ keep a) columns x := by
  unfold forestSelectedProduct
  let Row := Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)
  let selected (p : Row → Prop) := @Finset.filter Row p (fun a => Classical.propDecidable (p a)) Finset.univ
  let all (a : Row) := isPreparedLeaf a ∧ keep a
  let four (a : Row) := jobs[a.1] ≠ .ccz
  let keptFour (a : Row) := jobs[a.1] ≠ .ccz ∧ a.2.val = 0 ∧ keep a
  let keptCCZ (a : Row) := jobs[a.1] = .ccz ∧ keep a
  let chosen := selected all
  let value (a : Row) := forestColumn R.originalWirePlacement (decorateRoster columns) a x
  have hSelected (p : Row → Prop) (a : Row) : a ∈ selected p ↔ p a :=
    (@Finset.mem_filter Row p (fun a => Classical.propDecidable (p a)) Finset.univ a).trans
      (by simp only [Finset.mem_univ,true_and])
  have hFour : chosen.filter four = selected keptFour := by
    apply Finset.ext
    intro a
    rw [Finset.mem_filter,hSelected,hSelected]
    constructor
    · exact fun ⟨⟨hPrep,hKeep⟩,hFour⟩ => ⟨hFour,hPrep.resolve_left hFour,hKeep⟩
    · exact fun ⟨hFour,hZero,hKeep⟩ => ⟨⟨Or.inr hZero,hKeep⟩,hFour⟩
  have hCCZ : chosen.filter (fun a => ¬four a) = selected keptCCZ := by
    apply Finset.ext
    intro a
    rw [Finset.mem_filter,hSelected,hSelected]
    exact ⟨fun ⟨⟨_,hKeep⟩,hCCZ⟩ => ⟨not_not.mp hCCZ,hKeep⟩,
      fun ⟨hCCZ,hKeep⟩ => ⟨⟨Or.inl hCCZ,hKeep⟩,not_not.mpr hCCZ⟩⟩
  change (∏ a ∈ chosen, value a) =
    (∏ a ∈ selected keptFour, forestColumn R.originalWirePlacement R.preparedLeaf a x) *
      ∏ a ∈ selected keptCCZ, forestColumn R.originalWirePlacement columns a x
  calc
    _ = (∏ a ∈ chosen.filter four, value a) * ∏ a ∈ chosen.filter (fun a => ¬four a), value a :=
      (Finset.prod_filter_mul_prod_filter_not chosen four value).symm
    _ = _ := by
      rw [hFour,hCCZ]
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro a ha
        obtain ⟨hKind,hZero,_⟩ := (hSelected keptFour a).mp ha
        unfold value forestColumn
        rw [R.originalRosterDecorated_selectedFour columns hRoots a.1 a.2 hKind hZero]
      · apply Finset.prod_congr rfl
        intro a ha
        have hKind : jobs[a.1] ≠ .cnotPair := by rw [((hSelected keptCCZ a).mp ha).1]; decide
        unfold value forestColumn
        rw [decorateRoster_other columns a.1 hKind]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
