import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZBasis
import Theorems.Lem_QSampVerif_ProtocolTargetPlacementContraction
import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript
open FourOriginalClearFrontier
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev RootWords (v d : ℕ) (jobs : List PreparationTreeKind) :=
  FourOriginalRosterWords d (originalRosterWidth jobs v) (Cuts jobs d)
private abbrev CCZWords (v d : ℕ) (jobs : List PreparationTreeKind) := OriginalRosterCCZRows v d jobs → Bool
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

private def insertReferenceBasis {A B R : Type*} [DecidableEq A] [DecidableEq R]
    (E : B ≃ A × R) (blank : R) : Matrix B A ℂ :=
  targetPlacedReferenceOperator (fun x => (E x).1) (fun x => if (E x).2 = blank then 1 else 0)

private theorem insertReferenceBasis_isometry {A B R : Type*} [Fintype B] [Fintype A]
    [Fintype R] [DecidableEq A] [DecidableEq R] (E : B ≃ A × R) (blank : R) :
    (insertReferenceBasis E blank)ᴴ * insertReferenceBasis E blank = 1 := by
  let L := insertReferenceBasis E blank
  ext a b
  change (Lᴴ * L) a b = _
  rw [Matrix.mul_apply, ← E.symm.sum_comp (fun x => Lᴴ a x * L x b)]
  have hEntry (z : A × R) (a : A) : L (E.symm z) a = if z = (a,blank) then 1 else 0 := by
    rcases z with ⟨c,r⟩
    by_cases h : c = a <;>
      simp [L,insertReferenceBasis,targetPlacedReferenceOperator,h,Prod.mk.injEq]
  simp only [Matrix.conjTranspose_apply,hEntry,Matrix.one_apply]
  have hCell (z : A × R) :
      star (if z = (a,blank) then (1 : ℂ) else 0) * (if z = (b,blank) then 1 else 0) =
        if z = (a,blank) then (if a = b then 1 else 0) else 0 := by
    by_cases h : z = (a,blank)
    · subst z
      simp [Prod.mk.injEq]
    · simp [h]
  simp only [hCell]
  rw [Finset.sum_eq_single (a,blank)]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- Install the live Four and CCZ words in the original ambient. Retired
coordinates use one fixed basis ket, since their actual correlations
have already been carried into the preceding ciphertext operator. -/
def originalRosterAfterFourCCZPlacement :
    Matrix (Qubits ambient) (OriginalRosterAfterFourCCZWords v d jobs) ℂ :=
  insertReferenceBasis R.originalRosterAfterFourCCZBasis (fun _ => false)

theorem originalRosterAfterFourCCZPlacement_entry (x : Qubits ambient)
    (z : OriginalRosterAfterFourCCZWords v d jobs) :
    R.originalRosterAfterFourCCZPlacement x z =
      if (R.originalRosterAfterFourCCZBasis x).1 = z then
        (if (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) then 1 else 0) else 0 := rfl

theorem originalRosterAfterFourCCZPlacement_isometry :
    R.originalRosterAfterFourCCZPlacementᴴ * R.originalRosterAfterFourCCZPlacement = 1 :=
  insertReferenceBasis_isometry R.originalRosterAfterFourCCZBasis (fun _ => false)

/-- Contract the arbitrary graph spectator coherently into the outer
operator and place its remaining columns on the actual selected wires. -/
def originalRosterAfterFourCCZOuter {S O : Type*} [Fintype S] (η : S → ℂ)
    (G : Matrix O (RootWords v d jobs × (CCZWords v d jobs × S)) ℂ) : Matrix O (Qubits ambient) ℂ :=
  let A := OriginalRosterAfterFourCCZWords v d jobs
  let E := Equiv.prodAssoc (RootWords v d jobs) (CCZWords v d jobs) S
  let T := targetPlacedReferenceOperator (Prod.fst : A × S → A) (η ∘ Prod.snd)
  (G.submatrix id E * T) * R.originalRosterAfterFourCCZPlacementᴴ

/-- The joint original prepared Four root and unopened CCZ input on
the actual physical basis, preserving the arbitrary original leaf kets. -/
def originalRosterAfterFourCCZCipher (columns : Columns v d jobs) : QState ambient :=
  fun x =>
    (if (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) then 1 else 0) *
      ((∏ j : FourJobs jobs, R.originalRosterPaddedRoot j (R.originalRosterRootWord j x)) *
        forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz) columns x)

/-- The clean Four root output and the unopened original CCZ complement
have the identical vector under the physical ambient contraction. -/
theorem originalRosterAfterFourCCZOuter_mulVec
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j))) (s : FourJobs jobs → ℂ)
    (hFrame : ∀ j : FourJobs jobs, let i := originalRosterJobIndex jobs j
      mixedSingleWalsh (publicFrameSplit (jobs[i].distillationOrientation v))
        (jobs[i].plainResourceColumn v (R.originalJobSecret i) π) = cssAmplitudes (V j) (s j))
    (columns : Columns v d jobs) {S O : Type*} [Fintype S] (η : S → ℂ)
    (G : Matrix O (RootWords v d jobs × (CCZWords v d jobs × S)) ℂ) :
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    G *ᵥ (fourOriginalRosterIdealRoots d (originalRosterWidth jobs v) pattern V s).padded
        (fun j _ => R.originalRosterKeyTape.1 j) (originalRosterCCZGraphComplement columns η) =
      R.originalRosterAfterFourCCZOuter η G *ᵥ R.originalRosterAfterFourCCZCipher columns := by
  intro pattern
  let A := OriginalRosterAfterFourCCZWords v d jobs
  let C := R.originalRosterAfterFourCCZBasis
  let E := Equiv.prodAssoc (RootWords v d jobs) (CCZWords v d jobs) S
  let T := targetPlacedReferenceOperator (Prod.fst : A × S → A) (η ∘ Prod.snd)
  let L := R.originalRosterAfterFourCCZPlacement
  let ψ : A → ℂ := fun z =>
    let x := C.symm (z,fun _ => false)
    (∏ j : FourJobs jobs, R.originalRosterPaddedRoot j (R.originalRosterRootWord j x)) *
      forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz) columns x
  let leaf := (fourOriginalRosterIdealRoots d (originalRosterWidth jobs v) pattern V s).padded
    (fun j _ => R.originalRosterKeyTape.1 j) (originalRosterCCZGraphComplement columns η)
  have hInput (z : A) (r : S) : leaf (E (z,r)) = ψ z * η r := by
    let x := C.symm (z,fun _ => false)
    have hx : (C x).1 = z := congrArg Prod.fst (C.apply_symm_apply (z,fun _ => false))
    have h := R.originalRosterAfterFourCCZIdeal V s hFrame columns η x r
    dsimp only at h
    have hChart : (R.originalRosterAfterFourCCZBasis x).1 = z := hx
    rw [hChart] at h
    exact h
  have hPlaced : L *ᵥ ψ = R.originalRosterAfterFourCCZCipher columns := by
    funext x
    have h : (L *ᵥ ψ) x = (if (C x).2 = (fun _ => false) then 1 else 0) * ψ (C x).1 :=
      targetPlacedReferenceOperator_mulVec (fun x => (C x).1)
        (fun x => if (C x).2 = (fun _ => false) then 1 else 0) ψ x
    rw [h]
    unfold originalRosterAfterFourCCZCipher
    change (if (C x).2 = (fun _ => false) then 1 else 0) * ψ (C x).1 =
      (if (C x).2 = (fun _ => false) then 1 else 0) * _
    split
    next hx =>
      have hy : C.symm ((C x).1,fun _ => false) = x := by
        rw [← hx]
        exact C.symm_apply_apply x
      simp only [ψ,hy]
    next => simp
  have hContract : T *ᵥ ψ = fun (z : A × S) => leaf (E z) := by
    funext ⟨z,r⟩
    rw [hInput]
    exact (targetPlacedReferenceOperator_mulVec Prod.fst (η ∘ Prod.snd) ψ (z,r)).trans (mul_comm _ _)
  change G *ᵥ leaf = (G.submatrix id E * T * Lᴴ) *ᵥ R.originalRosterAfterFourCCZCipher columns
  rw [← hPlaced,Matrix.mulVec_mulVec,Matrix.mul_assoc _ Lᴴ L,R.originalRosterAfterFourCCZPlacement_isometry,Matrix.mul_one]
  rw [← Matrix.mulVec_mulVec,hContract]
  funext o
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.submatrix_apply,Matrix.row,id_eq]
  exact (E.sum_comp (fun z => G o z * leaf z)).symm

/-- The uniform joint live reference and the original spectator dyad
keep exactly the same trace budget after installing the physical bank. -/
theorem originalRosterAfterFourCCZOuter_refMass
    {S O : Type*} [Fintype S] [Fintype O] (η : S → ℂ)
    (G : Matrix O (RootWords v d jobs × (CCZWords v d jobs × S)) ℂ) :
    let A := OriginalRosterAfterFourCCZWords v d jobs
    let E := Equiv.prodAssoc (RootWords v d jobs) (CCZWords v d jobs) S
    let L := R.originalRosterAfterFourCCZPlacement
    refMass (L * nativePacketUniformReference A * Lᴴ) (R.originalRosterAfterFourCCZOuter η G) =
      refMass (liveReference A (amplitudeDensity η)) (G.submatrix id E) := by
  intro A E L
  let T := targetPlacedReferenceOperator (Prod.fst : A × S → A) (η ∘ Prod.snd)
  let K := G.submatrix id E * T
  have hLift : Lᴴ * L = 1 := R.originalRosterAfterFourCCZPlacement_isometry
  calc
    _ = refMass (nativePacketUniformReference A) K := by
      change refMass (L * nativePacketUniformReference A * Lᴴ) (K * Lᴴ) = _
      let U := nativePacketUniformReference A
      have hJoin : (K * Lᴴ) * (L * U * Lᴴ) * (K * Lᴴ)ᴴ = K * U * Kᴴ := by
        rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
        calc
          _ = K * (Lᴴ * L) * U * (Lᴴ * L) * Kᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hLift,Matrix.mul_one,Matrix.mul_one]
      rw [refMass,refMass,hJoin]
    _ = _ := by
      exact targetPlacedReference_uniformMass (Prod.fst : A × S → A) Prod.snd η (G.submatrix id E)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
