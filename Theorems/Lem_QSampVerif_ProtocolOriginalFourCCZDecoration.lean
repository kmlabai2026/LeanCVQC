import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZAmbientInput

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript
open FourOriginalClearFrontier
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

private theorem terminalPullback_twice (v : ℕ) {n : ℕ} (h : PreparationTreeKind.cnotPair.resourceRows v = n)
    (x : Word n) : terminalPullback v h (terminalPullback v h x) = x := by
  cases h
  exact congrArg Prod.fst ((gadgetTerminalLayer v).padUpdate.symm_apply_apply (x,0))

private def originalFourRootDecoration (v : ℕ) (jobs : List PreparationTreeKind) (j : FourJobs jobs) :
    Equiv.Perm (Word (originalRosterWidth jobs v j)) :=
  if h : jobs[originalRosterJobIndex jobs j] = .cnotPair then
    let p := congrArg (fun z => z.resourceRows v) h.symm
    ⟨terminalPullback v p,terminalPullback v p,terminalPullback_twice v p,terminalPullback_twice v p⟩
  else Equiv.refl _

private def originalFourCCZWordDecoration (v d : ℕ) (jobs : List PreparationTreeKind) :
    Equiv.Perm (OriginalRosterAfterFourCCZWords v d jobs) :=
  (Equiv.piCongrRight fun j : FourJobs jobs => Equiv.piCongrRight fun _ => originalFourRootDecoration v jobs j).prodCongr
    (Equiv.refl _)

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The original terminal CNOT decoration changes just the retained
Four root coordinates, with the untouched CCZ and outside coordinates
on their existing wires. -/
def originalRosterAfterFourCCZDecoration : Equiv.Perm (Qubits ambient) :=
  let C := R.originalRosterAfterFourCCZBasis
  (C.trans ((originalFourCCZWordDecoration v d jobs).prodCongr (Equiv.refl _))).trans C.symm

private theorem originalRosterAfterFourCCZDecoration_basis (x : Qubits ambient) :
    let C := R.originalRosterAfterFourCCZBasis
    C (R.originalRosterAfterFourCCZDecoration x) =
      (originalFourCCZWordDecoration v d jobs (C x).1,(C x).2) := by
  intro C
  exact C.apply_symm_apply _

private theorem originalRosterAfterFourCCZDecoration_four (x : Qubits ambient) (j : FourJobs jobs) :
    R.originalRosterRootWord j (R.originalRosterAfterFourCCZDecoration x) =
      originalFourRootDecoration v jobs j (R.originalRosterRootWord j x) := by
  let Leaf := FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d (Cuts jobs d) j))
  have hLeaf : Nonempty Leaf := by
    unfold Leaf
    rw [fourOriginalRosterProgress_end,List.take_length]
    exact ⟨(fourOriginalLiveLeaf_done d).symm ()⟩
  let l := Classical.choice hLeaf
  exact congrArg (fun q : OriginalRosterAfterFourCCZWords v d jobs × R.OriginalRosterAfterFourCCZOutside =>
    q.1.1 j l) (R.originalRosterAfterFourCCZDecoration_basis x)

/-- The public physical decoration depends on the shared placement,
so it gives one ciphertext-side permutation across CCZ key fibers. -/
theorem originalRosterAfterFourCCZDecoration_eq_of_wirePlacement {bits' base' sourceRounds' : ℕ}
    {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (Q : FourRosterReplay v d bits' base' ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hPlace : R.originalWirePlacement = Q.originalWirePlacement) :
    R.originalRosterAfterFourCCZDecoration = Q.originalRosterAfterFourCCZDecoration := by
  apply Equiv.ext
  intro x
  let y := R.originalRosterAfterFourCCZDecoration x
  let z := Q.originalRosterAfterFourCCZDecoration x
  let D := originalFourCCZWordDecoration v d jobs
  have hY := R.originalRosterAfterFourCCZDecoration_basis x
  have hZ := Q.originalRosterAfterFourCCZDecoration_basis x
  have hActive : (R.originalRosterAfterFourCCZBasis y).1 = (R.originalRosterAfterFourCCZBasis z).1 := by
    have hLeft : (R.originalRosterAfterFourCCZBasis y).1 = D (R.originalRosterAfterFourCCZBasis x).1 :=
      congrArg Prod.fst hY
    have hRight : (Q.originalRosterAfterFourCCZBasis z).1 = D (Q.originalRosterAfterFourCCZBasis x).1 :=
      congrArg Prod.fst hZ
    exact hLeft.trans ((congrArg D (R.originalRosterAfterFourCCZWords_eq_of_wirePlacement Q hPlace x)).trans
      (hRight.symm.trans (R.originalRosterAfterFourCCZWords_eq_of_wirePlacement Q hPlace z).symm))
  apply R.originalRosterAfterFourCCZBasis.injective
  refine Prod.ext hActive ?_
  funext w
  let wire := w.val.val
  have hNotR := R.originalRosterAfterFourCCZOutside_disjoint w
  have hNotQ : wire ∉ forestSelectedWires Q.originalWirePlacement isPreparedLeaf := by
    rw [← hPlace]
    exact hNotR
  let w' := Q.originalRosterAfterFourCCZOutsideIndex wire hNotQ
  have hY' := congrArg (fun q : OriginalRosterAfterFourCCZWords v d jobs × R.OriginalRosterAfterFourCCZOutside =>
    q.2 w) hY
  have hZ' := congrArg (fun q : OriginalRosterAfterFourCCZWords v d jobs × Q.OriginalRosterAfterFourCCZOutside =>
    q.2 w') hZ
  change (R.originalRosterAfterFourCCZBasis y).2 w = (R.originalRosterAfterFourCCZBasis x).2 w at hY'
  change (Q.originalRosterAfterFourCCZBasis z).2 w' = (Q.originalRosterAfterFourCCZBasis x).2 w' at hZ'
  rw [R.originalRosterAfterFourCCZBasis_outside,R.originalRosterAfterFourCCZBasis_outside] at hY'
  rw [Q.originalRosterAfterFourCCZBasis_outside,Q.originalRosterAfterFourCCZBasis_outside,
    Q.originalRosterAfterFourCCZOutsideIndex_val] at hZ'
  rw [R.originalRosterAfterFourCCZBasis_outside,R.originalRosterAfterFourCCZBasis_outside]
  exact hY'.trans hZ'.symm

/-- The joint prepared input supplies exactly the original decorated
Four rows and the same unopened CCZ rows. -/
def originalRosterAfterFourCCZDecoratedCipher (columns : Columns v d jobs) : QState ambient :=
  fun x =>
    (if (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) then 1 else 0) *
      ((∏ j : FourJobs jobs,
        R.preparedLeaf (originalRosterJobIndex jobs j) (originalRosterRootLeaf d j) (R.originalRosterRootWord j x)) *
        forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz) columns x)

theorem originalRosterAfterFourCCZCipher_decorate (columns : Columns v d jobs) :
    R.originalRosterAfterFourCCZCipher columns ∘ R.originalRosterAfterFourCCZDecoration =
      R.originalRosterAfterFourCCZDecoratedCipher columns := by
  funext x
  let y := R.originalRosterAfterFourCCZDecoration x
  have hChart := R.originalRosterAfterFourCCZDecoration_basis x
  have hOutside : (R.originalRosterAfterFourCCZBasis y).2 = (R.originalRosterAfterFourCCZBasis x).2 := by
    have h := congrArg (fun z : OriginalRosterAfterFourCCZWords v d jobs × R.OriginalRosterAfterFourCCZOutside => z.2) hChart
    exact h
  have hCCZ : (R.originalRosterAfterFourCCZBasis y).1.2 = (R.originalRosterAfterFourCCZBasis x).1.2 :=
    congrArg (fun z => z.1.2) hChart
  have hLeaves :
      forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz) columns y =
        forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz) columns x := by
    rw [← mul_one (forestSelectedProduct _ _ columns y), ← mul_one (forestSelectedProduct _ _ columns x)]
    rw [← R.originalRosterAfterFourCCZComplement columns (fun _ : Unit => 1) y (),
      ← R.originalRosterAfterFourCCZComplement columns (fun _ : Unit => 1) x (),hCCZ]
  change R.originalRosterAfterFourCCZCipher columns y = _
  unfold originalRosterAfterFourCCZCipher originalRosterAfterFourCCZDecoratedCipher
  rw [hOutside,hLeaves]
  let blank : ℂ := if (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) then 1 else 0
  let ccz := forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz) columns x
  apply congrArg (fun r : ℂ => blank * (r * ccz))
  apply Finset.prod_congr rfl
  intro j _
  rw [R.originalRosterAfterFourCCZDecoration_four x j,R.originalRosterPreparedLeaf_kept j]
  rw [originalFourRootDecoration]
  split <;> rfl

/-- Absorb the public preparation permutation into any preceding
ciphertext operator. The resulting physical input uses the original
decorated Four rows and the same unopened CCZ leaves. -/
theorem originalRosterAfterFourCCZDecoratedOuter_mulVec {O : Type*}
    (columns : Columns v d jobs) (K : Matrix O (Qubits ambient) ℂ) :
    K.submatrix id R.originalRosterAfterFourCCZDecoration *ᵥ R.originalRosterAfterFourCCZDecoratedCipher columns =
      K *ᵥ R.originalRosterAfterFourCCZCipher columns := by
  rw [← R.originalRosterAfterFourCCZCipher_decorate]
  funext o
  simp only [Matrix.mulVec_apply,Matrix.submatrix_apply,dotProduct,Matrix.row,id_eq,Function.comp_apply]
  exact Equiv.sum_comp R.originalRosterAfterFourCCZDecoration
    (fun x => K o x * R.originalRosterAfterFourCCZCipher columns x)

/-- The physical joint uniform reference remains the same through the
public Four decoration. This preserves the CCZ budget before its first
original injection. -/
theorem originalRosterAfterFourCCZDecoration_refMass {O : Type*} [Fintype O]
    (K : Matrix O (Qubits ambient) ℂ) :
    let L := R.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
    refMass Ω (K.submatrix id R.originalRosterAfterFourCCZDecoration) = refMass Ω K := by
  intro L Ω
  let C := R.originalRosterAfterFourCCZBasis
  let D := R.originalRosterAfterFourCCZDecoration
  let E := originalFourCCZWordDecoration v d jobs
  let U := nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs)
  let blank (z : R.OriginalRosterAfterFourCCZOutside) : ℂ := if z = (fun _ => false) then 1 else 0
  have hUniform : Ω = (U ⊗ₖ amplitudeDensity blank).submatrix C C :=
    targetPlacedReference_uniformDensity (fun x => (C x).1) (fun x => (C x).2) blank
  have hChart (x : Qubits ambient) : C (D x) = (E (C x).1,(C x).2) :=
    R.originalRosterAfterFourCCZDecoration_basis x
  have hInv : Ω.submatrix D D = Ω := by
    rw [hUniform]
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,hChart,
      U,nativePacketUniformReference,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,E.injective.eq_iff]
  have hUndo := congrArg (fun M : Matrix (Qubits ambient) (Qubits ambient) ℂ => M.submatrix D.symm D.symm) hInv
  have hId : D ∘ D.symm = id := funext D.apply_symm_apply
  rw [Matrix.submatrix_submatrix,hId,Matrix.submatrix_id_id] at hUndo
  exact (refMass_reindex_columns K Ω D).trans (congrArg (fun M => refMass M K) hUndo.symm)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
