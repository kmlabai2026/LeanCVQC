import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphContiguousBank
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPositiveCell
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphMasterFiber

set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolPreparationJobs protocolRosterPlansFromTape originalRankedPreparationPlans protocolScale

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Depth (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (Depth lam C)
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i

abbrev OriginalRankedGraphCoins (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

/-- The actual original graph plans decoded from the full exact
roster, keeping the ambient prefix at the original cut. -/
def originalRankedGraphPlansFromExactCoins (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (x : OriginalRankedGraphCoins lam C) : List MBQCCopyPlan :=
  protocolRosterPlansFromTape lam C earlier.length (earlier++List.ofFn (encodePreparationCoins
    (protocolPreparationCoinSlots lam C) (protocolCoinPrecision (protocolScale lam C.encode.length)) x.1 x.2))

/-- The same original high flag is available on the master path of
all private realizations of the literal ranked roster. -/
def originalRankedGraphMasterHigh {P : Prover} {S : Type*} [Fintype S] [DecidableEq S]
    {cap start K : ℕ} {p : List MBQCCopyPlan} (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) (marks : Finset (Fin K)) (cutoff : ℕ)
    (f : master.LiteralPhysicalPath) : Bool :=
  originalGraphContiguousBankHigh p (((protocolPreparationJobs lam C).take j.val).map fun k => k.copies (Depth lam C)).sum
    (Copies lam C j) marks (master.onPath f.1 f.2.1 master.terminal).pauli cutoff

/-- Bound the original per-job high event after reindexing the two
private fields of its actual complete roster. The arithmetic and
reference charge remain on the physical master chart. -/
theorem originalRankedGraphActualHigh_fiber {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {K : ℕ}
    (front prior Vfy : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (earlier : Str) (cap start : ℕ)
    {p : List MBQCCopyPlan} (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ)
    (cutoff : ℕ) (weight : ℝ) (hWeight : 0 ≤ weight)
    (cell : ∀ x : OriginalRankedGraphCoins lam C,
      OriginalRankedGraphPositiveCell master A O (originalRankedGraphPlansFromExactCoins lam C earlier x))
    (hCell : ∀ x, (cell x).Valid front prior Vfy lam C decode marks η u)
    (j : Jobs lam C) (bg : OriginalRankedJobBackground lam C j) :
    acceptedL1 (∑ f : master.LiteralPhysicalPath, ((Copies lam C j).factorial : ℂ)⁻¹ •
      ∑ k : Equiv.Perm (Fin (Copies lam C j)), ((2 : ℂ)^(Copies lam C j))⁻¹ • ∑ c : Qubits (Copies lam C j),
        if originalRankedGraphMasterHigh master lam C j marks cutoff f then
          (weight : ℂ) • (cell ((originalRankedJobFiber lam C j).symm (bg,k,c))).output aux f else 0) ≤
      weight * ((3/4 : ℝ)^(cutoff+1) * refMass (liveReference (Live p) (amplitudeDensity (aux *ᵥ η))) u.cipher) := by
  let jobs := protocolPreparationJobs lam C
  let m := Copies lam C j
  let d := Depth lam C
  let v := TargetOriginalCodeLevel lam C
  let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
  let π := bg.2.2.1
  let x (k : Equiv.Perm (Fin m)) (c : Qubits m) := (originalRankedJobFiber lam C j).symm (bg,k,c)
  let k₀ : Equiv.Perm (Fin m) := Equiv.refl _
  let c₀ : Qubits m := fun _ => false
  let tape := earlier++List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C) bits (x k₀ c₀).1 (x k₀ c₀).2)
  let t := protocolPreparationRunTapes lam C earlier.length tape
  let before := preparationRosterPlans v d bits π (jobs.take j.val) (t.take j.val)
  let after := preparationRosterPlans v d bits π (jobs.drop (j.val+1)) (t.drop (j.val+1))
  let plan := originalRankedPreparationPlans jobs[j] v d bits π before after (bg.2.1 j)
  obtain ⟨hBefore,hIsolated⟩ := originalRankedGraphLiteralFiberPlans lam C earlier j bg k₀ c₀
  have hPlan (k : Equiv.Perm (Fin m)) (c : Qubits m) :
      originalRankedGraphPlansFromExactCoins lam C earlier (x k c) = plan k c := (hIsolated k c).2
  let row (k : Equiv.Perm (Fin m)) (c : Qubits m) := (cell (x k c)).replan (hPlan k c)
  have hValid (k : Equiv.Perm (Fin m)) (c : Qubits m) := (hCell (x k c)).replan (hPlan k c)
  let hBase := (row k₀ c₀).geometry
  let geo (k : Equiv.Perm (Fin m)) (c : Qubits m) :=
    originalRankedPreparationPlans_geometry jobs[j] v d bits π before after (bg.2.1 j) k₀ k c₀ c
  let active (k : Equiv.Perm (Fin m)) (c : Qubits m) : Prop := (row k c).active = true
  have hObserve (f : master.LiteralPhysicalPath) (k : Equiv.Perm (Fin m)) (c : Qubits m) (ha : active k c) :=
    (hValid k c).observer f ha
  have hCipher (k : Equiv.Perm (Fin m)) (c : Qubits m) (ha : active k c) := (hValid k c).cipher ha
  have hCharge (k : Equiv.Perm (Fin m)) (c : Qubits m) (ha : active k c) := (hValid k c).charge ha
  have hBound := originalRankedGraphPhysicalHigh_masterFiber front prior Vfy P lam C decode cap start master u
    jobs[j] v d bits π before after (bg.2.1 j) k₀ c₀ marks η hη aux cutoff weight hWeight hBase
    (fun k c => (row k c).side) (fun k c => (row k c).selected) (fun k c => (row k c).columns) active
    (fun f k c => (row k c).observe f) hObserve hCipher hCharge
    (fun k c => (hValid k c).clear) (fun k c => (hValid k c).untouched)
  let address := originalRankedPreparationCopy jobs[j] v d bits π before after (bg.2.1 j) k₀ c₀
  let support (f : master.LiteralPhysicalPath) := originalRankedPreparationDetectedSupport (plan k₀ c₀) address marks
    ((master.onPath f.1 f.2.1 master.terminal).transport hBase).pauli
  have hEvent (f : master.LiteralPhysicalPath) :
      originalRankedGraphMasterHigh master lam C j marks cutoff f = decide (cutoff+1 ≤ (support f).card) := by
    let first := ((jobs.take j.val).map fun k => k.copies d).sum
    have hAddr (i : Fin m) : (address i).val = first+i.val := congrArg (·+i.val) hBefore
    let startRecord := master.onPath f.1 f.2.1 master.terminal
    have h₁ := originalGraphContiguousBankHigh_geometry (p := p) (q := plan k₀ c₀) hBase first m marks startRecord.pauli cutoff
    have h₂ := originalGraphContiguousBankHigh_ranked first address hAddr marks (startRecord.transport hBase).pauli cutoff
    exact h₁.trans h₂
  have hRow (f : master.LiteralPhysicalPath) (k : Equiv.Perm (Fin m)) (c : Qubits m) :
      (cell (x k c)).output aux f = @ite _ (active k c) (Classical.propDecidable _)
        (originalRankedGraphPhysicalDiagonal master (hBase.trans (geo k c))
          (row k c).columns (row k c).side (row k c).selected aux ((row k c).observe f) f) 0 := by
    rw [← (cell (x k c)).replan_output (hPlan k c) aux f]
    change (row k c).output aux f = _
    unfold OriginalRankedGraphPositiveCell.output
    by_cases h : active k c
    · simp only [if_pos h,if_pos (show (row k c).active = true from h)]
    · simp only [if_neg h,if_neg (show (row k c).active ≠ true from h)]
  change acceptedL1 (∑ f : master.LiteralPhysicalPath, (m.factorial : ℂ)⁻¹ •
    ∑ k : Equiv.Perm (Fin m), ((2 : ℂ)^m)⁻¹ • ∑ c : Qubits m,
      if originalRankedGraphMasterHigh master lam C j marks cutoff f then (weight : ℂ) • (cell (x k c)).output aux f else 0) ≤ _
  simp only [hEvent,decide_eq_true_eq,hRow]
  exact hBound

end

end QSampVerif.HNTest.NativeMeasurement
