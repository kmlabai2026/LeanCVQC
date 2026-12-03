import Theorems.Lem_QSampVerif_MBQCRealMovingRegister
import Theorems.Lem_QSampVerif_MBQCByRowMatrix
import Theorems.Lem_QSampVerif_RSPIdealRoutedComputation
import Theorems.Lem_QSampVerif_MBQCOutputAddresses
import Theorems.Lem_QSampVerif_CompiledRSPRigidity

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Matrix HNTest.NativeMeasurement
open scoped Classical

noncomputable section

namespace MBQCNativeTerminal

variable {rows cols n : ℕ}

def address (L : MBQCQuantumGrid rows cols n) (c : Fin cols) : Fin rows ↪ Fin n :=
  ⟨fun r => L.data (r,c),fun _ _ h => congrArg Prod.fst (L.data.injective h)⟩

def phase (keys : Fin rows → RealCopyWireKey) (r : Fin rows) : ZMod 4 :=
  downgradeCommand (keys r).1 (keys r).2

def packet (keys : Fin rows → RealCopyWireKey) (r : Fin rows) : Str :=
  List.ofFn (MBQCDowngradePorts.correctionBits (phase keys r))

def updateKets (L : MBQCQuantumGrid rows cols n) (c : Fin cols)
    (keys : Fin rows → RealCopyWireKey) (ket : Fin n → Bool → ℂ) (r : Fin rows) : Fin n → Bool → ℂ :=
  TrapCopy.loadKets (L.downgradePorts r c).step.inW (packet keys r) ket

def response (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ψ : QState n) (r : Fin rows) : QState n :=
  let s := (L.downgradePorts r c).step
  runLayered s.circ (loadX s.inW (padEnc (packet keys r)) ψ)

private theorem ready_update (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ket : Fin n → Bool → ℂ) {i j : Fin rows} (hne : i ≠ j) (hFresh : ∀ k : Fin 7,
      ket (L.work ((i,c),k)) = Pi.single false (1 : ℂ)) :
    ∀ k : Fin 7, updateKets L c keys ket j (L.work ((i,c),k)) = Pi.single false (1 : ℂ) := by
  intro k
  refine (TrapCopy.loadKets_outside _ _ _ ?_).trans (hFresh k)
  change L.work ((i,c),k) ∉ List.ofFn _
  rw [List.mem_ofFn]
  exact fun ⟨v,he⟩ => hne ((congrArg (fun u => u.1.1) (L.work.injective he)).symm)

private theorem response_row (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ket : Fin n → Bool → ℂ) (u : QState rows) (r : Fin rows) (hFresh : ∀ k : Fin 7,
      ket (L.work ((r,c),k)) = Pi.single false (1 : ℂ)) :
    response L c keys (MBQCRegister.state (address L c) u ket) r =
      MBQCRegister.state (address L c) (apply1 (gateT ^ (phase keys r).val) r u) (updateKets L c keys ket r) := by
  let A := address L c
  let s := (L.downgradePorts r c).step
  have hReady (x : Qubits n) (hx : MBQCRegister.state A u ket x ≠ 0) (k : Fin 7) :
      x (L.work ((r,c),k)) = false := by
    refine MBQCRegister.zero_of_basisFactor A u ket x _ ?_ (hFresh k) hx
    rw [MBQCRegister.mem_outside]
    exact fun ⟨j,he⟩ => L.separate _ _ he
  have hOutside (i : Fin rows) : A i ∉ s.inW := by
    change A i ∉ List.ofFn _
    rw [List.mem_ofFn]
    exact fun ⟨j,he⟩ => L.separate _ _ he.symm
  have hNative := L.downgrade_run_full r c (phase keys r) (MBQCRegister.state A u ket) hReady
  change runLayered s.circ (loadX s.inW (padEnc (packet keys r)) (MBQCRegister.state A u ket)) = _
  refine hNative.trans ?_
  change apply1 (gateT ^ (phase keys r).val) (A r) (loadX s.inW (padEnc (packet keys r)) (MBQCRegister.state A u ket)) = _
  rw [MBQCRegister.loadX_state A u ket s.inW (packet keys r) hOutside]
  exact MBQCRegister.apply1_state A r _ u _

private theorem rowSweep_state (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (rs : List (Fin rows)) (hn : rs.Nodup) (ket : Fin n → Bool → ℂ) (u : QState rows)
    (hFresh : ∀ r ∈ rs, ∀ j : Fin 7, ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    rs.foldl (response L c keys) (MBQCRegister.state (address L c) u ket) =
      MBQCRegister.state (address L c) (rs.foldl (fun φ r => apply1 (gateT ^ (phase keys r).val) r φ) u)
        (rs.foldl (updateKets L c keys) ket) := by
  induction rs generalizing ket u with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [response_row L c keys ket u r (hFresh r List.mem_cons_self)]
    exact ih (List.nodup_cons.mp hn).2 _ _ (fun j hj =>
      ready_update L c keys ket (fun he => (List.nodup_cons.mp hn).1 (he ▸ hj))
        (hFresh j (List.mem_cons_of_mem _ hj)))

/-- All literal native downgrade rounds apply the product terminal phase
operation on the final column, with the actual classical workspace bits. -/
theorem run_state (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ket : Fin n → Bool → ℂ) (u : QState rows) (hFresh : ∀ r j,
      ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    (List.finRange rows).foldl (response L c keys) (MBQCRegister.state (address L c) u ket) =
      MBQCRegister.state (address L c) (terminalPhase keys *ᵥ u)
        ((List.finRange rows).foldl (updateKets L c keys) ket) := by
  rw [rowSweep_state L c keys _ (List.nodup_finRange _) ket u (fun r _ j => hFresh r j), allRows_eq_rowTensor]
  rfl

private theorem terminalPauli_bornWeight (keys : Fin rows → RealCopyWireKey) (ψ : QState rows) :
    bornWeight (terminalPauli keys *ᵥ ψ) = bornWeight ψ := by
  have hX : pauliXᴴ * pauliX = 1 := by
    ext i j
    cases i <;> cases j <;> simp [pauliX,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have hZ : pauliZᴴ * pauliZ = 1 := by
    ext i j
    cases i <;> cases j <;> simp [pauliZ,Matrix.mul_apply]
  have hUnit {U W : Matrix Bool Bool ℂ} (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
      (U * W)ᴴ * (U * W) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hW]
  have hPow (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (k : ℕ) : (U ^ k)ᴴ * U ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hUnit ih hU
  let M (i : Fin rows) := pauliX ^ (keys i).1.val * pauliZ ^ (downgradePhase (keys i).1 (keys i).2).val
  have hAdj : (terminalPauli keys)ᴴ = rowTensor (fun i => (M i)ᴴ) := by
    ext x y
    simp only [terminalPauli, rowTensor, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod, M]
  apply bornWeight_isometry
  rw [hAdj, terminalPauli, show (fun i => pauliX ^ (keys i).1.val * pauliZ ^ (downgradePhase (keys i).1 (keys i).2).val) = M from rfl,
    rowTensor_mul]
  have hm (i : Fin rows) : (M i)ᴴ * M i = 1 := hUnit (hPow _ hX _) (hPow _ hZ _)
  simp only [hm, rowTensor_one]

/-- The actual terminal rounds leave the ordered Pauli-encrypted data
dyad, multiplied by the original branch mass. The scalar from the
previous MBQC reports and all transcript work stay in the trace-out. -/
theorem run_outputMarginal (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ket : Fin n → Bool → ℂ) (plain : QState rows) (hNorm : bornWeight plain = 1) (branch : ℂ)
    (hFresh : ∀ r j, ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    let ψ := (List.finRange rows).foldl (response L c keys)
      (MBQCRegister.state (address L c) (branch • (realCopyRowPad keys *ᵥ plain)) ket)
    let result := terminalPauli keys *ᵥ plain
    referenceMarginal (address L c) (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec result (star result) := by
  let e := address L c
  let finalKets := (List.finRange rows).foldl (updateKets L c keys) ket
  let result := terminalPauli keys *ᵥ plain
  let ψ := (List.finRange rows).foldl (response L c keys)
    (MBQCRegister.state e (branch • (realCopyRowPad keys *ᵥ plain)) ket)
  obtain ⟨z,_,h⟩ := terminalPhase_transport keys
  let rest (x : Qubits n) := (branch * z) * ∏ q ∈ MBQCRegister.outside e, finalKets q (x q)
  have hFactor (x : Qubits n) : ψ x = result (x ∘ e) * rest x := by
    unfold ψ
    rw [run_state L c keys ket _ hFresh, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, smul_smul]
    change (branch * z) * result (x ∘ e) * (∏ q ∈ MBQCRegister.outside e, finalKets q (x q)) = _
    unfold rest
    ring
  have hRest (x : Qubits n) (i : Fin rows) (b : Bool) : rest (Function.update x (e i) b) = rest x := by
    unfold rest
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (fun he => (MBQCRegister.mem_outside _ _).mp hq ⟨i,he.symm⟩)]
  exact referenceMarginal_of_product e result rest ψ hFactor hRest ((terminalPauli_bornWeight _ _).trans hNorm)

/-- An output placement whose grid data are the specified consecutive
column-major bank uses the verifier's ordered terminal readout wires. -/
theorem address_eq_outputWire (p : MBQCVerifierCopy) (base : ℕ) (hCols : 0 < p.layout.columns)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n)
    (L : MBQCQuantumGrid p.layout.rows p.layout.columns n)
    (hPlace : ∀ r c, (L.data (r,c)).val = base + p.layout.firstVertex + c.val*p.layout.rows + r.val) :
    address L ⟨p.layout.columns-1,by omega⟩ = mbqcOutputWire base p hCols hFit := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  exact hPlace i _

end MBQCNativeTerminal

end

end QSampVerif
