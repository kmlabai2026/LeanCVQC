import Theorems.Lem_QSampVerif_MBQCTrapPauliChronology
import Theorems.Lem_QSampVerif_MBQCRealPauliChronology
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private def measuredPauliWord {n : ℕ} (w : Fin n) (flip sign : Bool) : List (Instr n) :=
  (if sign then [.s w,.s w] else []) ++ (if flip then [.x w] else [])

/-- The private decoded outcome can be kept as a coherent wire while its
prescribed real-copy X feedback is applied to the successor. A trap copy
has no such feedback. The gates all act inside the same raw copy. -/
def mbqcLocalHorizontalWord {n : ℕ} (L : MBQCHorizontalPorts n) (mode : MBQCHorizontalMode) (flip sign : Bool) : List (Instr n) :=
  controlledZ L.left L.right L.leftRight ++ List.replicate mode.angle.val (.t L.left) ++
    [.h L.left] ++ measuredPauliWord L.left flip sign ++
    (match mode with | .real _ => [.cnot L.left L.right L.leftRight] | .trap _ => [])

private theorem apply1_comp_copy {n : ℕ} (M N : Matrix Bool Bool ℂ) (w : Fin n) (u : QState n) :
    apply1 M w (apply1 N w u) = apply1 (M * N) w u := by
  funext x
  simp only [apply1,Function.update_self,Function.update_idem,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

private theorem sMat_sq_z : sMat * sMat = pauliZ := by
  ext i j
  cases i <;> cases j <;> simp [sMat, pauliZ, Matrix.mul_apply,Complex.I_mul_I]

private theorem run_measuredPauliWord {n : ℕ} (w : Fin n) (flip sign : Bool) (u : QState n) :
    runLayer (measuredPauliWord w flip sign) u = apply1 (TrapCopy.measuredTrapPauli flip sign) w u := by
  have hX : xMat = pauliX := by ext i j; cases i <;> cases j <;> rfl
  have h1 : apply1 1 w u = u := by funext x; simp [apply1, Matrix.one_apply]
  cases flip <;> cases sign <;>
    simp only [measuredPauliWord,runLayer,List.foldl_append,List.foldl_nil,List.foldl_cons,
      Instr.apply,TrapCopy.measuredTrapPauli,Bool.toNat_false,Bool.toNat_true,if_true,if_false,Bool.false_eq_true,
      pow_zero,pow_one,Matrix.one_mul,Matrix.mul_one,apply1_comp_copy,hX,h1,sMat_sq_z]

/-- The gate word acts as the exact CZ, intended basis change, measured
Pauli and decoded-result feedback for the local factor. The coefficient
of each decoded record is left as an amplitude. -/
theorem mbqcLocalHorizontalWord_run {n : ℕ} (L : MBQCHorizontalPorts n) (mode : MBQCHorizontalMode)
    (flip sign : Bool) (u : QState n) :
    let z := runLayer (controlledZ L.left L.right L.leftRight) u
    let v := apply1 (TrapCopy.measuredTrapPauli flip sign * (hadamard * gateT ^ mode.angle.val)) L.left z
    runLayer (mbqcLocalHorizontalWord L mode flip sign) u =
      match mode with | .real _ => (Instr.cnot L.left L.right L.leftRight).apply v | .trap _ => v := by
  intro z v
  have hT : tMat = gateT := by ext i j; cases i <;> cases j <;> simp [tMat,gateT]
  have hH : hMat = hadamard := by ext i j; cases i <;> cases j <;> simp [hMat,hadamard,Complex.ofReal_inv]
  have hRep := repeatedOneWire (.t L.left) gateT L.left
    (by funext ψ; simp only [Instr.apply,hT]) mode.angle.val z
  have hPauli := run_measuredPauliWord L.left flip sign
  simp only [mbqcLocalHorizontalWord,runLayer,List.foldl_append]
  change runLayer (match mode with | .real _ => [.cnot L.left L.right L.leftRight] | .trap _ => [])
    (runLayer (measuredPauliWord L.left flip sign) (Instr.apply (.h L.left)
      (runLayer (List.replicate mode.angle.val (.t L.left)) z))) = _
  rw [hRep,hPauli]
  simp only [Instr.apply,hH,apply1_comp_copy]
  cases mode <;> rfl

/-- The complete local circuit uses the actual brickwork edge order and
retains each consumed measured vertex in its own private record wire. -/
def mbqcLocalPlainCircuit {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (choice : MBQCCopyChoice)
    (flip sign : ℕ → ℕ → Bool) : Layered n :=
  (brickworkEdges rows cols).map fun edge =>
    match edge with
    | .vertical r c =>
      if h : (BrickworkEdge.vertical r c).inGrid rows cols then (L.edgeStep (.vertical r c) h).circ.flatten else []
    | .horizontal r c =>
      if h : (BrickworkEdge.horizontal r c).inGrid rows cols then
        let P := L.horizontalPorts ⟨r,h.1⟩ ⟨c,h.2.1⟩ ⟨c+1,h.2.2.2⟩ (fun he => by
          have he' := congrArg Fin.val he
          change c = c+1 at he'
          omega)
        mbqcLocalHorizontalWord P (choice.mode r c) (flip r c) (sign r c)
      else []

/-- An arbitrary faulty plaintext copy, including any entanglement among
its input vertices and existing local records, stays subnormalized after
its full fixed-Pauli circuit, bounded Fourier multiplier and trap checks. -/
theorem bornWeight_mbqcLocalRecorded_le {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (choice : MBQCCopyChoice)
    (flip sign : ℕ → ℕ → Bool) (u : QState n) (keep : Qubits n → Bool) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    let v := runLayered (mbqcLocalPlainCircuit L choice flip sign) u
    bornWeight (fun x => if keep x then c*v x else 0) ≤ bornWeight u := by
  intro v
  have hNorm : bornWeight v = bornWeight u := runLayered_preserves_born_weight _ _
  rw [← hNorm]
  unfold bornWeight
  apply Finset.sum_le_sum
  intro x _
  cases h : keep x
  · simp [h]
  · simp only [h,if_true,norm_mul,mul_pow]
    apply mul_le_of_le_one_left (by positivity)
    nlinarith [norm_nonneg c]

/-- A normalized private-record chart keeps the exact same local norm.
The Fourier multipliers and trap selection remain unnormalized, as
required for coherent cross terms. -/
theorem norm_mbqcLocalRecorded_le {rows cols n : ℕ} {D : Type*} [Fintype D]
    (L : MBQCQuantumGrid rows cols n) (choice : MBQCCopyChoice) (flip sign : ℕ → ℕ → Bool)
    (u : QState n) (hu : bornWeight u ≤ 1) (keep : Qubits n → Bool) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (chart : D ≃ Qubits n) :
    let v := runLayered (mbqcLocalPlainCircuit L choice flip sign) u
    ‖WithLp.toLp 2 (fun i : D => if keep (chart i) then c*v (chart i) else 0)‖ ≤ 1 := by
  intro v
  rw [EuclideanSpace.norm_eq]
  let branch (x : Qubits n) := if keep x then c*v x else 0
  change Real.sqrt (∑ i : D, ‖branch (chart i)‖ ^ 2) ≤ 1
  rw [chart.sum_comp (fun x => ‖branch x‖ ^ 2),← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  exact (bornWeight_mbqcLocalRecorded_le L choice flip sign u keep c hc).trans hu

end

end QSampVerif
