import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalTwirl

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord HNTest.NativeMeasurement
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- The exact first bit consumed by the verifier after its reply cap. -/
def nativeMBQCClippedFirst {m : ℕ} (cap : ℕ) (a : Qubits m) : Bool :=
  ((List.ofFn a).take cap).getD 0 false

private theorem clippedRow_select_raw {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (W × C) ℂ) (a : Qubits s.outW.length) (b : Bool) :
    (nativeMBQCCarriedRound s cap msg physical K a).submatrix (fun y => ((fun _ => (b.toNat : ZMod 2)),y)) id =
      (if nativeMBQCClippedFirst cap a = b then answerOperator s msg a * K else 0) := by
  ext y x
  simp only [Matrix.submatrix_apply,id_eq,nativeMBQCCarriedRound_apply]
  let report (j : Fin s.outW.length) := y (s.outW.get j)
  have hBit : ∀ u v : Bool, ((u.toNat : ZMod 2) = (v.toNat : ZMod 2)) ↔ u = v := by decide
  have hSupport : nativeMBQCReportCopy s cap y = ((fun _ => (b.toNat : ZMod 2)),y,a) ↔
      nativeMBQCClippedFirst cap a = b ∧ report = a := by
    change ((fun _ : Fin 1 => ((nativeMBQCClippedFirst cap report).toNat : ZMod 2)),y,report) =
      ((fun _ => (b.toNat : ZMod 2)),y,a) ↔ _
    constructor
    · intro h
      have hr : report = a := congrArg (fun p => p.2.2) h
      refine ⟨?_,hr⟩
      have h := congrFun (congrArg Prod.fst h) 0
      simpa only [hBit,hr] using h
    · rintro ⟨hb,hr⟩
      simp only [hr,hb]
  by_cases hr : (fun j : Fin s.outW.length => y s.outW[j.val]) = a <;>
    by_cases hb : nativeMBQCClippedFirst cap a = b <;>
    simp [hSupport,report,hr,hb,answerOperator,reportRows,Matrix.mul_apply]

/-- The actual horizontal raw operator uses the full prover reply, and
only its clipped first bit is compared with the reindexed mask and
decoded outcome. This equality keeps repeated and empty reports. -/
theorem nativeMBQCOriginalHorizontal_eq_rawOperator {n : ℕ} {A R : Type*} [Fintype A] [Fintype R]
    (s : RoundStep n) (cap : ℕ) (physical : W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : W × W) (d : W) (rest : Matrix R R ℂ) :
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    let chart := nativeMBQCMeasuredChart R
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
    nativeMBQCOriginalHorizontalBranch s cap physical K a mode δ key p d rest =
      (if nativeMBQCClippedFirst cap a = o.raw then answerOperator s (List.ofFn (phaseBits δ)) a * K else 0) * old := by
  intro o chart old
  unfold nativeMBQCOriginalHorizontalBranch
  dsimp only
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id,clippedRow_select_raw]

/-- Raw averaging through the measured Pauli twirl may be followed by
any native continuation chosen from the actual public reply and updated
private key. The original pad average and the reindexed density give the
same accepted cross contribution for each output. -/
theorem nativeMBQCOriginalHorizontal_accepted {O A R : Type*} [DecidableEq O] [Fintype A]
    [Fintype R] [DecidableEq R] (P : Prover) (s : RoundStep P.n) (cap : ℕ) (physical : W × A ≃ Qubits P.n)
    (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (mode : MBQCHorizontalMode)
    (δ : ZMod 8) (key : Key) (rest : Matrix R R ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Transcript → Str) (output : Transcript → Option O) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let msg := List.ofFn (phaseBits δ)
    let S := padXT key.1 key.2 ⊗ₖ rest
    let pass (d : W) : Bool := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
    let localPart (F : W × (Bool × R) → ℂ) (q : W × W) :=
      let input := U *ᵥ F
      decodedCopyVector pass (match mode with
        | .real _ => teleportCopyBranch q input
        | .trap _ => TrapCopy.trapDecodedPauliBranch q input)
    let original (M : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length) (p : W × W) (d : W) :=
      let o := mbqcOriginalHorizontalOpening mode δ key p d
      let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
      (if nativeMBQCClippedFirst cap a = o.raw then answerOperator s msg a * M else 0) * old
    let accept (a : Qubits s.outW.length) := nativeAcceptedOutput P next output start rounds
      (history ++ [(msg,List.ofFn a)])
    (∑ a : Qubits s.outW.length, accept a ((Fintype.card (W × W) : ℂ)⁻¹ •
      (∑ p : W × W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
        Matrix.vecMulVec (original K a p d *ᵥ ψ) (star (original L a p d *ᵥ φ))))) =
    ∑ a : Qubits s.outW.length, ∑ q : W × W,
      accept a ((nativeMBQCPauliRawBranch s cap msg physical (K * V) q a * S) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativeMBQCPauliRawBranch s cap msg physical (L * V) q a * S)ᴴ) := by
  intro chart V U msg S pass localPart original accept
  apply Finset.sum_congr rfl
  intro a _
  rw [← map_sum]
  have h (M : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (p : W × W) (d : W) :
      original M a p d = nativeMBQCOriginalHorizontalBranch s cap physical M a mode δ key p d rest :=
    (nativeMBQCOriginalHorizontal_eq_rawOperator s cap physical M a mode δ key p d rest).symm
  simp_rw [h]
  exact congrArg (accept a) (nativeMBQCOriginalHorizontal_twirl s cap physical K L a mode δ key rest ψ φ pass)

end

end QSampVerif.NativeFixedTranscript
