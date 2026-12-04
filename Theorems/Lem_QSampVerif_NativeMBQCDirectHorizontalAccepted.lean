import Theorems.Lem_QSampVerif_NativeMBQCDirectHorizontal
import Theorems.Lem_QSampVerif_NativeMBQCActualHorizontal
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPath

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- The factored real or trap measurement sends the actual raw reply to
the same continuation, with the measured Pauli label kept private. -/
def factoredHorizontalDirectAcceptedCross {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key)
    (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    O → ℂ :=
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
  ∑ a : Qubits s.outW.length, ∑ q : W × W,
    nativeAcceptedOutput P (next key) (output key) start rounds (history ++ [(msg,List.ofFn a)])
      ((nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (K * V) a q * S) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (L * V) a q * S)ᴴ)

private theorem reindexedHorizontalDirectAcceptedCross {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key)
    (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    (Fintype.card (W × W) : ℂ)⁻¹ •
      (∑ p : W × W, ∑ d : W, originalHorizontalAcceptedCross P s cap mode
        (mbqcOriginalHorizontalOpening mode δ key p d) K L rest ψ φ history start rounds next output) =
      factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history start rounds next output := by
  let chart := nativeMBQCMeasuredChart R
  let msg := List.ofFn (phaseBits δ)
  let pass (d : W) : Bool := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
  let accept (a : Qubits s.outW.length) := nativeAcceptedOutput P (next key) (output key) start rounds
    (history ++ [(msg,List.ofFn a)])
  let original (M : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length) (p : W × W) (d : W) :=
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
    (if nativeMBQCClippedFirst cap a = o.raw then answerOperator s msg a * M else 0) * old
  let term (a : Qubits s.outW.length) (p : W × W) (d : W) :=
    accept a (Matrix.vecMulVec (original K a p d *ᵥ ψ) (star (original L a p d *ᵥ φ)))
  have hOriginal (p : W × W) (d : W) :
      originalHorizontalAcceptedCross P s cap mode (mbqcOriginalHorizontalOpening mode δ key p d)
        K L rest ψ φ history start rounds next output =
        if pass d then ∑ a, term a p d else 0 := by
    have h := mbqcOriginalHorizontalOpening_data mode δ key p d
    unfold originalHorizontalAcceptedCross
    dsimp only
    rw [h.1,h.2.2.2]
    rfl
  have hSwap (p : W × W) (d : W) : (if pass d then ∑ a, term a p d else 0) =
      ∑ a, if pass d then term a p d else 0 := by
    cases pass d <;> simp
  simp_rw [hOriginal,hSwap]
  have hReorder :
      (∑ p : W × W, ∑ d : W, ∑ a : Qubits s.outW.length, if pass d then term a p d else 0) =
        ∑ a : Qubits s.outW.length, ∑ p : W × W, ∑ d : W, if pass d then term a p d else 0 := by
    calc
      _ = ∑ p : W × W, ∑ a : Qubits s.outW.length, ∑ d : W, if pass d then term a p d else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hReorder, Finset.smul_sum]
  unfold factoredHorizontalDirectAcceptedCross
  dsimp only
  apply Finset.sum_congr rfl
  intro a _
  let I (M : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (p : W × W) (d : W) :=
    nativeMBQCOriginalDirectHorizontalBranch s cap M a mode δ key p d rest
  have hBranch (M : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (p : W × W) (d : W) :
      original M a p d = I M p d := by
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
    have hRaw : ((fun _ : Fin 1 => (o.raw.toNat : ZMod 2)) = nativeMBQCDirectClippedWord cap a) ↔
        nativeMBQCClippedFirst cap a = o.raw := by
      unfold nativeMBQCDirectClippedWord
      exact ⟨fun h => (by decide : ∀ x y : Bool, (x.toNat : ZMod 2) = y.toNat → y = x) _ _ (congrFun h 0),
        fun h => by rw [h]⟩
    have hSelect : (nativeMBQCDirectRound s cap msg M a).submatrix
        (fun y => ((fun _ => (o.raw.toNat : ZMod 2)),y)) id =
        if nativeMBQCClippedFirst cap a = o.raw then answerOperator s msg a * M else 0 := by
      ext i j
      simp only [Matrix.submatrix_apply,id_eq,nativeMBQCDirectRound_apply,hRaw]
      split <;> rfl
    change _ * old = ((nativeMBQCDirectRound s cap msg M a) * old).submatrix _ id
    rw [Matrix.submatrix_mul _ old _ id id Function.bijective_id,Matrix.submatrix_id_id,hSelect]
  have h := nativeMBQCOriginalDirectHorizontal_twirl s cap K L a mode δ key rest ψ φ pass
  dsimp only at h
  have hA := congrArg (accept a) h
  simp only [map_smul,map_sum,Finset.sum_filter,apply_ite,map_zero] at hA
  simp only [term,hBranch]
  exact hA

/-- Averaging all original X/T pads and the verifier's mask gives the
uniform public-angle and updated-key average of the exact factored
accepted cross term. The raw reply itself is summed as part of its
physical instrument. -/
theorem nativeMBQCWholeDirectHorizontal_accepted {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let f o := originalHorizontalAcceptedCross P s cap mode o K L rest ψ φ history start rounds next output
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool, ∑ raw : Bool, f ⟨left,right,mask,raw⟩) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history start rounds next output := by
  intro f
  rw [mbqcOriginalHorizontalOpening_sum]
  have h δ key := reindexedHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ
    history start rounds next output
  simp_rw [← h, ← Finset.smul_sum,smul_smul]
  congr 1
  have hCard : Fintype.card (W × W) = 4 := by decide
  rw [hCard]
  norm_num
private theorem nativeMBQCWholeDirectHorizontal_accepted_of_rawCore {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O)
    (hRaw : ∀ (send : Transcript → Str) (finish : Transcript → Option O)
      (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O),
      let msg := send history
      nativeAcceptedOutput P send finish start (rounds+1) history ρ o =
        ∑ a : Qubits s.outW.length, let A := answerOperator s msg a
          nativeAcceptedOutput P send finish (start+1) rounds (history++[(msg,List.ofFn a)]) (A*ρ*Aᴴ) o) :
    let chart := nativeMBQCMeasuredChart R
    let old (left right : Key) := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ (left right : Key) := Matrix.vecMulVec ((K * old left right) *ᵥ ψ)
      (star ((L * old left right) *ᵥ φ))
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history (start+1) rounds next output := by
  intro chart old ρ
  calc
    _ = (512 : ℂ)⁻¹ • ∑ left : Key, ∑ right : Key, ∑ mask : Bool, ∑ raw : Bool,
        originalHorizontalAcceptedCross P s cap mode ⟨left,right,mask,raw⟩ K L rest ψ φ
          history (start+1) rounds next output := by
      apply congrArg ((512 : ℂ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro left _
      apply Finset.sum_congr rfl
      intro right _
      apply Finset.sum_congr rfl
      intro mask _
      exact (nativeMBQCOriginalHorizontal_accepted_of_rawCore P s cap mode left right mask K L rest ψ φ
        history start rounds next output hRaw).symm
    _ = _ := nativeMBQCWholeDirectHorizontal_accepted P s cap mode K L rest ψ φ history (start+1) rounds next output

/-- The original native execution averaged over the actual old pad keys
and verifier mask equals its factored public-command, updated-key, and
measured-Pauli history at this edge. -/
theorem nativeMBQCWholeDirectHorizontal_accepted_actual {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ) (hStep : P.steps[start]? = some s)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let chart := nativeMBQCMeasuredChart R
    let old (left right : Key) := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ (left right : Key) := Matrix.vecMulVec ((K * old left right) *ᵥ ψ)
      (star ((L * old left right) *ᵥ φ))
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history (start+1) rounds next output :=
  nativeMBQCWholeDirectHorizontal_accepted_of_rawCore P s cap mode K L rest ψ φ history start rounds next output
    (fun send finish ρ o => nativeAcceptedOutput_measuredRawCore P send finish start rounds history s hStep ρ o)

/-- The original arbitrary prover may omit a physical round. Its unique
empty reply still gives the exact public-command and updated-key average. -/
theorem nativeMBQCWholeDirectHorizontal_accepted_originalProverStep {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (cap : ℕ)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let s := nativePacketProverStep P start
    let chart := nativeMBQCMeasuredChart R
    let old (left right : Key) := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ (left right : Key) := Matrix.vecMulVec ((K * old left right) *ᵥ ψ)
      (star ((L * old left right) *ᵥ φ))
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history (start+1) rounds next output :=
  nativeMBQCWholeDirectHorizontal_accepted_of_rawCore P (nativePacketProverStep P start) cap mode K L rest ψ φ
    history start rounds next output (nativeMBQCOriginalRawCore P start rounds history)

end

end QSampVerif.NativeFixedTranscript
