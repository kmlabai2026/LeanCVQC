import Theorems.Lem_QSampVerif_NativeMBQCWholeHorizontal
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- Decode the one original transcript reply at its actual position before
the rest of the verifier uses the successor key and private trap check. -/
def originalHorizontalResultAt (cap index : ℕ) (mode : MBQCHorizontalMode)
    (left right : Key) (mask : Bool) (tr : Transcript) : Key × Bool :=
  let raw := (tr.getD index ([],[])).2
  let b := (raw.take cap).getD 0 false
  mbqcHorizontalResult mode left right mask b

def originalHorizontalNext (history : Transcript) (cap : ℕ) (mode : MBQCHorizontalMode)
    (left right : Key) (mask : Bool) (next : Key → Transcript → Str) (tr : Transcript) : Str :=
  if tr.length = history.length then List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right mask))
  else next (originalHorizontalResultAt cap history.length mode left right mask tr).1 tr

def originalHorizontalOutput {O : Type*} (index cap : ℕ) (mode : MBQCHorizontalMode)
    (left right : Key) (mask : Bool) (output : Key → Transcript → Option O) (tr : Transcript) : Option O :=
  let result := originalHorizontalResultAt cap index mode left right mask tr
  if result.2 then output result.1 tr else none

private theorem originalHorizontalResultAt_append {m : ℕ} (history tail : Transcript) (msg : Str)
    (a : Qubits m) (cap : ℕ) (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool) :
    originalHorizontalResultAt cap history.length mode left right mask
      ((history ++ [(msg,List.ofFn a)]) ++ tail) =
      mbqcHorizontalResult mode left right mask (nativeMBQCClippedFirst cap a) := by
  unfold originalHorizontalResultAt nativeMBQCClippedFirst
  rw [List.append_assoc,List.getD_append_right _ _ _ _ (le_refl _),Nat.sub_self]
  rfl

private theorem originalHorizontalSuffix {O : Type*} [DecidableEq O]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O)
    (a : Qubits s.outW.length) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let msg := List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right mask))
    let branchHistory := history ++ [(msg,List.ofFn a)]
    let result := mbqcHorizontalResult mode left right mask (nativeMBQCClippedFirst cap a)
    nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
      (originalHorizontalOutput history.length cap mode left right mask output) start rounds branchHistory ρ =
      if result.2 then nativeAcceptedOutput P (next result.1) (output result.1) start rounds branchHistory ρ else 0 := by
  intro msg branchHistory result
  let G := originalHorizontalNext history cap mode left right mask next
  let F := originalHorizontalOutput history.length cap mode left right mask output
  have hReplay (tail : Transcript) :
      originalHorizontalResultAt cap history.length mode left right mask (branchHistory++tail) = result :=
    originalHorizontalResultAt_append history tail msg a cap mode left right mask
  have hSend (tail : Transcript) : G (branchHistory++tail) = next result.1 (branchHistory++tail) := by
    have hLen : (branchHistory++tail).length ≠ history.length := by simp [branchHistory]
    rw [show G (branchHistory++tail) = next
      (originalHorizontalResultAt cap history.length mode left right mask (branchHistory++tail)).1 (branchHistory++tail) by
        simp only [G,originalHorizontalNext,hLen,if_false],hReplay]
  funext o
  cases h : result.2 with
  | false =>
    simp only [Bool.false_eq_true,if_false,Pi.zero_apply]
    change (adaptiveEffect P G (fun tr => decide (F tr = some o)) start rounds branchHistory * ρ).trace = 0
    have hZero := adaptiveEffect_zero_of_terminal_rejection P G (fun tr => decide (F tr = some o)) start rounds branchHistory
      (fun tail _ => by simp [F,originalHorizontalOutput,hReplay,h])
    rw [hZero,Matrix.zero_mul,Matrix.trace_zero]
  | true =>
    simp only [if_true]
    change (adaptiveEffect P G (fun tr => decide (F tr = some o)) start rounds branchHistory * ρ).trace =
      (adaptiveEffect P (next result.1) (fun tr => decide (output result.1 tr = some o)) start rounds branchHistory * ρ).trace
    rw [adaptiveEffect_congr_prefix P G (next result.1) (fun tr => decide (F tr = some o))
      (fun tr => decide (output result.1 tr = some o)) start rounds branchHistory branchHistory
      (fun tail _ => hSend tail) (fun tail _ => by simp [F,originalHorizontalOutput,hReplay,h])]

/-- The unexpanded horizontal cross term runs the actual first native
response and then the verifier's replayed continuation. Summing the
two clipped-bit candidates has exactly the same value as the original
native execution, because each full raw reply selects its only valid
clipped bit. -/
theorem nativeMBQCOriginalHorizontal_accepted_of_rawCore {O R : Type*} [DecidableEq O] [Fintype R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool)
    (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O)
    (hRaw : ∀ (send : Transcript → Str) (finish : Transcript → Option O)
      (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O),
      let msg := send history
      nativeAcceptedOutput P send finish start (rounds+1) history ρ o =
        ∑ a : Qubits s.outW.length, let A := answerOperator s msg a
          nativeAcceptedOutput P send finish (start+1) rounds (history++[(msg,List.ofFn a)]) (A*ρ*Aᴴ) o) :
    let chart := nativeMBQCMeasuredChart R
    let old := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ := Matrix.vecMulVec ((K * old) *ᵥ ψ) (star ((L * old) *ᵥ φ))
    (∑ raw : Bool, originalHorizontalAcceptedCross P s cap mode ⟨left,right,mask,raw⟩ K L rest ψ φ
      history (start+1) rounds next output) =
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history ρ := by
  intro chart old ρ
  let msg := List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right mask))
  let G := originalHorizontalNext history cap mode left right mask next
  let F := originalHorizontalOutput history.length cap mode left right mask output
  let term (b : Bool) (a : Qubits s.outW.length) :=
    let result := mbqcHorizontalResult mode left right mask b
    let M := answerOperator s msg a
    if result.2 then nativeAcceptedOutput P (next result.1) (output result.1) (start+1) rounds
      (history ++ [(msg,List.ofFn a)]) (M*ρ*Mᴴ) else 0
  have hTerm (b : Bool) : originalHorizontalAcceptedCross P s cap mode ⟨left,right,mask,b⟩ K L rest ψ φ
      history (start+1) rounds next output =
      ∑ a : Qubits s.outW.length, if nativeMBQCClippedFirst cap a = b then term b a else 0 := by
    unfold originalHorizontalAcceptedCross
    dsimp only
    by_cases hAccept : (mbqcHorizontalResult mode left right mask b).2 = true
    · rw [if_pos hAccept]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : nativeMBQCClippedFirst cap a = b
      · simp only [ha,if_true,term,hAccept]
        congr 1
        unfold ρ
        simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc,old,chart,msg]
      · simp [ha]
    · have hReject := Bool.eq_false_of_not_eq_true hAccept
      simp [hReject,term]
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  funext o
  have hCore := hRaw G F ρ o
  have hMsg : G history = msg := by simp [G,originalHorizontalNext,msg]
  dsimp only at hCore
  rw [hMsg] at hCore
  rw [hCore]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (nativeMBQCClippedFirst cap a)]
  · rw [if_pos rfl]
    exact congrFun (originalHorizontalSuffix P s cap mode left right mask history (start+1) rounds next output a
      (answerOperator s msg a * ρ * (answerOperator s msg a)ᴴ)).symm o
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The unexpanded horizontal cross term runs the actual first native
response and then the verifier's replayed continuation. Summing the
two clipped-bit candidates has exactly the same value as the original
native execution, because each full raw reply selects its only valid
clipped bit. -/
theorem nativeMBQCOriginalHorizontal_accepted_actual {O R : Type*} [DecidableEq O] [Fintype R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool)
    (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (hStep : P.steps[start]? = some s)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let chart := nativeMBQCMeasuredChart R
    let old := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ := Matrix.vecMulVec ((K * old) *ᵥ ψ) (star ((L * old) *ᵥ φ))
    (∑ raw : Bool, originalHorizontalAcceptedCross P s cap mode ⟨left,right,mask,raw⟩ K L rest ψ φ
      history (start+1) rounds next output) =
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history ρ := by
  apply nativeMBQCOriginalHorizontal_accepted_of_rawCore P s cap mode left right mask K L rest ψ φ history start rounds next output
  intro send finish ρ o
  exact nativeAcceptedOutput_measuredRawCore P send finish start rounds history s hStep ρ o

/-- The original native execution averaged over the actual old pad keys
and verifier mask equals its factored public-command, updated-key, and
measured-Pauli history at this edge. -/
theorem nativeMBQCWholeHorizontal_accepted_actual {O R A : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    [Fintype A] (P : Prover) (s : RoundStep P.n) (cap : ℕ) (physical : W × A ≃ Qubits P.n)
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
        factoredHorizontalAcceptedCross P s cap physical mode δ key K L rest ψ φ history (start+1) rounds next output := by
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
      exact (nativeMBQCOriginalHorizontal_accepted_actual P s cap mode left right mask K L rest ψ φ
        history start rounds hStep next output).symm
    _ = _ := nativeMBQCWholeHorizontal_accepted P s cap physical mode K L rest ψ φ history (start+1) rounds next output


end

end QSampVerif.NativeFixedTranscript
