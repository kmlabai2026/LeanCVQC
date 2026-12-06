import Theorems.Lem_QSampVerif_ProtocolCCZOriginalAdaptiveLiveSuffix
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZLinearReadout

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9400

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode NativeFixedTranscript
open scoped Matrix

variable {v depth ambient : ℕ} {R T : NativeCCZRun v depth ambient}

private abbrev Rounds := cczDistillationNodeRounds

/-- On the original admitted live frontier, equal public placement,
future orders and effective keys give the same entire accepted native
readout for every incoming matrix. The continuing target is read only
on buffers admitted by their own original controllers. -/
theorem nativeAcceptedOutput_eq_of_boundary {O : Type*} [DecidableEq O] {past : ℕ}
    (h : R.SuffixGeometryOn T (past*Rounds)) (P : Prover) (next other : Transcript → Str)
    (output answer : Transcript → Option O)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (count remaining cap offset gates reports : ℕ) (left right : Transcript) (s t : NativeCCZKeyState v) :
    let begin := past*Rounds
    let start := offset+begin
    let old (j : Fin (cczRootJobIndices R.jobs).length) : CCZPublicMembers depth :=
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    let scope := R.boundaryPadSlots past old
    let L := R.stateAt split tracks offset cap
    let U := T.stateAt split tracks offset cap
    left.length = start → right.length = start → begin+count ≤ R.horizon →
    L left = some s → U right = some t → R.OriginalBoundaryAgreement T past scope s t →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P next start count a left
      ∀ j < count, ∀ fit : begin+j < R.horizon,
        let q := τ.take (start+j)
        next q = (((L q).map (R.command split tracks (begin+j) gates reports fit)).getD []).take cap) →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P other start count a right
      ∀ j < count, ∀ fit : begin+j < T.horizon,
        let q := τ.take (start+j)
        other q = (((U q).map (T.command split tracks (begin+j) gates reports fit)).getD []).take cap) →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P next start count a left
      L τ = none → ∀ q, τ <+: q → output q = none) →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P other start count a right
      U τ = none → ∀ q, τ <+: q → answer q = none) →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P next start count a left
      let σ := adaptiveResourceHistory P other start count a right
      ∀ x y, L τ = some x → U σ = some y → R.OriginalBoundaryAgreement T past scope x y →
      nativeAcceptedOutputLinear P next output (start+count) remaining τ =
        nativeAcceptedOutputLinear P other answer (start+count) remaining σ) →
    nativeAcceptedOutputLinear P next output start (count+remaining) left =
      nativeAcceptedOutputLinear P other answer start (count+remaining) right := by
  intro begin start old scope L U hLeft hRight hCount hs ht hp hNext hOther hReject hReject' hTerminal
  apply LinearMap.ext
  intro ρ
  funext z
  change nativeAcceptedOutput P next output start (count+remaining) left ρ z =
    nativeAcceptedOutput P other answer start (count+remaining) right ρ z
  have hStop (a : Path P start count) :
      let q := adaptiveResourceHistory P next start count a left
      (L q).isSome = false → ∀ r, q <+: r → output r = none := by
    intro q hx
    apply hReject a
    cases he : L q <;> simp [he] at hx ⊢
  have hStop' (a : Path P start count) :
      let q := adaptiveResourceHistory P other start count a right
      (U q).isSome = false → ∀ r, q <+: r → answer r = none := by
    intro q hx
    apply hReject' a
    cases he : U q <;> simp [he] at hx ⊢
  rw [nativeAcceptedOutput_resourceCut P next output (fun q => (L q).isSome) start count remaining left hStop,
    nativeAcceptedOutput_resourceCut P other answer (fun q => (U q).isSome) start count remaining right hStop']
  apply Finset.sum_congr rfl
  intro a _
  let τ := adaptiveResourceHistory P next start count a left
  let σ := adaptiveResourceHistory P other start count a right
  let K := adaptivePathKraus P next start count a left
  let F := adaptivePathKraus P other start count a right
  obtain ⟨hPath,hK⟩ := h.adaptiveSuffix_agree_forgetPrivate P next other split tracks count cap offset gates reports left right s t
    hLeft hRight hCount hs ht hp a (hNext a) (hOther a)
  have hτ : τ.take (start+count) = τ := by rw [← (adaptiveResourceHistory_length P next start count a left).trans (congrArg (·+count) hLeft),List.take_length]
  have hσ : σ.take (start+count) = σ := by rw [← (adaptiveResourceHistory_length P other start count a right).trans (congrArg (·+count) hRight),List.take_length]
  have hEnd : Option.Rel (R.OriginalBoundaryAgreement T past scope) (L τ) (U σ) := by
    have hh := hPath count le_rfl
    change Option.Rel (R.OriginalBoundaryAgreement T past scope) (L (τ.take (start+count))) (U (σ.take (start+count))) at hh
    rwa [hτ,hσ] at hh
  change (if (L τ).isSome then nativeAcceptedOutput P next output (start+count) remaining τ (K * ρ * Kᴴ) z else 0) =
    (if (U σ).isSome then nativeAcceptedOutput P other answer (start+count) remaining σ (F * ρ * Fᴴ) z else 0)
  rw [show F = K from hK.symm]
  cases hx : L τ with
  | none =>
    rw [hx] at hEnd
    cases hy : U σ <;> rw [hy] at hEnd <;> cases hEnd
    rfl
  | some x =>
    rw [hx] at hEnd
    cases hy : U σ with
    | none => rw [hy] at hEnd; cases hEnd
    | some y =>
      rw [hy] at hEnd
      cases hEnd with
      | some hxy =>
        exact congrArg (fun E : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) => E (K * ρ * Kᴴ) z)
          (hTerminal a x y hx hy hxy)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn
