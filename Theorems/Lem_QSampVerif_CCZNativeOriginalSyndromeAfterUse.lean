import Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromeJoint

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePadTape nativeOriginalSyndromePrepare

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- Append the original independently twirled syndrome round to any
complete original use history. The same outer response includes the
literal complete native reply and carries all 84 retired lower packets. -/
theorem originalSyndromeBorn_afterUse {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (step : RoundStep n) (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeJointRef node member)) ℂ)
    (φ : RegisterBasis v 78 → P.Ref node member → ℂ) (d : RegisterKeys v 42) :
    let place := P.syndromePlace node member
    let E := P.originalUseSyndromeJointBoundary node member split tr
    letI := Fintype.ofEquiv (Qubits ambient) E.symm
    let e := nativeOriginalSyndromePadTape v
    let m := nativeOriginalSyndromeMaskEquiv v
    let p (q : Keys v) := e.symm (m q,d)
    let select := nativeOriginalSyndromeSelector v cap
    let G' := G.submatrix id E.symm
    let K := G' * (nativeOriginalSyndromePrepare place)ᴴ
    let F := nativeOriginalSyndromeRetainedInput place π d φ
    let ξ (q : Keys v) := ambientPacketState place (applyRegisterPads π (p q) φ) ∘ E
    (Fintype.card (Keys v) : ℂ)⁻¹ • (∑ q : Keys v,
      if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length ∧
        zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (p q))) (nativeOriginalSyndromeWord v (select raw)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ ξ q))
      else 0) =
    if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
      ∑ q : Word v × Word v, ∑ y ∈ nativeOriginalSyndromeAccept v π,
        amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q *ᵥ F)
    else 0 := by
  intro place E e m p select G' K F ξ
  let _ : Fintype _ := Fintype.ofEquiv (Qubits ambient) E.symm
  have hG (q : Keys v) : G' *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ) = G *ᵥ ξ q := by
    have h := Matrix.submatrix_mulVec_equiv G (ambientPacketState place (applyRegisterPads π (p q) φ))
      (Equiv.refl (Qubits n)) E.symm
    change G' *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ) = (G *ᵥ ξ q) ∘ id at h
    simpa only [Function.comp_id] using h
  simp only [← hG]
  exact nativeOriginalSyndromeBorn_conditioned place π cap step msg raw G' φ d

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
