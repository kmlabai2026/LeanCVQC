import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryParentFiber

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The literal accepted original syndrome and eleven decoder replies
at a completed original use cut split into pure parent and passive
amplitudes. Every absorbed basis report is at its original address. -/
theorem originalNodeArbitraryTailRetiredDensity_parentHistories {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : Fin 14 → UseBankReports v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (D : RegisterBasis v 42 → P.Ext node member → ℂ) :
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let BF := originalNodeFieldSuffix F 143
    let m : ℕ → ℕ := fun _ => BellWidth v
    let path := originalDecoderLiteralReadPath cap BF π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : NativeMeasuredWord (BellWidth v)) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let E := originalDecoderActiveBasis v (P.Ext node member)
    let L := P.originalDecoderActiveLowerBasis node member
    let A := P.originalNodeRetiredParentChart node member split tr
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G' * Sᴴ) (F.raw 141)
    P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded k D G' =
      if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
        ∑ s : Syn v × Syn v, ∑ z ∈ nativeOriginalSyndromeAccept v π,
          let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
          let B := (J * K s) * Wᴴ
          ∑ d : OriginalDecoderPauliTape v,
            let Q := originalDecoderDirectOuter cap BF π decoded d B
            let H (i : Inactive v) := discardedResourceResidual (Q.submatrix id E.symm) i
            let H' (i : Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
            let K' (i : Inactive v) (l : SyndromeRetiredBank v) :=
              P.originalNodeRetiredParentOperator node member split tr records (H' i l)
            ∑ y : Y,
              let a := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ y
              let x (i : Inactive v) (l : SyndromeRetiredBank v) t :=
                P.originalNodeDoubleRetiredClearColumn node member π decoded k a i l (A.symm (t,records))
              ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
                amplitudeDensity (K' i l *ᵥ x j t)
      else 0 := by
  intro G' S W J BF m path w test Y E L A K
  by_cases h : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  · simp only [originalNodeArbitraryTailRetiredDensity,if_pos h]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro y _
    let Q := originalDecoderDirectOuter cap BF π decoded d ((J * K s) * Wᴴ)
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
    let a := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ y
    have hQ := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G π cap F decoded s d
    dsimp only at hQ
    exact P.originalNodeArbitraryRetiredParent_density node member split tr records Q hQ π decoded k a
  · simp only [originalNodeArbitraryTailRetiredDensity,if_neg h]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
