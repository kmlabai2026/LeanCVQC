import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralLayer
import Theorems.Lem_QSampVerif_ProtocolTargetHistoryOperator

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8200
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Cuts := 14*10

/-- The chronological decoder table and its width guards have exactly
the same original replies in the adaptive path and in its paired
native reference history. -/
theorem nativeCCZOriginalLiteralLayer_replies_eq {v : ℕ} (cap : ℕ) (P : Prover) (next : Transcript → Str)
    (start : ℕ) (past : Transcript) (a : Path P start Cuts) (hLen : start+Cuts ≤ P.steps.length)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts) :
    let m := nativeUseLayerGroupWidth v
    let F := NativePacketPathFields.adaptive P next start Cuts a past
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start Cuts (a,q)
    let select (k : ℕ) (_ : Transcript) := @nativeCCZOriginalLayerSelector v cap k (step k).outW.length
    let R := nativePacketHistoryReadPath m step next past H select (fun _ => ∅)
    let F' : NativePacketPathFields P.n := ⟨R.step,R.msg,R.raw⟩
    (∀ k : Fin Cuts, List.ofFn (F.raw k) = List.ofFn (F'.raw k)) ∧
      nativeCCZOriginalLayerRaw v cap F = nativeCCZOriginalLayerRaw v cap F' := by
  intro m F step H select R F'
  let L := F.readPath (fun k => nativeCCZOriginalLayerSelector v cap k) (fun _ => ∅)
  have hLiteral : L.records 0 Cuts = adaptiveRecords P next start Cuts a past :=
    NativePacketPathFields.adaptive_readPath_records P next start Cuts a past hLen _ _
  have hHistory : R.records 0 Cuts = adaptiveRecords P next start Cuts a past :=
    nativePacketHistoryReadPath_adaptive_records P m start Cuts next past a q hLen select (fun _ => ∅)
  have hRecs := hLiteral.trans hHistory.symm
  rw [L.records_ofFn,R.records_ofFn] at hRecs
  have hRows (k : Fin Cuts) : List.ofFn (F.raw k) = List.ofFn (F'.raw k) := by
    let E (j : ℕ) := List.ofFn (F.raw j) = List.ofFn (F'.raw j)
    have hj : E (0+k.val) := congrArg (Prod.snd ∘ Prod.snd) (congrFun (List.ofFn_injective hRecs) k)
    exact (congrArg E (Nat.zero_add k.val)).mp hj
  refine ⟨hRows,?_⟩
  unfold nativeCCZOriginalLayerRaw
  apply congrArg (nativeUseLayerRawTableEquiv v).symm
  funext k
  let E := nativeUseLayerWordEquiv v k
  let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
  have hLeft : nativeCCZOriginalLayerSelector v cap k (F.raw k) =
      E.symm (targetCCZGroupNativeSelector v g cap (F.raw k)) := dif_pos k.isLt
  have hRight : nativeCCZOriginalLayerSelector v cap k (F'.raw k) =
      E.symm (targetCCZGroupNativeSelector v g cap (F'.raw k)) := dif_pos k.isLt
  rw [hLeft,hRight]
  apply congrArg E.symm
  unfold targetCCZGroupNativeSelector
  rw [hRows k]

/-- The physical fourteen-use path evaluates its ciphertext operator
on exactly the adaptive native history used by the collective reference
bound, preserving the complete original report at every cut. -/
theorem nativeCCZOriginalLiteralLayer_operator_eq {v : ℕ} {B : ℕ → Type} [∀ k, Fintype (B k)]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (cap : ℕ) (P : Prover) (next : Transcript → Str) (start : ℕ)
    (past : Transcript) (a : Path P start Cuts) (hLen : start+Cuts ≤ P.steps.length)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts)
    (W : ∀ k, Matrix (NativeMeasuredWord (nativeUseLayerGroupWidth v k) × B (k+1)) (B k) ℂ)
    (G : Matrix (Qubits P.n) (B 0) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let F := NativePacketPathFields.adaptive P next start Cuts a past
    let L := nativeCCZOriginalLayerReadPath cap F π split tracks b
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start Cuts (a,q)
    let select (k : ℕ) (_ : Transcript) := @nativeCCZOriginalLayerSelector v cap k (step k).outW.length
    let e : physicalReadPathEnd 0 Cuts = Cuts := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
    L.fixedDirectPauliOperator (C := B) W 0 Cuts q G =
      (nativePreparedPacketDirectHistoryOperator (C := B) m step select next past (fun k _ => W k) G Cuts H).submatrix id
        (Equiv.cast (congrArg B e)) := by
  intro m F L step H select e
  have hLiteral : L.records 0 Cuts = adaptiveRecords P next start Cuts a past := by
    change (F.readPath L.select L.accept).records 0 Cuts = _
    exact NativePacketPathFields.adaptive_readPath_records P next start Cuts a past hLen L.select L.accept
  let S (k width : ℕ) := @nativeCCZOriginalLayerSelector v cap k width
  have hSelect (k : ℕ) : L.select k = S k (L.step k).outW.length := rfl
  have h := nativeAdaptiveReadPath_fixedDirectOperator_eq (B := B) P m next start Cuts past a hLen q
    S L hSelect hLiteral W G
  dsimp only [S] at h
  dsimp only [select,H,step]
  exact h

end QSampVerif.CCZInjection
