import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptivePlacedReferenceTotal
import Theorems.Lem_QSampVerif_NativePacketPauliPathHistory
import Theorems.Lem_QSampVerif_NativeAdaptivePathJoin
import Theorems.Lem_QSampVerif_CCZNativeOriginalClearWitness

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Use := 14*10
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)

/-- The literal original raw node word split at its encoder, fourteen
uses, syndrome, inverse, and eleven Bell answers. -/
def originalCCZNodeRawSplit (P : Prover) (start : ℕ) :
    Path P start Rounds ≃
      (((Path P start 1 × Path P (start+1) Use) × Path P (start+141) 1) ×
        Path P (start+142) 1) × Path P (start+143) 11 :=
  (appendPathEquiv P start 143 11).symm.trans
    ((appendPathEquiv P start 142 1).symm.prodCongr (Equiv.refl _)) |>.trans
      (((appendPathEquiv P start 141 1).symm.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) |>.trans
      ((((appendPathEquiv P start 1 Use).symm.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))

def originalSingleReply (P : Prover) (start : ℕ) :
    Path P start 1 ≃ Qubits (nativePacketProverStep P start).outW.length :=
  (nativePacketProverPathArray P start 1).trans
    (Equiv.piUnique fun i : Fin 1 => Qubits (nativePacketProverStep P (start+i.val)).outW.length)

theorem originalSingleReply_records (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start 1) (prior : Transcript) :
    adaptiveRecords P next start 1 a prior =
      [(P.steps[start]?,next prior,List.ofFn (originalSingleReply P start a))] := by
  obtain ⟨x,tail⟩ := a
  have h := nativePacketProverPathArray_replies P start 1 (x,tail) next prior
  change [reply P.steps[start]? x] = List.ofFn _ at h
  have he : reply P.steps[start]? x = List.ofFn (originalSingleReply P start (x,tail)) := by
    apply congrArg (fun r : List Str => r.getD 0 []) at h
    change reply P.steps[start]? x = List.ofFn ((nativePacketProverPathArray P start 1) (x,tail) (default : Fin 1))
    rw [Fin.default_eq_zero]
    simpa only [List.ofFn_succ,List.ofFn_zero,List.getD_cons_zero] using h
  change [(P.steps[start]?,next prior,reply P.steps[start]? x)] = _
  rw [he]

/-- The full adaptive reference history has exactly the original raw
and Pauli labels, retaining the literal variable output width of the
prover at every answer. -/
abbrev OriginalCCZNodeAdaptiveHistory (v : ℕ) (P : Prover) (start : ℕ) :=
  (Qubits (nativePacketProverStep P start).outW.length ×
    NativePacketPauliHistory (nativeUseLayerGroupWidth v) (fun k => nativePacketProverStep P (start+1+k)) Use) ×
    (Qubits (nativePacketProverStep P (start+141)).outW.length ×
      (Syn v × Syn v) × Qubits (nativePacketProverStep P (start+142)).outW.length ×
      NativePacketPauliHistory (fun _ => BellWidth v) (fun k => nativePacketProverStep P (start+143+k)) 11)

/-- Pair the original 154 raw replies with precisely their measured
Pauli tapes, and reindex by the same adaptive history measured in the
normalized first-high and continuation charges. -/
noncomputable def originalCCZNodeAdaptiveHistoryEquiv (v : ℕ) (P : Prover) (start : ℕ) :
    Path P start Rounds × FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use ×
      (Syn v × Syn v) × OriginalDecoderPauliTape v ≃ OriginalCCZNodeAdaptiveHistory v P start :=
  let e := originalCCZNodeRawSplit P start
  let use := nativePacketProverPauliPathEquiv P (nativeUseLayerGroupWidth v) (start+1) Use
  let bell := nativePacketProverPauliPathEquiv P (fun _ => BellWidth v) (start+143) 11
  let M := Equiv.prodCongr (originalSingleReply P start) use
  let N := Equiv.prodCongr (originalSingleReply P (start+141))
    (Equiv.prodCongr (Equiv.refl (Syn v × Syn v)) (Equiv.prodCongr (originalSingleReply P (start+142)) bell))
  let reindex :
      ((((Path P start 1 × Path P (start+1) Use) × Path P (start+141) 1) ×
        Path P (start+142) 1) × Path P (start+143) 11) ×
        (FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use × (Syn v × Syn v) × OriginalDecoderPauliTape v) ≃
      (Path P start 1 × (Path P (start+1) Use × FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use)) ×
        (Path P (start+141) 1 × (Syn v × Syn v) × Path P (start+142) 1 ×
          (Path P (start+143) 11 × OriginalDecoderPauliTape v)) := {
    toFun x := ((x.1.1.1.1.1,(x.1.1.1.1.2,x.2.1)), x.1.1.1.2,x.2.2.1,x.1.1.2,x.1.2,x.2.2.2)
    invFun x := (((((x.1.1,x.1.2.1),x.2.1),x.2.2.2.1),x.2.2.2.2.1),x.1.2.2,x.2.2.1,x.2.2.2.2.2)
    left_inv := by rintro ⟨⟨⟨⟨⟨a,u⟩,s⟩,i⟩,b⟩,q,t,d⟩; rfl
    right_inv := by rintro ⟨⟨a,u,q⟩,s,t,i,b,d⟩; rfl }
  (e.prodCongr (Equiv.refl _)).trans (reindex.trans (M.prodCongr N))

/-- An original strict Bell refinement includes the final nonempty
native reply. Thus the attacker has every scheduled original step in
this block whenever a positive refinement is present. -/
theorem originalCCZNodePath_complete_of_bell {v : ℕ} (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start Rounds) (prior : Transcript) (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (bell : Fin 11 → BellLabel)
    (z : OriginalDecoderLabelOutcomes π cap
      (originalNodeFieldSuffix (NativePacketPathFields.adaptive P next start Rounds a prior) 143) bell) :
    start+Rounds ≤ P.steps.length := by
  let F := NativePacketPathFields.adaptive P next start Rounds a prior
  have hw := originalDecoderLabelOutcomes_width π cap (originalNodeFieldSuffix F 143) bell z (10 : Fin 11)
  have hz : 2*(3*7^v) ≤ ((List.ofFn (F.raw 153)).take cap).length := hw
  have hSize : 2*(3*7^v) ≤ (F.step 153).outW.length := by
    exact hz.trans (by rw [List.length_take,List.length_ofFn]; exact min_le_right _ _)
  have hStep := NativePacketPathFields.adaptive_step P next start Rounds a prior 153 (by decide)
  change F.step 153 = _ at hStep
  by_contra! hShort
  change P.steps.length < start+154 at hShort
  have hBad : P.steps[start+153]? = none := List.getElem?_eq_none (by omega)
  rw [hStep,hBad] at hSize
  simp only [Option.getD_none,List.length_nil] at hSize
  exact (not_le_of_gt (by positivity : 0 < 2*(3*7^v))) hSize

end QSampVerif.TriorthogonalCCZ
