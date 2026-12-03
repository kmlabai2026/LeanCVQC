import Theorems.Lem_QSampVerif_RSPTagRoundEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid

noncomputable section

variable {r : ℕ} [NeZero r]

/-- Bell tags commute with placement on a larger register, including the
literal order of both reported bits on each edge. -/
theorem rspTagNativeStep_embed {n m : ℕ} (e : Fin n ↪ Fin m) (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    rspTagNativeStep r (ports.trans e) =
      ⟨[], Steane.embedCircuit e (rspTagNativeStep r ports).circ, (rspTagNativeStep r ports).outW.map e⟩ := by
  have hWord (j : RSPTagEdge r) : (rspTagNativeWord r ports j).map (Steane.embedInstr e) =
      rspTagNativeWord r (ports.trans e) j := by
    unfold rspTagNativeWord pairBellWord
    rfl
  have hCircuit : (rspTagNativeStep r (ports.trans e)).circ =
      Steane.embedCircuit e (rspTagNativeStep r ports).circ := by
    have hMapped (word : List (Instr n)) :
        word.map (List.map (Steane.embedInstr e) ∘ fun g => [g]) =
          (word.map (Steane.embedInstr e)).map (fun g => [g]) := by
      rw [List.map_map]
      rfl
    simp only [rspTagNativeStep, Steane.embedCircuit, singletonLayers, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.map_map]
    rw [hMapped]
    simp only [List.map_flatMap, hWord]
  have hReadout : (rspTagNativeStep r (ports.trans e)).outW = (rspTagNativeStep r ports).outW.map e := by
    simp only [rspTagNativeStep, List.map_ofFn]
    rfl
  exact congrArg₂ (RoundStep.mk []) hCircuit hReadout

/-- Relate the Bell effect on the complete prover register to the effect on
the chosen reference wires, with every spectator coordinate summed out. -/
theorem rspTagNativeStep_effect_slice {n m : ℕ} (e : Fin n ↪ Fin m)
    (ports : (RSPTagEdge r × Bool) ↪ Fin n) (log : RSPAttemptLog) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (quad (nativeRoundEffect (rspTagNativeStep r (ports.trans e)) [] (rspTagReplyAccepted r log)) ψ).re =
      ∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
        (quad (nativeRoundEffect (rspTagNativeStep r ports) [] (rspTagReplyAccepted r log))
          (fun u => ψ (split.symm (u, s)))).re := by
  dsimp only
  rw [rspTagNativeStep_embed]
  exact nativeRoundEffect_embedded e _ _ _ ψ

variable (r)

/-- Coordinates of the nine kept qubits at each chronological tag vertex. -/
def rspTagReferenceOrder : (RSPTagVertex r × Fin 9) ≃ Fin (r * r * 9) :=
  (Equiv.prodCongr (rspTagVertexOrder r) (Equiv.refl _)).trans finProdFinEquiv

def rspTagReferencePorts : (RSPTagEdge r × Bool) ↪ Fin (r * r * 9) :=
  ((rspTagPort r).toEmbedding.trans
    (Function.Embedding.prodMap (Function.Embedding.refl _) ⟨Fin.succ, Fin.succ_injective _⟩)).trans
      (rspTagReferenceOrder r).toEmbedding

def rspTagReferenceBank {n N : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n) (kept : RSPTagVertex r ↪ Fin N) :
    Fin (r * r * 9) ↪ Fin n :=
  ((rspTagReferenceOrder r).symm.toEmbedding.trans
    (Function.Embedding.prodMap kept (Function.Embedding.refl _))).trans bank

theorem rspTagReferenceBank_at {n N : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n) (kept : RSPTagVertex r ↪ Fin N)
    (v : RSPTagVertex r) (j : Fin 9) :
    rspTagReferenceBank r bank kept (rspTagReferenceOrder r (v, j)) = bank (kept v, j) := by
  simp only [rspTagReferenceBank, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

theorem rspTagReferencePorts_placement {n N : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n) (kept : RSPTagVertex r ↪ Fin N) :
    (rspTagReferencePorts r).trans (rspTagReferenceBank r bank kept) = rspTagIncidenceWire r bank kept := by
  apply Function.Embedding.ext
  intro p
  change rspTagReferenceBank r bank kept
    (rspTagReferenceOrder r ((rspTagPort r p).1, (rspTagPort r p).2.succ)) = _
  rw [rspTagReferenceBank_at]
  rfl

/-- The acceptance effect acts on the chronological reference product only,
with actual decoded labels supplied by the original log. -/
def rspRetainedTagEffect (log : RSPAttemptLog) : Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ :=
  nativeRoundEffect (rspTagNativeStep r (rspTagReferencePorts r)) [] (rspTagReplyAccepted r log)

theorem rspRetainedTagEffect_bounded (log : RSPAttemptLog) :
    IndependentEnsembleHybrid.IsEffect (rspRetainedTagEffect r log) :=
  nativeRoundEffect_bounded _ _ _

theorem rspStaticTagEffect_eq_reference_slices {n : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (ψ : QState n) :
    let keep := rspTagChosenAttempts r log hKeep hb hn
    let e := rspTagReferenceBank r bank keep
    let split := wireSubsetBasisEquiv e
    (quad (rspStaticTagEffect log hKeep hb hn bank) ψ).re =
      ∑ s : {j : Fin n // j ∉ Set.range e} → Bool,
        (quad (rspRetainedTagEffect r log) (fun u => ψ (split.symm (u, s)))).re := by
  dsimp only
  unfold rspStaticTagEffect rspRetainedTagEffect
  rw [← rspTagReferencePorts_placement r bank (rspTagChosenAttempts r log hKeep hb hn)]
  exact rspTagNativeStep_effect_slice _ _ _ ψ

end

end QSampVerif.HNTest.NativeMeasurement
