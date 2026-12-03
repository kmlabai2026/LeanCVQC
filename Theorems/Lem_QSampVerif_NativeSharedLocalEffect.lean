import Theorems.Lem_QSampVerif_NativeSharedCoreEventEffect

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Steane HNTest.NativeMeasurement NativeFixedTranscript IndependentEnsembleHybrid
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- The projected operator for each padded report of a compact command. -/
def SharedEvalCommand.reportOperator {n gates reports : ℕ}
    (command : SharedEvalCommand n gates) (a : Qubits reports) : Matrix (Qubits n) (Qubits n) ℂ :=
  (⟨command.circuit,command.dataFits,command.gatesFit,a⟩ : SharedEvalRecord n gates reports).operator

/-- The full padded report family is normalized, even when the circuit
reads fewer wires than the public report width. -/
theorem SharedEvalCommand.reportOperator_gram {n gates reports : ℕ} (command : SharedEvalCommand n gates) :
    (∑ a : Qubits reports, (command.reportOperator a)ᴴ * command.reportOperator a) = 1 := by
  let e := Fin.castLEEmb command.dataFits
  let E := command.circuit
  let step : RoundStep n := ⟨[],embedCircuit e E.circ,[]⟩
  let U := step.responseMatrix []
  have hU : Uᴴ * U = 1 := step.responseMatrix_unitary []
  rw [← hU]
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  let selected : Qubits reports := desiredReport E.outW (z ∘ e)
  let term (a : Qubits reports) := star (command.reportOperator a z x) * command.reportOperator a z y
  change (∑ a, term a) = star (U z x) * U z y
  have hEntry (a : Qubits reports) (j : Qubits n) :
      command.reportOperator a z j = if selected = a then U z j else 0 := by
    change reportRows U (fun w => decide (desiredReport E.outW (w ∘ e) = a)) z j = _
    simp only [reportRows,Matrix.of_apply,decide_eq_true_eq,selected]
  rw [Finset.sum_eq_single selected]
  · simp only [term,hEntry,if_true]
  · intro b _ hb
    simp only [term,hEntry,if_neg (Ne.symm hb),star_zero,zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- A compact adaptive continuation with a complete padded report at every
emitted command. A history without a live command contributes zero. -/
def sharedEvalLocalEffect {n gates reports : ℕ}
    (next : Transcript → Str) (command : Transcript → Option (SharedEvalCommand n gates))
    (accept : Transcript → Bool) : ℕ → Transcript → Matrix (Qubits n) (Qubits n) ℂ
  | 0, tr => letI : DecidableEq (Qubits n) := Classical.decEq _; if accept tr then 1 else 0
  | count+1, tr =>
    match command tr with
    | none => 0
    | some C => ∑ a : Qubits reports,
        let K := C.reportOperator a
        Kᴴ * sharedEvalLocalEffect (reports := reports) next command accept count (tr++[(next tr,List.ofFn a)]) * K

theorem sharedEvalLocalEffect_bounded {n gates reports : ℕ}
    (next : Transcript → Str) (command : Transcript → Option (SharedEvalCommand n gates))
    (accept : Transcript → Bool) (count : ℕ) (tr : Transcript) :
    IndependentEnsembleHybrid.IsEffect (sharedEvalLocalEffect (reports := reports) next command accept count tr) := by
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  induction count generalizing tr with
  | zero =>
    rw [sharedEvalLocalEffect]
    split
    · exact ⟨Matrix.PosSemidef.one,by simpa only [sub_self] using Matrix.PosSemidef.zero⟩
    · exact ⟨Matrix.PosSemidef.zero,by simpa only [sub_zero] using Matrix.PosSemidef.one⟩
  | succ count ih =>
    rw [sharedEvalLocalEffect]
    cases cmd : command tr with
    | none => exact ⟨Matrix.PosSemidef.zero,by simpa only [sub_zero] using Matrix.PosSemidef.one⟩
    | some C =>
      let K (a : Qubits reports) := C.reportOperator a
      let E (a : Qubits reports) := sharedEvalLocalEffect (reports := reports) next command accept count
        (tr++[(next tr,List.ofFn a)])
      refine ⟨Matrix.posSemidef_sum _ (fun a _ => (ih _).1.conjTranspose_mul_mul_same (K a)),?_⟩
      have hGram : (∑ a, (K a)ᴴ * K a) = 1 := by
        refine (C.reportOperator_gram (reports := reports)).trans ?_
        ext x y
        by_cases h : x = y <;> simp only [Matrix.one_apply,h,if_true,if_false]
      change ((1 : Matrix (Qubits n) (Qubits n) ℂ) - ∑ a, (K a)ᴴ * E a * K a).PosSemidef
      rw [← hGram,← Finset.sum_sub_distrib]
      apply Matrix.posSemidef_sum
      intro a _
      simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one] using (ih _).2.conjTranspose_mul_mul_same (K a)

/-- Replay a fixed padded report array through the selected compact
commands, preserving the full adaptive transcript and the command order. -/
def sharedEvalLocalReplay {n gates reports : ℕ}
    (next : Transcript → Str) (command : Transcript → Option (SharedEvalCommand n gates)) :
    (count : ℕ) → (Fin count → Qubits reports) → Transcript → Option (Transcript × List (SharedEvalRecord n gates reports))
  | 0, _, tr => some (tr,[])
  | count+1, raw, tr =>
    (command tr).bind fun c =>
      let a := raw 0
      let record : SharedEvalRecord n gates reports := ⟨c.circuit,c.dataFits,c.gatesFit,a⟩
      (sharedEvalLocalReplay next command count (fun i => raw i.succ) (tr++[(next tr,List.ofFn a)])).map
        (fun (last,rest) => (last,record::rest))

theorem sharedEvalLocalEffect_quad {n gates reports : ℕ}
    (next : Transcript → Str) (command : Transcript → Option (SharedEvalCommand n gates))
    (accept : Transcript → Bool) (count : ℕ) (tr : Transcript) (ψ : QState n) :
    (quad (sharedEvalLocalEffect (reports := reports) next command accept count tr) ψ).re =
      ∑ raw : Fin count → Qubits reports,
        match sharedEvalLocalReplay next command count raw tr with
        | none => 0
        | some (last,rs) => if accept last then bornWeight (rs.foldl sharedEvalCoreStep ψ) else 0 := by
  induction count generalizing tr ψ with
  | zero =>
    cases h : accept tr <;> simp [sharedEvalLocalEffect,sharedEvalLocalReplay,h,quad]
    simp only [dotProduct,Pi.star_apply,Complex.re_sum,bornWeight,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.sq_norm]
  | succ count ih =>
    rw [sharedEvalLocalEffect]
    cases h : command tr with
    | none => simp [sharedEvalLocalReplay,h,quad]
    | some c =>
      let finish (raw : Fin (count+1) → Qubits reports) : ℝ :=
        match sharedEvalLocalReplay next command (count+1) raw tr with
        | none => 0
        | some (last,rs) => if accept last then bornWeight (rs.foldl sharedEvalCoreStep ψ) else 0
      let e := Fin.consEquiv (fun _ : Fin (count+1) => Qubits reports)
      change _ = ∑ raw, finish raw
      rw [← e.sum_comp finish,Fintype.sum_prod_type]
      have hExpand (F : Qubits reports → Matrix (Qubits n) (Qubits n) ℂ) :
          (quad (∑ a, F a) ψ).re = ∑ a, (quad (F a) ψ).re := by
        simp only [quad,Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]
      rw [hExpand]
      apply Finset.sum_congr rfl
      intro a _
      let record : SharedEvalRecord n gates reports := ⟨c.circuit,c.dataFits,c.gatesFit,a⟩
      let past := tr++[(next tr,List.ofFn a)]
      let F := sharedEvalLocalEffect (reports := reports) next command accept count past
      have hPull : quad (record.operatorᴴ * F * record.operator) ψ = quad F (record.operator *ᵥ ψ) := by
        unfold quad
        simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
      change (quad (record.operatorᴴ * F * record.operator) ψ).re = _
      rw [hPull,record.operator_mulVec,ih]
      apply Finset.sum_congr rfl
      intro raw _
      simp only [finish,sharedEvalLocalReplay,h,Option.bind_some,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      cases sharedEvalLocalReplay next command count raw past with
      | none => rfl
      | some result => cases result; rfl

end

end QSampVerif.NativeEvalProgram
