import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- The real labelled preparation is the original measured first
response followed by the extraction isometry. Only the decoded label
of the original raw record has a nonzero branch. -/
theorem nativeCompleteSourceCall_real_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (v : Qubits 9) (ψ : QState n) :
    (nativeCompleteSourceCall S κ L first next ⟨false,anchor,axes,reference,decode⟩).op (v,.inl r) *ᵥ ψ =
      if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ
          compiledCHSHFirstState S κ L (Question.frameWidth 9) first ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) ψ r)
      else 0 := by
  change ((nativeRealBranchOperator S κ L first next anchor axes decode v r).submatrix (retainedLayoutBasis n) id) *ᵥ ψ = _
  have hMatrix (K : Matrix (RetainedBasis n) (Qubits n) ℂ) :
      (K.submatrix (retainedLayoutBasis n) id) *ᵥ ψ = (K *ᵥ ψ) ∘ retainedLayoutBasis n := by
    funext x
    rfl
  rw [hMatrix,nativeRealBranchOperator]
  split
  · rw [retainedRecordOperator_mulVec]
    funext x
    simp only [Function.comp_apply,retainedLayoutState,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]
  · rw [Matrix.zero_mulVec]
    rfl

private theorem nativeCompleteSourceCall_real_zero_of_reference {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (r : IdealTwirlCoins × SourceRecord S κ L first) (v : Qubits 9) :
    (nativeCompleteSourceCall S κ L first next ⟨false,anchor,axes,reference,decode⟩).op (v,.inr r) = 0 := by
  ext x y
  rfl

private theorem nativeOriginalBranchDyad {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (ψ : A → ℂ) :
    K * Matrix.vecMulVec ψ (star ψ) * Kᴴ = Matrix.vecMulVec (K *ᵥ ψ) (star (K *ᵥ ψ)) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- The whole real retained attempt on a fixed branch is precisely the
original encrypted first reply, the reserved empty-message second reply,
and the original decoded label. Extraction and reentry cancel on every
nonzero branch, including with arbitrary entangled incoming data. -/
theorem nativeSourceRealWindow_step {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : (i : ℕ) → List NativeSourcePublicRecord → SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let firstRaw := first k
    let secondRaw := next k
    let choose := nativeWindowChoice reference decode anchor axes
    let q := preparationQuestion 9 (axes k history)
    nativeRetainedSecondTransform k secondRaw (anchor k)
      (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history (Matrix.vecMulVec ψ (star ψ)))) =
      ∑ r : SourceRecord S κ L firstRaw, ∑ a : Qubits secondRaw.outW.length,
        let f := compiledCHSHFirstState S κ L (Question.frameWidth 9) firstRaw (q.fixedCode (Question.frameWidth 9)) ψ r
        let y := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k)) (response (some secondRaw) [] f a)
        let p := nativeSourceOriginalPacket S κ L firstRaw q r
        let v := preparationBits (oldSourceLabel S κ L firstRaw (axes k history) decode r)
        Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v)]) (Matrix.vecMulVec y (star y)) := by
  intro firstRaw secondRaw choose q
  change _ = ∑ r : SourceRecord S κ L firstRaw, ∑ a : Qubits secondRaw.outW.length,
    let f := compiledCHSHFirstState S κ L (Question.frameWidth 9) firstRaw (q.fixedCode (Question.frameWidth 9)) ψ r
    let y := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
      (project secondRaw.outW a (runLayered secondRaw.circ (loadX secondRaw.inW (padEnc []) f)))
    let p := nativeSourceOriginalPacket S κ L firstRaw q r
    let v := preparationBits (oldSourceLabel S κ L firstRaw (axes k history) decode r)
    Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v)]) (Matrix.vecMulVec y (star y))
  rw [nativeSourcePublicTransform_single,map_sum,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  have hZero (v : Qubits 9) (r : IdealTwirlCoins × SourceRecord S κ L firstRaw) :
      (nativeCompleteSourceCall S κ L firstRaw secondRaw (choose k history)).op (v, .inr r) = 0 :=
    nativeCompleteSourceCall_real_zero_of_reference S κ L firstRaw secondRaw (anchor k) (axes k history) reference decode r v
  simp only [firstRaw,secondRaw] at hZero
  simp only [hZero, Matrix.zero_mul,Finsupp.single_zero,map_zero,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  let v₀ := preparationBits (oldSourceLabel S κ L firstRaw (axes k history) decode r)
  let p := nativeSourceOriginalPacket S κ L firstRaw q r
  have hRecord (v : Qubits 9) : nativeSourcePublicRecord S κ L firstRaw (choose k history) (v, .inl r) = (p.1,p.2,v) := rfl
  simp only [firstRaw] at hRecord
  simp only [hRecord,nativeOriginalBranchDyad]
  have hVec (v : Qubits 9) :
      (nativeCompleteSourceCall S κ L firstRaw secondRaw (choose k history)).op (v, .inl r) *ᵥ ψ =
      if v = v₀ then retainedSignedDataChart (nativeSourceWidth n k) (sourceSignedDilation secondRaw (anchor k) *ᵥ
        compiledCHSHFirstState S κ L (Question.frameWidth 9) firstRaw (q.fixedCode (Question.frameWidth 9)) ψ r) else 0 :=
    nativeCompleteSourceCall_real_mulVec S κ L firstRaw secondRaw (anchor k) (axes k history) reference decode r v ψ
  simp only [firstRaw,secondRaw] at hVec
  simp only [hVec]
  rw [Finset.sum_eq_single v₀]
  · simp only [if_true]
    rw [nativeRetainedSecondTransform_single]
    apply Finset.sum_congr rfl
    intro a _
    let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) firstRaw (q.fixedCode (Question.frameWidth 9)) ψ r
    let γ := retainedSignedDataChart (nativeSourceWidth n k) (sourceSignedDilation secondRaw (anchor k) *ᵥ φ)
    let T := (nativeMarkedSecondLinear secondRaw (anchor k) [] a).toMatrix'
    let y := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
      (response (some secondRaw) [] φ (show Outcome (some secondRaw) from a))
    change Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v₀)]) (T * Matrix.vecMulVec γ (star γ) * Tᴴ) =
      Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v₀)]) (Matrix.vecMulVec y (star y))
    have hLocal : T *ᵥ γ = y := by
      unfold T γ y
      rw [LinearMap.toMatrix'_mulVec,nativeMarkedSecondLinear_real]
    exact congrArg (Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v₀)]))
      ((nativeOriginalBranchDyad T γ).trans (congrArg (fun z => Matrix.vecMulVec z (star z)) hLocal))
  · intro v _ hv
    simp only [if_neg hv,Matrix.zero_vecMulVec,Finsupp.single_zero,map_zero]
  · simp

/-- On each test or surplus attempt, the literal two reply branches
give the density and the recorded verdict of the original interaction. -/
theorem nativeSourceRealWindow_unretained {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    nativeUnretainedPublicTransform k S κ L first next decode request (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
      ∑ r : NativeUnretainedAttemptRecord S κ L first next,
        let A := request history
        let firstState := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
          (A.first.fixedCode (Question.frameWidth 9)) ψ r.1
        let ψ' := response (some next) A.secondMessage firstState (show Outcome (some next) from r.2)
        Finsupp.single (history ++ [nativeUnretainedPublicRecord S κ L first next decode A r])
          (Matrix.vecMulVec ψ' (star ψ')) := by
  rw [nativeUnretainedPublicTransform_single]
  apply Finset.sum_congr rfl
  intro r _
  let A := request history
  let op := (nativeUnretainedAttempt S κ L first next A).op r
  let outcome := nativeUnretainedPublicRecord S κ L first next decode A r
  let φ := response (some next) A.secondMessage
    (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) ψ r.1)
    (show Outcome (some next) from r.2)
  change Finsupp.single (history ++ [outcome]) (op * Matrix.vecMulVec ψ (star ψ) * opᴴ) =
    Finsupp.single (history ++ [outcome]) (Matrix.vecMulVec φ (star φ))
  have hAction : op *ᵥ ψ = φ := nativeUnretainedAttempt_mulVec S κ L first next A r ψ
  exact congrArg (Finsupp.single (history ++ [outcome]))
    ((nativeOriginalBranchDyad op ψ).trans (congrArg (fun z => Matrix.vecMulVec z (star z)) hAction))

end QSampVerif.HNTest.NativeLabel
