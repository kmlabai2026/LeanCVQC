import Theorems.Lem_QSampVerif_NativeMarkedFamilyReadout
import Theorems.Lem_QSampVerif_NativeMarkedChartReply

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

/-- The coherent copied label has been selected. Its live report slots
are zeroed before returning to the original prover coordinates. -/
noncomputable def resetMarkedReport {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    QState (regularTagWidth n) :=
  fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
    reportSlice (retainedLabelLayout n) v ψ y else 0

/-- Selecting and clearing the copied label takes a pure cross term to its exact reset branch. -/
theorem markedReportReset_dyad {n : ℕ} (v : Qubits 9) (ψ φ : QState (regularTagWidth n)) :
    let e := retainedLayoutBasis n
    (markedAnswerRead (n := n) v (Matrix.vecMulVec ψ (star φ))).submatrix e e =
      Matrix.vecMulVec (resetMarkedReport v ψ) (star (resetMarkedReport v φ)) := by
  intro e
  let L := retainedLabelLayout n
  let wire (i : Fin 9) : RetainedMemoryWire n :=
    ⟨L.report i, fun ⟨j,h⟩ => L.reportOffData i j h.symm, L.reportOffFlag i⟩
  let on (p : Bool × RetainedMemory n) : ℂ := if ∀ i, p.2 (wire i) = false then 1 else 0
  let M := ((1 : Matrix (Qubits 9) (Qubits 9) ℂ) ⊗ₖ Matrix.diagonal on)
  have hM : M = Matrix.diagonal (fun p : RetainedBasis n => on p.2) := by
    ext ⟨x,u⟩ ⟨y,w⟩
    by_cases h : x = y <;> by_cases k : u = w <;>
      simp [M,h,k]
  have hWire (x : Qubits (regularTagWidth n)) (i : Fin 9) : (e x).2.2 (wire i) = x (L.report i) := rfl
  have hZero (x : Qubits (regularTagWidth n)) :
      (∀ i, (e x).2.2 (wire i) = false) ↔ x ∘ L.report = (fun _ => false) := by
    simp only [hWire]
    exact ⟨funext,fun h i => congrFun h i⟩
  change (M * retainedReportDensity v (Matrix.vecMulVec ψ (star φ)) * M).submatrix e e = _
  rw [hM]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,on,hZero,retainedReportDensity,Matrix.vecMulVec_apply,
    Pi.star_apply,resetMarkedReport,reportSlice]
  by_cases hx : x ∘ L.report = (fun _ => false) <;> by_cases hy : y ∘ L.report = (fun _ => false) <;>
    simp [L,hx,hy,e]

private noncomputable def chartReadLinear {m : ℕ} (on : Qubits m → Prop) [DecidablePred on] :
    QState m →ₗ[ℂ] QState m where
  toFun ψ x := if on x then ψ x else 0
  map_add' ψ φ := by
    funext x
    by_cases hx : on x <;> simp [hx]
  map_smul' c ψ := by
    funext x
    by_cases hx : on x <;> simp [hx]

private theorem chartReadLinear_apply {m : ℕ} (on : Qubits m → Prop) [DecidablePred on]
    (ψ : QState m) (x : Qubits m) : chartReadLinear on ψ x = if on x then ψ x else 0 := rfl

/-- The second reply acts on the reentered original core with the
whole retained chart as live reference. The actual raw reply is a
projected output of the original second prover stage. -/
noncomputable def nativeMarkedSecondLinear {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (raw : Qubits B.outW.length) :
    QState (regularTagWidth n) →ₗ[ℂ] QState (regularTagWidth n) :=
  let word := inverseNativeCircuit (nativeMarkedExtraction B anchor) ++
    Steane.embedCircuit (regularTagInputWire n) (B.nativeResponse message)
  let matchesReport (x : Qubits (regularTagWidth n)) :=
    ∀ j : Fin B.outW.length, x (regularTagInputWire n (B.outW.get j)) = raw j
  (chartReadLinear matchesReport).comp (nativeCircuitLinear word)

theorem nativeMarkedSecondLinear_apply {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (raw : Qubits B.outW.length) (ψ : QState (regularTagWidth n)) :
    nativeMarkedSecondLinear B anchor message raw ψ =
      nativeChartResponse (regularTagInputWire n) B message (runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor)) ψ) raw := by
  funext x
  let inverse := inverseNativeCircuit (nativeMarkedExtraction B anchor)
  let next := Steane.embedCircuit (regularTagInputWire n) (B.nativeResponse message)
  have hAppend : runLayered (inverse ++ next) ψ = runLayered next (runLayered inverse ψ) := List.foldl_append ..
  simp only [nativeMarkedSecondLinear,LinearMap.comp_apply,chartReadLinear_apply,nativeCircuitLinear_apply,
    nativeChartResponse_apply,hAppend,inverse,next]

/-- After selecting a measured reconstructed label, the original
second raw reply is the same linear continuation of the signed
retained operator on both sides. No first report or quantum reference
is measured again by this operator. -/
theorem nativeMarkedRoundBranch_cross_second {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active left right : Bool) (selected : MarkedContinuationSetting)
    (message : Str) (label : Qubits 9) (raw : Qubits B.outW.length) (ψ φ : QState n) :
    let lv := MarkedKeepLayout.signedBranch B anchor decoded active left ψ
    let rv := MarkedKeepLayout.signedBranch B anchor decoded active right φ
    let X := nativeWordChannel (selected.word n) (Matrix.vecMulVec lv (star rv))
    let e := retainedLayoutBasis n
    let T := (nativeMarkedSecondLinear B anchor message raw).toMatrix'
    Matrix.vecMulVec
      (nativeMarkedRoundBranch B anchor decoded active left selected message label raw ψ)
      (star (nativeMarkedRoundBranch B anchor decoded active right selected message label raw φ)) =
      T * ((markedAnswerRead label X).submatrix e e) * Tᴴ := by
  intro lv rv X e T
  have hRunL : nativeMarkedRoundBranch B anchor decoded active left selected message label raw ψ =
      T *ᵥ resetMarkedReport label (runLayered (selected.word n) lv) := by
    unfold T
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeMarkedSecondLinear_apply]
    rfl
  have hRunR : nativeMarkedRoundBranch B anchor decoded active right selected message label raw φ =
      T *ᵥ resetMarkedReport label (runLayered (selected.word n) rv) := by
    unfold T
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeMarkedSecondLinear_apply]
    rfl
  unfold X
  rw [nativeWordChannel_dyad,markedReportReset_dyad,hRunL,hRunR,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

end QSampVerif.HNTest.NativeLabel
