import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceReference
import Theorems.Lem_QSampVerif_NativeSourceConjugatedCross
import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutBellOutput

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation
open scoped Matrix Kronecker Classical ComplexOrder

noncomputable section

private abbrev Live (plans : List MBQCCopyPlan) := ∀ i, MBQCOriginalRosterCopyWords plans 0 i
private abbrev SourceCoordinates (r : ℕ) (S : Type*) := (RSPTagVertex r → Bool) × S

theorem liveReference_mapStar {A S : Type*} [Fintype A] [DecidableEq A]
    (Ω : Matrix S S ℂ) : (liveReference A Ω).map star = liveReference A (Ω.map star) := by
  ext ⟨x,s⟩ ⟨y,t⟩
  by_cases h : x = y
  · simp [liveReference, h, map_mul, map_inv₀]
  · simp [liveReference, h]

/-- The fixed minority tape and the literal Bell response act on
exactly the same rectangular source coefficient supplied to the
original graph. Global conjugation acts on the whole coefficient,
including the recorded Bell response. -/
def protocolNativeGraphSourceArm {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (step : Option (RoundStep n)) (cap : ℕ) (log : RSPAttemptLog)
    (conjugate : Bool) (q : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (K : Matrix (Qubits n) (SourceCoordinates r S) ℂ) (a : Outcome step) :
    Matrix (Qubits n) (MBQCOriginalRosterBasis plans (Qubits (r*r-mbqcPlanVertices plans) × S) 0) ℂ :=
  let msg := (rspVerifierTagMessage r log).take cap
  let P := orientationPauliProduct q ⊗ₖ (1 : Matrix S S ℂ)
  let c := (Real.sqrt ((2 : ℝ)^count / (2 : ℝ)^bound) : ℂ)
  let M := responseKraus step msg a * (c • (K * P))
  (if conjugate then M.map star else M).submatrix id (mbqcOriginalSourcePrefixBasis plans hSize S)

/-- The normalized source coefficient on the original graph input,
with the minority Pauli on the ciphertext columns. -/
def protocolNativeGraphSourceEntryCipher {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (conjugate : Bool) (q : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (K : Matrix (Qubits n) (SourceCoordinates r S) ℂ) :
    Matrix (Qubits n) (MBQCOriginalRosterBasis plans (Qubits (r*r-mbqcPlanVertices plans) × S) 0) ℂ :=
  let Q := orientationPauliProduct q ⊗ₖ (1 : Matrix S S ℂ)
  let c := (Real.sqrt ((2 : ℝ)^count / (2 : ℝ)^bound) : ℂ)
  let G := c • (K * Q)
  (if conjugate then G.map star else G).submatrix id (mbqcOriginalSourcePrefixBasis plans hSize S)

theorem protocolNativeGraphSourceEntryCipher_zero {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (conjugate : Bool) (q : RSPTagVertex r → Fin 4) (count bound : ℕ) :
    protocolNativeGraphSourceEntryCipher (S := S) (n := n) plans hSize conjugate q count bound 0 = 0 := by
  cases conjugate <;> simp [protocolNativeGraphSourceEntryCipher]

/-- The Bell Kraus acts on the original prover wires to the left of
the normalized source coefficient. -/
theorem protocolNativeGraphSourceArm_leftMul {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (step : Option (RoundStep n)) (cap : ℕ) (log : RSPAttemptLog)
    (conjugate : Bool) (q : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (K : Matrix (Qubits n) (SourceCoordinates r S) ℂ) (a : Outcome step) :
    let H := responseKraus step ((rspVerifierTagMessage r log).take cap) a
    protocolNativeGraphSourceArm plans hSize step cap log conjugate q count bound K a =
      (if conjugate then H.map star else H) * protocolNativeGraphSourceEntryCipher plans hSize conjugate q count bound K := by
  intro H
  let F := mbqcOriginalSourcePrefixBasis plans hSize S
  let Q := orientationPauliProduct q ⊗ₖ (1 : Matrix S S ℂ)
  let c := (Real.sqrt ((2 : ℝ)^count / (2 : ℝ)^bound) : ℂ)
  let G := c • (K * Q)
  change (if conjugate then (H * G).map star else H * G).submatrix id F =
    (if conjugate then H.map star else H) * (if conjugate then G.map star else G).submatrix id F
  cases conjugate
  · exact (Matrix.submatrix_mul H G id id F Function.bijective_id).trans
      (congrArg (· * G.submatrix id F) (Matrix.submatrix_id_id H))
  · simp only [if_true,nativeMatrix_mapStar_mul]
    exact (Matrix.submatrix_mul (H.map star) (G.map star) id id F Function.bijective_id).trans
      (congrArg (· * (G.map star).submatrix id F) (Matrix.submatrix_id_id (H.map star)))

private theorem sourceLiveReference_pos {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) : (liveReference A Ω).PosSemidef := by
  unfold liveReference
  apply Matrix.PosSemidef.kronecker _ hΩ
  exact Matrix.PosSemidef.one.smul (RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩)

private theorem minorityCipher_refMass_le {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (K : Matrix (Qubits n) (SourceCoordinates r S) ℂ) :
    let ref := liveReference (RSPTagVertex r → Bool) Ω
    let Q := orientationPauliProduct q ⊗ₖ (1 : Matrix S S ℂ)
    let c := (Real.sqrt ((2 : ℝ)^count / (2 : ℝ)^bound) : ℂ)
    refMass ref (c • (K * Q)) ≤ refMass ref K := by
  intro ref Q c
  have hPauli : Q * ref * Qᴴ = ref :=
    liveReference_unitary (orientationPauliProduct q) (orientationPauliProduct_unitary q) Ω
  have hBase : refMass ref (K * Q) = refMass ref K := by
    unfold refMass
    have h : K * Q * ref * (K * Q)ᴴ = K * (Q * ref * Qᴴ) * Kᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [h,hPauli]
  have hScale : 0 ≤ (2 : ℝ)^count / (2 : ℝ)^bound := by positivity
  have hScaleOne : (2 : ℝ)^count / (2 : ℝ)^bound ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) hCount) (by positivity)
  have hMass : 0 ≤ refMass ref K :=
    (RCLike.nonneg_iff.mp ((sourceLiveReference_pos Ω hΩ).mul_mul_conjTranspose_same K).trace_nonneg).1
  dsimp only [c]
  rw [refMass_real_smul,Real.sq_sqrt hScale,hBase]
  exact mul_le_of_le_one_left hMass hScaleOne

/-- The prover supplying the physical Bell response can be the original
prover or its global conjugate. In either case the same reference
budget bounds the normalized coefficient presented to that prover. -/
theorem protocolNativeGraphSourceEntryCipher_bell_reference {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (step : Option (RoundStep n)) (cap : ℕ) (log : RSPAttemptLog)
    (conjugate : Bool) (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (K : Matrix (Qubits n) (SourceCoordinates r S) ℂ) :
    let Ω' := if conjugate then Ω.map star else Ω
    let ref := liveReference (Live plans) (liveReference (Qubits (r*r-mbqcPlanVertices plans)) Ω')
    let cipher := protocolNativeGraphSourceEntryCipher plans hSize conjugate q count bound K
    (∑ a : Outcome step, if rspTagReplyAccepted r log ((reply step a).take cap) then
      refMass ref (responseKraus step ((rspVerifierTagMessage r log).take cap) a * cipher) else 0) ≤
      refMass (liveReference (RSPTagVertex r → Bool) Ω) K := by
  intro Ω' ref cipher
  let Q := orientationPauliProduct q ⊗ₖ (1 : Matrix S S ℂ)
  let G := (Real.sqrt ((2 : ℝ)^count / (2 : ℝ)^bound) : ℂ) • (K * Q)
  have hΩ' : Ω'.PosSemidef := by
    cases conjugate
    · exact hΩ
    · change (Ω.map star).PosSemidef
      have hStar : Ω.map star = Ωᵀ := by
        ext i j
        exact congrArg (fun M : Matrix S S ℂ => M j i) hΩ.1.eq
      exact hStar ▸ hΩ.transpose
  have hRef : ref.PosSemidef := sourceLiveReference_pos _ (sourceLiveReference_pos Ω' hΩ')
  refine (originalBell_referenceMass_le step cap log ref hRef cipher).trans ?_
  change refMass ref ((if conjugate then G.map star else G).submatrix id
    (mbqcOriginalSourcePrefixBasis plans hSize S)) ≤ _
  rw [mbqcOriginalSourcePrefixBasis_refMass plans hSize Ω']
  cases conjugate
  · exact minorityCipher_refMass_le q hCount Ω hΩ K
  · change refMass (liveReference (RSPTagVertex r → Bool) (Ω.map star)) (G.map star) ≤ _
    rw [← liveReference_mapStar,refMass_conjugated_branch]
    have hStar : (G.map star).map star = G := Matrix.ext fun i j => star_star (G i j)
    rw [hStar]
    exact minorityCipher_refMass_le q hCount Ω hΩ K

/-- Sum over actual original Bell raw outcomes after the parity guard.
Moving the minority Pauli and its square-root factor into the graph
coefficient preserves the source bound in either majority sector. -/
theorem protocolNativeGraphSourceArm_reference {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (step : Option (RoundStep n)) (cap : ℕ) (log : RSPAttemptLog)
    (conjugate : Bool) (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (K : Matrix (Qubits n) (SourceCoordinates r S) ℂ) :
    let Ω' := if conjugate then Ω.map star else Ω
    let ref := liveReference (Live plans) (liveReference (Qubits (r*r-mbqcPlanVertices plans)) Ω')
    (∑ a : Outcome step, if rspTagReplyAccepted r log ((reply step a).take cap) then
      refMass ref (protocolNativeGraphSourceArm plans hSize step cap log conjugate q count bound K a) else 0) ≤
      refMass (liveReference (RSPTagVertex r → Bool) Ω) K := by
  intro Ω' ref
  let coord := RSPTagVertex r → Bool
  let old := liveReference coord Ω
  let msg := (rspVerifierTagMessage r log).take cap
  let P := orientationPauliProduct q ⊗ₖ (1 : Matrix S S ℂ)
  let s : ℝ := (2 : ℝ)^count / (2 : ℝ)^bound
  let G := (Real.sqrt s : ℂ) • (K * P)
  have hOld : old.PosSemidef := sourceLiveReference_pos Ω hΩ
  have hTransport (a : Outcome step) :
      refMass ref (protocolNativeGraphSourceArm plans hSize step cap log conjugate q count bound K a) =
        refMass old (responseKraus step msg a * G) := by
    let M := responseKraus step msg a * G
    change refMass ref ((if conjugate then M.map star else M).submatrix id
      (mbqcOriginalSourcePrefixBasis plans hSize S)) = refMass old M
    rw [mbqcOriginalSourcePrefixBasis_refMass plans hSize Ω']
    cases conjugate
    · rfl
    · change refMass (liveReference coord (Ω.map star)) (M.map star) = refMass old M
      rw [← liveReference_mapStar,refMass_conjugated_branch]
      exact congrArg (refMass old) (Matrix.ext fun i j => star_star (M i j))
  have hEnd : refMass old G ≤ refMass old K := minorityCipher_refMass_le q hCount Ω hΩ K
  simpa only [hTransport] using (originalBell_referenceMass_le step cap log old hOld G).trans hEnd

end

end QSampVerif.HNTest.NativeMeasurement
