import Theorems.Lem_QSampVerif_NativePacketPauliTwirl
import Theorems.Lem_QSampVerif_CCZNativePlacedTrapRejection
import Theorems.Lem_QSampVerif_CCZNativeClearSteps
import Theorems.Lem_QSampVerif_CCZNativeRawTable
import Theorems.Lem_QSampVerif_NativeAuthenticatedBellReply
import Theorems.Lem_QSampVerif_CCZNativePlacedTransport
import Theorems.Lem_QSampVerif_CCZNativeUseIsometry
import Theorems.Lem_QSampVerif_CCZNativeGroupedLogical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation TriorthogonalCCZ
open scoped Matrix Kronecker Classical

private abbrev TargetCCZGroupWord (v : ℕ) (s : Fin 10) :=
  NativeMeasuredWord ((nativeUseLayerGroup s).width v)

/-- The actual authenticated input of a single addressed CCZ cut,
including its original loaded resources and all surviving registers. -/
noncomputable def targetCCZPauliPlainInput {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    TargetCCZGroupWord v s × NativeUseRegister v split tracks s.succ Ref → ℂ :=
  nativeUsePlacedDecodedPrepare v split tracks π s b *ᵥ nativeUseClearBoundary v split tracks b s.castSucc ψ

/-- All ten CCZ cuts of the native Pauli expansion have the exact
decoded working-register action at their original chronological
positions. The same ciphertext operator can act on the entire survivor
and retain every original raw reply. -/
theorem targetCCZNativePauli_lowWeight {Ref B : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (q : TargetCCZGroupWord v s × TargetCCZGroupWord v s) (y : TargetCCZGroupWord v s)
    (hY : y ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup s) q)
    (F : (TargetCCZGroupWord v s × TargetCCZGroupWord v s) →
      Matrix B (NativeUseRegister v split tracks s.succ Ref) ℂ) :
    retainedDecodedPauliBranch F y q *ᵥ targetCCZPauliPlainInput v split tracks π b s ψ =
      (PauliBinary.sign (q.2 ⬝ᵥ (y+q.1)) * nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) q y) •
        (F q *ᵥ nativeUseClearBoundary v split tracks b s.succ (nativeUseGroupedLogicalStep b s ψ)) := by
  rw [nativePacketDecodedPauliBranch_apply]
  have h := nativeUseClearStep v split tracks π b s ψ q y hY hLow
  have hRow : (fun r => targetCCZPauliPlainInput v split tracks π b s ψ (y+q.1,r)) =
      nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) q y •
        nativeUseClearBoundary v split tracks b s.succ (nativeUseGroupedLogicalStep b s ψ) := by
    rw [← h]
    funext r
    exact (@nativeMeasuredWordSlice_mulVec _ (NativeUseRegister v split tracks s.succ Ref)
      _ instDecidableEqProd _ _ _).symm
  rw [hRow,Matrix.mulVec_smul,smul_smul]

/-- Every measured trap in the ten-cut CCZ schedule is a genuine zero
of the native Pauli coefficient's accepted plaintext row. Arbitrary
ciphertext operators and full raw transcript retention preserve it. -/
theorem targetCCZNativePauli_trapZero {Ref B : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (q : TargetCCZGroupWord v s × TargetCCZGroupWord v s) (y : TargetCCZGroupWord v s)
    (hY : y ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) q)
    (F : (TargetCCZGroupWord v s × TargetCCZGroupWord v s) →
      Matrix B (NativeUseRegister v split tracks s.succ Ref) ℂ) :
    retainedDecodedPauliBranch F y q *ᵥ targetCCZPauliPlainInput v split tracks π b s ψ = 0 := by
  rw [nativePacketDecodedPauliBranch_apply]
  have h := nativeUseClearStep_trap_zero v split tracks π b s ψ q y hY hTrap
  have hRow : (fun r => targetCCZPauliPlainInput v split tracks π b s ψ (y+q.1,r)) = 0 := by
    rw [← h]
    funext r
    exact (@nativeMeasuredWordSlice_mulVec _ (NativeUseRegister v split tracks s.succ Ref)
      _ instDecidableEqProd _ _ _).symm
  rw [hRow,Matrix.mulVec_zero,smul_zero]

/-- Insert the original clipped reply in the H, controlled-Bell, or direct
slot used by this grouped CCZ decoder. Other reply slots are immaterial
at the selected cut. -/
def targetCCZGroupRawRecord (v : ℕ) (g : NativeUseGroup) (raw : Str) : UseRawRecord v :=
  match g with
  | .hadamard _ => (fun _ => nativeBellRawPair (pairs := 1) (fun i => raw.getD i.val false) 0,default)
  | .controlled _ => (default,(fun _ j => nativeBellRawPair (pairs := 8) (fun i => raw.getD i.val false) j),default)
  | .direct _ => (default,default,fun _ => nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0)

/-- The physical measured word of an arbitrary native prover reply at
this original CCZ cut, using the actual clipped report prefix. -/
def targetCCZGroupNativeSelector (v : ℕ) (g : NativeUseGroup) (cap : ℕ) {reports : ℕ} (raw : Qubits reports) :
    NativeMeasuredWord (g.width v) :=
  nativeUseRawGroupEquiv v (targetCCZGroupRawRecord v g ((List.ofFn raw).take cap)) g

private def targetCCZOriginalWordPads (v : ℕ) (g : NativeUseGroup) :
    g.measuredPads v ≃ NativeMeasuredWord (g.width v) × NativeMeasuredWord (g.width v) :=
  match g with
  | .hadamard _ =>
    let e := (Equiv.funUnique (Fin 1) (Pad (Positions v))).symm
    (e.prodCongr e).trans (physicalBellPadEquiv v 1)
  | .controlled _ => physicalBellPadEquiv v 8
  | .direct d => directWordPadEquiv v (if d = 0 then .x else .z)

private theorem targetCCZOriginalWordPads_apply (v : ℕ) (g : NativeUseGroup) (p : g.measuredPads v) :
    targetCCZOriginalWordPads v g p = g.physicalWordPad v p := by
  cases g with
  | hadamard h => exact physicalBellPadEquiv_apply v 1 (fun _ => p.1) (fun _ => p.2)
  | controlled c => exact physicalBellPadEquiv_apply v 8 p.1 p.2
  | direct d => rfl

theorem targetCCZGroupNativeSelector_accept {reports : ℕ} (v cap : ℕ) (g : NativeUseGroup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Qubits reports) (b : UseDecodedRecord) (p : g.measuredPads v) :
    targetCCZGroupNativeSelector v g cap raw + (g.physicalWordPad v p).1 ∈ nativeUseGroupAcceptSet v π b g ↔
      g.verifierAccepts v π (targetCCZGroupRawRecord v g ((List.ofFn raw).take cap)) b p := by
  let record := targetCCZGroupRawRecord v g ((List.ofFn raw).take cap)
  let cut := loadedNativeUseRound (Out := Unit) (Ref := Unit) v split tracks π g record b 0
  have hAccept := loadedNativeUseRound_accept (Out := Unit) (Ref := Unit) v split tracks π g record b 0 p
  change cut.raw + (g.physicalWordPad v p).1 ∈ cut.accept cut.raw ↔ _ at hAccept
  have hAt : cut.raw = targetCCZGroupNativeSelector v g cap raw := by
    cases g <;> rfl
  rw [show cut.accept cut.raw = nativeUseGroupAcceptSet v π b g from
    loadedNativeUseRound_acceptSet v split tracks π b record g 0 cut.raw,hAt] at hAccept
  exact hAccept

/-- For each literal CCZ cut and original clipped raw report, averaging
the actual original measured masks gives the native diagonal form. The
guard uses the complete original verifier reply width. -/
theorem targetCCZNativeRaw_twirl {n : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (v cap : ℕ) (g : NativeUseGroup) (s : RoundStep n) (msg : Str) (raw : Qubits s.outW.length)
    (hWidth : g.width v ≤ ((List.ofFn raw).take cap).length)
    (chart : NativeMeasuredWord (g.width v) × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord (g.width v) × A) (NativeMeasuredWord (g.width v) × C) ℂ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord)
    (τ : Matrix (NativeMeasuredWord (g.width v) × C) (NativeMeasuredWord (g.width v) × C) ℂ) :
    let W := NativeMeasuredWord (g.width v)
    let original := (targetCCZOriginalWordPads v g).symm
    let record := targetCCZGroupRawRecord v g ((List.ofFn raw).take cap)
    let accept := nativeUseGroupAcceptSet v π b g
    let M := nativePacketRawRound s (targetCCZGroupNativeSelector v g cap) msg chart raw * K
    let outer := answerOperator s msg raw * K.submatrix chart.symm id
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W,
      if g.width v ≤ ((List.ofFn raw).take cap).length ∧ g.verifierAccepts v π record b (original p) then
        let B : Matrix (Qubits n) (W × C) ℂ := outer * nativePacketInputPad p
        B * τ * Bᴴ
      else 0) =
    ∑ q : W × W, ∑ y ∈ accept,
      let R := retainedDecodedPauliBranch (measuredPauliCoeff M) y q
      R * τ * Rᴴ := by
  intro W original record accept M outer
  have hc (p : W × W) : targetCCZGroupNativeSelector v g cap raw+p.1 ∈ accept ↔
      g.verifierAccepts v π record b (original p) := by
    have h := targetCCZGroupNativeSelector_accept v cap g split tracks π raw b (original p)
    have hp : g.physicalWordPad v (original p) = p := by
      rw [← targetCCZOriginalWordPads_apply]
      exact (targetCCZOriginalWordPads v g).apply_symm_apply _
    rw [hp] at h
    exact h
  simp only [hWidth,true_and,← hc]
  exact nativePacketRawRound_originalPad_twirl s (targetCCZGroupNativeSelector v g cap) msg chart K raw accept τ

private theorem targetCCZ_nativePacketInputPad_tensor {w : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : NativeMeasuredWord w × NativeMeasuredWord w) (S : Matrix R R ℂ) :
    nativePacketInputPad p * ((1 : Matrix (NativeMeasuredWord w) (NativeMeasuredWord w) ℂ) ⊗ₖ S) =
      wordPadMatrix p ⊗ₖ S := by
  have h : nativePacketInputPad p = wordPadMatrix p ⊗ₖ (1 : Matrix R R ℂ) := by
    ext x y
    rcases x with ⟨x,r⟩
    rcases y with ⟨y,s⟩
    simp only [nativePacketInputPad,Matrix.of_apply,Matrix.kroneckerMap_apply,wordPadMatrix_entry,Matrix.one_apply]
    by_cases hy : y = x+p.1 <;> by_cases hs : r = s <;> simp [Prod.ext_iff,hy,hs,eq_comm]

  rw [h,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

/-- The ten actual CCZ cuts satisfy the pad transport used by the
arbitrary-native chronological replay. The measured pad and the next
live/retired pads all come from the original invocation's tape. -/
theorem targetCCZNativePauli_originalPad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (s : Fin 10)
    (ψ : NativeUseRegister v split tracks s.castSucc Ref → ℂ) :
    let g := nativeUseLayerGroup s
    let key := g.physicalWordPad v (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p) g)
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tracks s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tracks π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tracks π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tracks π p b s.succ T
    ∃ phase : ZMod 2, P₀ *ᵥ ψ = PauliBinary.sign phase •
      (Wᴴ *ᵥ (nativePacketInputPad key *ᵥ
        (((1 : Matrix (TargetCCZGroupWord v s) (TargetCCZGroupWord v s) ℂ) ⊗ₖ P₁) *ᵥ (U *ᵥ ψ)))) := by
  intro g key W U P₀ P₁
  obtain ⟨phase,hPhase⟩ := nativeUsePlaced_pad_transport v split tracks π p b T s
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at hPhase
  let C₀ := NativeUseRegister v split tracks s.castSucc Ref
  let C₁ := NativeUseRegister v split tracks s.succ Ref
  let _ : DecidableEq C₀ := instDecidableEqProd
  let W' : Matrix (TargetCCZGroupWord v s × C₁) C₀ ℂ := W
  let U' : Matrix (TargetCCZGroupWord v s × C₁) C₀ ℂ := U
  have hU : W'ᴴ * W' = (1 : Matrix C₀ C₀ ℂ) := (nativeUsePlacedPrepare_unitary (Ref := Ref) v split tracks s).1
  let S : Matrix (TargetCCZGroupWord v s × C₁) (TargetCCZGroupWord v s × C₁) ℂ :=
    (1 : Matrix (TargetCCZGroupWord v s) (TargetCCZGroupWord v s) ℂ) ⊗ₖ P₁
  let key' : TargetCCZGroupWord v s × TargetCCZGroupWord v s := key
  have hP : nativePacketInputPad key' * S = wordPadMatrix key' ⊗ₖ P₁ :=
    targetCCZ_nativePacketInputPad_tensor key' P₁
  have hMatrix : P₀ = PauliBinary.sign phase •
      (W'ᴴ * ((nativePacketInputPad key' * S) * U')) := by
    rw [hP]
    calc
      _ = W'ᴴ * (W' * P₀) := by rw [← Matrix.mul_assoc,hU,Matrix.one_mul]
      _ = _ := by
        have hh : W' * P₀ = PauliBinary.sign phase • ((wordPadMatrix key' ⊗ₖ P₁) * U') := hPhase
        rw [hh,Matrix.mul_smul]
  exact ⟨phase,by rw [hMatrix,Matrix.smul_mulVec]; simp only [← Matrix.mulVec_mulVec,S,key',W',U']⟩

/-- The under-pad rows from the native Pauli expansion, in the literal
ten-cut chronological order of one original CCZ injection. -/
noncomputable def targetCCZPauliPlainTrajectory {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (ψ : Qubits 6 → Ref → ℂ)
    (q : ∀ s : Fin 10, TargetCCZGroupWord v s × TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, TargetCCZGroupWord v s) :
    (s : Fin 11) → NativeUseRegister v split tracks s Ref → ℂ :=
  Fin.induction (motive := fun s => NativeUseRegister v split tracks s Ref → ℂ)
    (nativeUseClearBoundary v split tracks b 0 ψ) (fun s u =>
      @measuredWordSlice _ (NativeUseRegister v split tracks s.succ Ref) instDecidableEqProd (y s+(q s).1) *ᵥ (nativeUsePlacedDecodedPrepare v split tracks π s b *ᵥ u))

/-- Product of the original scalar gains along one fixed CCZ Pauli row
trajectory, including its strict compatible outcome at each cut. -/
noncomputable def targetCCZPauliTrajectoryCoeff
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : ∀ s : Fin 10, TargetCCZGroupWord v s × TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, TargetCCZGroupWord v s) : Fin 11 → ℂ :=
  Fin.induction (motive := fun _ => ℂ) 1 (fun s c =>
    c * nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) (q s) (y s))

theorem targetCCZPauliPlainTrajectory_eq_prefix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (ψ : Qubits 6 → Ref → ℂ)
    (q : ∀ s : Fin 10, TargetCCZGroupWord v s × TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, TargetCCZGroupWord v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (s : Fin 11) (hLow : ∀ j : Fin 10, j.val < s.val → nativeUseGroupLowWeight v (nativeUseLayerGroup j) (q j)) :
    targetCCZPauliPlainTrajectory v split tracks π b ψ q y s =
      targetCCZPauliTrajectoryCoeff v split tracks π b q y s •
        nativeUseClearBoundary v split tracks b s (nativeUseGroupedLogicalTrajectory b ψ s) := by
  induction s using Fin.induction with
  | zero => simp [targetCCZPauliPlainTrajectory,targetCCZPauliTrajectoryCoeff,nativeUseGroupedLogicalTrajectory]
  | succ s ih =>
    unfold targetCCZPauliPlainTrajectory targetCCZPauliTrajectoryCoeff
    rw [Fin.induction_succ,Fin.induction_succ]
    change @measuredWordSlice _ (NativeUseRegister v split tracks s.succ Ref) instDecidableEqProd (y s+(q s).1) *ᵥ (nativeUsePlacedDecodedPrepare v split tracks π s b *ᵥ
        targetCCZPauliPlainTrajectory v split tracks π b ψ q y s.castSucc) =
      (targetCCZPauliTrajectoryCoeff v split tracks π b q y s.castSucc *
        nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) (q s) (y s)) •
        nativeUseClearBoundary v split tracks b s.succ (nativeUseGroupedLogicalTrajectory b ψ s.succ)
    have hBefore (j : Fin 10) (hj : j.val < s.castSucc.val) :=
      hLow j (show j.val < s.succ.val from Nat.lt_trans hj (Nat.lt_succ_self _))
    rw [ih hBefore,Matrix.mulVec_smul,Matrix.mulVec_smul]
    have hs := nativeUseClearStep v split tracks π b s
      (nativeUseGroupedLogicalTrajectory b ψ s.castSucc) (q s) (y s) (hY s) (hLow s (Nat.lt_succ_self _))
    calc
      _ = targetCCZPauliTrajectoryCoeff v split tracks π b q y s.castSucc •
          (nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) (q s) (y s) •
            nativeUseClearBoundary v split tracks b s.succ
              (nativeUseGroupedLogicalStep b s (nativeUseGroupedLogicalTrajectory b ψ s.castSucc))) :=
        congrArg (targetCCZPauliTrajectoryCoeff v split tracks π b q y s.castSucc • ·) hs
      _ = _ := by rw [smul_smul,nativeUseGroupedLogicalTrajectory_succ]

theorem targetCCZPauliPlainTrajectory_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (ψ : Qubits 6 → Ref → ℂ)
    (q : ∀ s : Fin 10, TargetCCZGroupWord v s × TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, TargetCCZGroupWord v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) (s : Fin 11) :
    targetCCZPauliPlainTrajectory v split tracks π b ψ q y s =
      targetCCZPauliTrajectoryCoeff v split tracks π b q y s •
        nativeUseClearBoundary v split tracks b s (nativeUseGroupedLogicalTrajectory b ψ s) :=
  targetCCZPauliPlainTrajectory_eq_prefix v split tracks π b ψ q y hY s (fun j _ => hLow j)

/-- An actual checked trap on the first high-weight cut kills the
entire original CCZ branch, including every later ciphertext action. -/
theorem targetCCZPauliPlainTrajectory_firstTrapZero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (ψ : Qubits 6 → Ref → ℂ)
    (q : ∀ s : Fin 10, TargetCCZGroupWord v s × TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, TargetCCZGroupWord v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (j : Fin 10) (hLow : ∀ i : Fin 10, i < j → nativeUseGroupLowWeight v (nativeUseLayerGroup i) (q i))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup j) (q j)) (t : Fin 11) (ht : j.val < t.val) :
    targetCCZPauliPlainTrajectory v split tracks π b ψ q y t = 0 := by
  induction t using Fin.induction with
  | zero => exact (Nat.not_lt_zero _ ht).elim
  | succ s ih =>
    unfold targetCCZPauliPlainTrajectory
    rw [Fin.induction_succ]
    change @measuredWordSlice _ (NativeUseRegister v split tracks s.succ Ref) instDecidableEqProd (y s+(q s).1) *ᵥ
      (nativeUsePlacedDecodedPrepare v split tracks π s b *ᵥ targetCCZPauliPlainTrajectory v split tracks π b ψ q y s.castSucc) = 0
    by_cases hs : s = j
    · subst s
      rw [targetCCZPauliPlainTrajectory_eq_prefix v split tracks π b ψ q y hY j.castSucc hLow,
        Matrix.mulVec_smul,Matrix.mulVec_smul]
      exact (congrArg (_ • ·) (nativeUseClearStep_trap_zero v split tracks π b j
        (nativeUseGroupedLogicalTrajectory b ψ j.castSucc) (q j) (y j) (hY j) hTrap)).trans (smul_zero _)
    · have hj : j.val < s.castSucc.val := by
        have hNe : j.val ≠ s.val := fun h => hs ((Fin.ext h).symm)
        change j.val < s.val + 1 at ht
        change j.val < s.val
        omega
      rw [ih hj,Matrix.mulVec_zero,Matrix.mulVec_zero]

/-- All ten accepted low-weight rows preserve the compiled logical CCZ
on arbitrary entangled data. All native row scalars and retired lower
tracks remain in the original survivor coordinates. -/
theorem targetCCZPauliPlainTrajectory_ccz {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (b : UseDecodedRecord) (ψ : Qubits 3 → Ref → ℂ)
    (q : ∀ s : Fin 10, TargetCCZGroupWord v s × TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, TargetCCZGroupWord v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s))
    (a : RegisterBasis v 3) (lower : RegisterBasis v 6) (r : Ref) :
    let initial (x : Qubits 6) (t : Ref) := (magicState (x 0,x 1,x 2) : ℂ) * ψ ![x 3,x 4,x 5] t
    targetCCZPauliPlainTrajectory v split tracks π b initial q y 10 (a,(),lower,r) =
      (targetCCZPauliTrajectoryCoeff v split tracks π b q y 10 * (branchScale : ℂ)) *
        (nativeUseClearLower v tracks 3 lower *
          encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalInstruction (.ccz 0 1 2) ψ) a r) := by
  intro initial
  rw [targetCCZPauliPlainTrajectory_eq v split tracks π b initial q y hY hLow 10]
  rw [Pi.smul_apply,nativeUseClearBoundary_finished,
    nativeUseGroupedLogicalTrajectory_final split tracks π aux b initial]
  have h := nativeHonestUseProgram_logical_ccz split tracks π aux b.2.2 ψ
  change (nativeHonestUseProgram split tracks π aux b.2.2).logical initial = _ at h
  rw [h]
  simp only [encodeRegister,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

end QSampVerif
