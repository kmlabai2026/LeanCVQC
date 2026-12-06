import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPackedFactor

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape originalDecoderPadMatrix
  originalDecoderPackedInput originalDecoderLiteralReadPath originalDecoderFullSyndromePrepare
  originalDecoderArbitrarySyndromeInput originalDecoderRetainedPad runThreeBlockCnot
  runThreeBlockCnotKeys outerDecoderGates

/-- The packed physical decoder amplitude after the inverse CNOTs,
with the actual fresh Hadamard reports still carried. -/
private noncomputable def arbitraryCipherPacked {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (p : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → R → ℂ) : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0 → ℂ :=
  originalDecoderPackedInput fun a b r =>
    applyRegisterPads π k (runThreeBlockCnot outerDecoderGates ψ) a r *
      ∏ j : Fin 11, encryptedHadamardResource v π (p j).1 (p j).2 (b j).1 (b j).2

private theorem originalDecoderPackedInput_originalSupplies {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (p : DecoderPairKeys v)
    (D : RegisterBasis v 42 → R → ℂ) :
    let meas j := (k (decoderHData j),(p j).1)
    let rem : OriginalDecoderOutsidePads v := (fun i => k i.val,fun j => (p j).2)
    let T := originalDecoderRetainedPad π rem (1 : Matrix R R ℂ)
    let θ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
      D a r * ∏ j : Fin 11, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
    let actual (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads π k D a r *
        ∏ j : Fin 11, encryptedHadamardResource v π (p j).1 (p j).2 (b j).1 (b j).2
    originalDecoderPackedInput actual = originalDecoderPadMatrix π meas T 0 *ᵥ originalDecoderPackedInput θ := by
  intro meas rem T θ actual
  have h := originalDecoderPackedInput_applyPads π k p (1 : Matrix R R ℂ) θ
  dsimp only at h
  have hEncrypted :
      (fun a (b : Fin 11 → BellRecord v) (r : R) =>
        applyRegisterPads π k (fun d => encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2)
          (fun l => (1 : Matrix R R ℂ) *ᵥ θ d l) b) a r) = actual := by
    funext a b r
    simp only [Matrix.one_mulVec,θ,actual]
    rw [registerPads_explicit,originalDecoderEncryptHadamardPairs π p,← mul_assoc,← registerPads_explicit]
  rw [hEncrypted] at h
  dsimp only [meas,T,rem]
  exact h

private theorem originalDecoderPackedInput_arbitrary_pads {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (p : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → R → ℂ) :
    let meas j := (k (decoderHData j),(p j).1)
    let rem : OriginalDecoderOutsidePads v := (fun i => k i.val,fun j => (p j).2)
    let T := originalDecoderRetainedPad π rem (1 : Matrix R R ℂ)
    arbitraryCipherPacked π k p ψ = originalDecoderPadMatrix π meas T 0 *ᵥ originalDecoderClearPacked ψ := by
  unfold arbitraryCipherPacked originalDecoderClearPacked
  exact originalDecoderPackedInput_originalSupplies π k p (runThreeBlockCnot outerDecoderGates ψ)

attribute [local irreducible] originalDecoderClearPacked arbitraryCipherPacked

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)

/-- The arbitrary packed amplitude in the ordered eleven-pair chart
used by the original decoder measurements. -/
noncomputable def originalDecoderClearRows (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (b : Fin 11 → BellRecord v) (r : P.OriginalDecoderRetainedBasis node member) : ℂ :=
  originalDecoderClearPacked ψ (b ∘ Subtype.val,r)

attribute [local irreducible] originalDecoderClearRows

/-- For arbitrary coherent data, the original physical inverse-CNOT
chart carries the exact input pad frames and actual fresh H endpoints
to the standard chronological eleven-read decoder chart. -/
theorem originalDecoderFullSyndromePrepare_arbitraryInput
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (I : Fintype (OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0)) :
    let k' := runThreeBlockCnotKeys outerDecoderGates k
    let meas (j : Fin 11) := (k' (decoderHData j),(fresh j).1)
    let rest : OriginalDecoderOutsidePads v := (fun i => k' i.val,fun j => (fresh j).2)
    let T := originalDecoderRetainedPad π rest (1 : Matrix (P.OriginalDecoderExternalReference node member) (P.OriginalDecoderExternalReference node member) ℂ)
    let B := OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0
    P.originalDecoderFullSyndromePrepare node member *ᵥ
        P.originalDecoderArbitrarySyndromeInput node member π k fresh ψ =
      @Matrix.mulVec B B ℂ _ I (originalDecoderPadMatrix π meas T 0) (originalDecoderClearPacked ψ) := by
  intro k' meas rest T B
  have hPhys : P.originalDecoderFullSyndromePrepare node member *ᵥ
      P.originalDecoderArbitrarySyndromeInput node member π k fresh ψ = arbitraryCipherPacked π k' fresh ψ := by
    unfold arbitraryCipherPacked
    exact P.originalDecoderFullSyndromePrepare_arbitraryPacked node member π k fresh ψ
  rw [hPhys]
  let J : Fintype B := decoderDefaultFintype (v := v) (R := P.OriginalDecoderExternalReference node member)
  let G : Matrix B B ℂ := originalDecoderPadMatrix π meas T 0
  let ξ : B → ℂ := originalDecoderClearPacked ψ
  change arbitraryCipherPacked π k' fresh ψ = @Matrix.mulVec B B ℂ _ I G ξ
  have h : arbitraryCipherPacked π k' fresh ψ = @Matrix.mulVec B B ℂ _ J G ξ := by
    have h := originalDecoderPackedInput_arbitrary_pads (R := P.OriginalDecoderExternalReference node member) π k' fresh ψ
    dsimp only at h
    dsimp only [B,J,decoderDefaultFintype,G,ξ,meas,T,rest]
    exact h
  let goal (F₀ : Fintype B) := arbitraryCipherPacked π k' fresh ψ = @Matrix.mulVec B B ℂ _ F₀ G ξ
  have hInstances : J = I := Subsingleton.elim J I
  change goal I
  exact Eq.mp (congrArg goal hInstances) h

/-- The complete original decoder consumes its own independent key fiber
on arbitrary retained data. Its actual complete ciphertext replies are
the same common outer operators as in the zero- or one-bad case. -/
theorem originalDecoderFullSyndromeArbitraryDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v) (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (P.Input node member) ℂ) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (q : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm q,o)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator step msg raw
    let G' := J*G*Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.OriginalDecoderExternalReference node member) (P.OriginalDecoderExternalReference node member) ℂ)
    let φ := P.originalDecoderClearRows node member ψ
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ q : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 q
        (amplitudeDensity (J *ᵥ (G *ᵥ P.originalDecoderArbitrarySyndromeInput node member π (key q).1 (key q).2 ψ)))) =
      ∑ q : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape q) φ
          (originalDecoderDirectOuter cap F π decoded q G' * T) := by
  intro m path key W J G' T φ
  let E := originalDecoderPadTape v
  let pad (q : OriginalDecoderPauliTape v) := originalDecoderPadMatrix π (E.symm q) T 0
  let χ (x : OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0) :=
    φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  have hχ : originalDecoderClearPacked ψ = χ := by
    funext x
    unfold χ φ originalDecoderClearRows
    congr 1
  have hBranch (q : OriginalDecoderPauliTape v) :
      J *ᵥ (G *ᵥ P.originalDecoderArbitrarySyndromeInput node member π (key q).1 (key q).2 ψ) =
      G' *ᵥ (pad q *ᵥ χ) := by
    let ξ := P.originalDecoderArbitrarySyndromeInput node member π (key q).1 (key q).2 ψ
    have hPrep := P.originalDecoderFullSyndromePrepare_arbitraryInput node member π (key q).1 (key q).2 ψ inferInstance
    dsimp only at hPrep
    have hkey : originalDecoderSplitInputPads v ((key q).1,(key q).2) = (E.symm q,o) :=
      (originalDecoderSplitInputPads v).apply_symm_apply (E.symm q,o)
    have hSplit := originalDecoderSplitInputPads_apply (key q).1 (key q).2
    dsimp only at hSplit
    rw [hkey] at hSplit
    let k' := runThreeBlockCnotKeys outerDecoderGates (key q).1
    have hSpent : (fun g => (k' (decoderHData g),((key q).2 g).1)) = E.symm q :=
      (congrArg Prod.fst hSplit).symm
    have hKept : ((fun i => k' i.val),fun g => ((key q).2 g).2) = o :=
      (congrArg Prod.snd hSplit).symm
    rw [hSpent,hKept,hχ] at hPrep
    have h := P.originalDecoderFullSyndromeResponse_factor node member step msg raw G ξ
    change J *ᵥ (G *ᵥ ξ) = G' *ᵥ (W *ᵥ ξ) at h
    exact h.trans (congrArg (fun u => G' *ᵥ u) hPrep)
  simp only [hBranch]
  have h := originalDecoderLiteralLayer_completeDensity (Ref := P.OriginalDecoderRetainedBasis node member) π cap F decoded T G' φ
  dsimp only at h
  exact h

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
