import Theorems.Lem_QSampVerif_TriorthogonalHonestSyndromeRead
import Theorems.Lem_QSampVerif_TriorthogonalHonestRetained

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary
open scoped Matrix Classical

/-- The preparation specified in Section 10 supplies five plus and nine zero
states for each of the three outer-code registers. -/
noncomputable def initializeThreeOuterBlocks {Ref : Type*} (η : Ref → ℂ)
    (p : Blocks Physical) (r : Ref) : ℂ :=
  if (decoderZeros p.1,decoderZeros p.2.1,decoderZeros p.2.2) = 0 then
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^15 * η r else 0

private noncomputable def outerPlusLogical {Ref : Type*} (η : Ref → ℂ) (_ : Blocks Logical) (r : Ref) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η r

/-- All three literal authenticated CNOT encoders take the supplied plus/zero
tensor to the three correctly initialized outer codespaces. -/
theorem prepareThreeOuterCipher {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42)
    (η : Ref → ℂ) :
    runThreeBlockCnot outerEncoderGates (encodeRegister v 42 π k
      (fun a r => initializeThreeOuterBlocks η (transversalBasis a) r)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates k)
        (fun a r => encodeThree (outerPlusLogical η) (transversalBasis a) r) := by
  refine (runThreeBlockCnot_encoder π k (initializeThreeOuterBlocks η)).trans ?_
  apply congrArg (encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates k))
  funext a r
  let p := transversalBasis a
  let q : Blocks Physical := (p.1 ᵥ* decoderMatrix,p.2.1 ᵥ* decoderMatrix,p.2.2 ᵥ* decoderMatrix)
  have h : encodeThree (outerPlusLogical η)
        (q.1 ᵥ* encoderMatrix,q.2.1 ᵥ* encoderMatrix,q.2.2 ᵥ* encoderMatrix) r =
      if (decoderZeros q.1,decoderZeros q.2.1,decoderZeros q.2.2) = 0 then
        ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ)^3) * outerPlusLogical η (decoderLogicals q.1,decoderLogicals q.2.1,decoderLogicals q.2.2) r
      else 0 := decoderPullback_encodeThree (outerPlusLogical η) q r
  dsimp only [q] at h
  simp only [Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one] at h
  have hScale : ((Real.sqrt 8)⁻¹ : ℝ) = ((Real.sqrt 2)⁻¹)^3 := by
    have hs : Real.sqrt 8 = Real.sqrt 2^3 := by
      rw [show (8 : ℝ) = 2*2*2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2*2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hs, inv_pow]
  change initializeThreeOuterBlocks η q r = encodeThree (outerPlusLogical η) p r
  rw [h]
  unfold initializeThreeOuterBlocks outerPlusLogical
  dsimp only [q]
  rw [hScale, Complex.ofReal_pow]
  split <;> ring

private theorem runAddressedCipher_smul {G Ref : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (c : ℂ) (f : RegisterBasis v n → Ref → ℂ) :
    runAddressedCnotCipher address gates (c • f) = c • runAddressedCnotCipher address gates f := by
  induction gates generalizing f with
  | nil => rfl
  | cons g gs ih =>
    have hs : physicalCNOTAt (address g) (c • f) = c • physicalCNOTAt (address g) f := rfl
    change runAddressedCnotCipher address gs (physicalCNOTAt (address g) (c • f)) =
      c • runAddressedCnotCipher address gs (physicalCNOTAt (address g) f)
    rw [hs, ih]

private theorem runSyndromeRead_smul {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (aux : SyndromeRegisters (Pad (Positions v))) (f : RegisterBasis v 42 → Ref → ℂ)
    (raw : SyndromeRegisters (Report v)) (c : ℂ) :
    physicalSyndromeRead (runSyndromeCipher (appendSyndromeCipher π aux (c • f))) raw =
      c • physicalSyndromeRead (runSyndromeCipher (appendSyndromeCipher π aux f)) raw := by
  have ha : appendSyndromeCipher π aux (c • f) = c • appendSyndromeCipher π aux f := by
    funext x r
    simp only [appendSyndromeCipher, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ha]
  unfold runSyndromeCipher
  rw [runAddressedCipher_smul, runAddressedCipher_smul]
  funext a r
  simp only [physicalSyndromeRead, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem honestSyndromeStep_smul {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (aux : SyndromeRegisters (Pad (Positions v))) (key : RegisterKeys v 42)
    (f : RegisterBasis v 42 → Ref → ℂ) (raw : SyndromeRegisters (Report v)) (c : ℂ) :
    honestSyndromeStep π aux key (c • f) raw =
      (honestSyndromeStep π aux key f raw).map (fun b => (b.1,c • b.2)) := by
  unfold honestSyndromeStep
  dsimp only
  split
  · rw [runSyndromeRead_smul]
    rfl
  · rfl

private theorem runThreeBlockCipher_smul {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (c : ℂ) (f : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot gs (c • f) = c • runThreeBlockCnot gs f := by
  let address (r : Fin 3) (g : OuterCnot) := CCZInjection.useAddressPair
    (transversalAddress g.1.1 r) (transversalAddress g.1.2 r)
    (fun h => g.2 (congrArg (fun q : Fin 3 × Fin 14 => q.2) (finProdFinEquiv.injective h)))
  change runAddressedCnotCipher (address 2) gs
      (runAddressedCnotCipher (address 1) gs (runAddressedCnotCipher (address 0) gs (c • f))) =
    c • runAddressedCnotCipher (address 2) gs
      (runAddressedCnotCipher (address 1) gs (runAddressedCnotCipher (address 0) gs f))
  rw [runAddressedCipher_smul, runAddressedCipher_smul, runAddressedCipher_smul]

universe u

private theorem bindSome {A B : Type u} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl
private theorem bindNone {A B : Type u} (f : A → Option B) : (none >>= f) = none := rfl

/-- The actual resources and original report families of one honest block. -/
structure HonestNodeResources (v : ℕ) where
  transversal : TransversalResources v
  syndrome : SyndromeRegisters (Pad (Positions v))
  decoderH : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)

abbrev HonestNodeReports (v : ℕ) :=
  InstructionRecords v transversalCCZInstructions × SyndromeRegisters (Report v) × InstructionRecords v decoderHWord

/-- Literal execution of one native block through its complete authenticated
decoder. The first-candidate physical trace is established separately. -/
noncomputable def runHonestNode {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (k : RegisterKeys v 42) (f : RegisterBasis v 42 → Ref → ℂ)
    (raw : HonestNodeReports v) : Option (RegisterKeys v 42 × (RegisterBasis v 42 → Ref → ℂ)) := do
  let k' := runThreeBlockCnotKeys outerEncoderGates k
  let V : HonestAuthenticatedSchedule v 42 Ref π transversalCCZInstructions := S.transversal.schedule π
  let p ← V.runPhysical raw.1 k' (runThreeBlockCnot outerEncoderGates f)
  let q ← honestSyndromeStep π S.syndrome p.1 p.2 raw.2.1
  let D : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π S.decoderH
  D.runPhysical raw.2.2 (runThreeBlockCnotKeys outerDecoderGates q.1) (runThreeBlockCnot outerDecoderGates q.2)

/-- The exact key and scalar returned by the chronological original-report
checks of the three stages, with no resampling or dropped index. -/
noncomputable def honestNodeTrace (Ref : Type*) {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (k : RegisterKeys v 42) (raw : HonestNodeReports v) :
    Option (RegisterKeys v 42 × ℂ) := do
  let k' := runThreeBlockCnotKeys outerEncoderGates k
  let V : HonestAuthenticatedSchedule v 42 Ref π transversalCCZInstructions := S.transversal.schedule π
  let p ← V.frameTrace raw.1 k'
  let q := runSyndromeKeys (interleaveSyndromeKeys p.1 S.syndrome)
  let reads := syndromeReportKeys q
  if zeroSyndromeAccepted v π reads raw.2.1 then
    let coeff := referenceSyndromeAmplitude v π reads (zeroSyndromePads v) raw.2.1
    let D : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π S.decoderH
    let d ← D.frameTrace raw.2.2 (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys q))
    return (d.1, (p.2 * coeff) * d.2)
  else none


/-- The complete honest block returns the two intended decoded magic
states and zero ancillary locations under exactly the chronological key
table and the fine-grained original-report scalar. -/
theorem runHonestNode_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (k : RegisterKeys v 42) (η : Ref → ℂ) (raw : HonestNodeReports v) :
    runHonestNode π S k
      (encodeRegister v 42 π k (fun a r => initializeThreeOuterBlocks η (transversalBasis a) r)) raw =
      (honestNodeTrace Ref π S k raw).map (fun out =>
        (out.1, out.2 • encodeRegister v 42 π out.1
          (decodedColumns (fun b => (CCZInjection.magicState (b 0,b 1,b 2) : ℂ))
            (fun b => (CCZInjection.magicState (b 0,b 1,b 2) : ℂ)) η))) := by
  unfold runHonestNode honestNodeTrace
  dsimp only
  rw [prepareThreeOuterCipher]
  let V : HonestAuthenticatedSchedule v 42 Ref π transversalCCZInstructions := S.transversal.schedule π
  let D : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π S.decoderH
  let init := runThreeBlockCnotKeys outerEncoderGates k
  let ψ := outerPlusLogical η
  let χ := fun (l : Blocks Logical) (r : Ref) => sign (parity l.1 l.2.1 l.2.2) * ψ l r
  have hV := authenticatedTransversalCCZ_encodeThree S.transversal π init raw.1 ψ 1
  simp only [one_smul,one_mul] at hV
  rw [hV]
  set first := V.frameTrace raw.1 init
  cases hf : first with
  | none => rfl
  | some pre =>
    simp only [Option.map_some, bindSome]
    let after := runSyndromeKeys (interleaveSyndromeKeys pre.1 S.syndrome)
    have hS := honestSyndromeStep_factor π S.syndrome pre.1 χ raw.2.1
    dsimp only at hS
    rw [honestSyndromeStep_smul, hS]
    by_cases ht : zeroSyndromeAccepted v π
        (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys pre.1 S.syndrome))) raw.2.1
    · simp only [ht, if_true, Option.map_some, bindSome, smul_smul]
      have hφ : (fun (b : Qubits 42) (r : Ref) => encodeThree χ (transversalBasis b) r) = fun a r =>
          let p := transversalBasis a
          sign (parity p.1 p.2.1 p.2.2) *
            encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r := by
        funext a r
        exact (transversal_ccz_encodeThree ψ (transversalBasis a) r).symm
      rw [runThreeBlockCipher_smul, hφ]
      rw [decoderCnotThenH_factor]
      cases D.frameTrace raw.2.2 (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys after)) <;> rfl
    · simp only [ht, if_false, Option.map_none, bindNone]


private theorem boundCoeff_weight {K : Type*} (t : Option (K × ℂ)) (c : ℂ) :
    acceptedTraceWeight (do let p ← t; pure (p.1,c * p.2)) =
      ‖c‖ ^ 2 * acceptedTraceWeight t := by
  cases t <;> simp [acceptedTraceWeight, mul_pow]

/-- The exact accepted fine-grained report weights of a complete honest
node have total mass one. Every key used by a later stage is the table
produced by the preceding stage on that same original report. -/
theorem honestNodeTrace_totalWeight (Ref : Type*) {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (k : RegisterKeys v 42) :
    (∑ raw, acceptedTraceWeight (honestNodeTrace Ref π S k raw)) = 1 := by
  classical
  let V : HonestAuthenticatedSchedule v 42 Ref π transversalCCZInstructions := S.transversal.schedule π
  let D : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π S.decoderH
  let init := runThreeBlockCnotKeys outerEncoderGates k
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun g _ => ?_)).trans (V.traceWeight_sum init)
  unfold honestNodeTrace
  dsimp only
  set first := V.frameTrace g init
  cases hf : first with
  | none =>
    simp only [bindNone, acceptedTraceWeight, Finset.sum_const_zero]
  | some pre =>
    simp only [bindSome]
    rw [Fintype.sum_prod_type]
    let after := runSyndromeKeys (interleaveSyndromeKeys pre.1 S.syndrome)
    let K := syndromeReportKeys after
    let SWeight (raw : SyndromeRegisters (Report v)) :=
      if zeroSyndromeAccepted v π K raw then
        ‖referenceSyndromeAmplitude v π K (zeroSyndromePads v) raw‖ ^ 2 else 0
    let last := runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys after)
    have h (sy : SyndromeRegisters (Report v)) :
        (∑ sd : InstructionRecords v decoderHWord, acceptedTraceWeight
          (if zeroSyndromeAccepted v π K sy then
            do
              let d ← D.frameTrace sd last
              pure (d.1, (pre.2 * referenceSyndromeAmplitude v π K (zeroSyndromePads v) sy) * d.2)
          else none)) = ‖pre.2‖ ^ 2 * SWeight sy := by
      by_cases ht : zeroSyndromeAccepted v π K sy
      · simp only [SWeight, ht, if_true, boundCoeff_weight]
        rw [← Finset.mul_sum, D.traceWeight_sum, mul_one, norm_mul, mul_pow]
      · simp only [SWeight, ht, if_false, acceptedTraceWeight, Finset.sum_const_zero, mul_zero]
    have hTotal : ∑ sy, SWeight sy = 1 := honestSyndromeStep_totalWeight π S.syndrome pre.1
    refine (Finset.sum_congr rfl (fun sy _ => h sy)).trans ?_
    rw [← Finset.mul_sum, hTotal, mul_one]
    rfl


/-- A complete physical node with the stated independent honest resources
accepts with probability one, with no conditioning on any report. -/
theorem runHonestNode_accepted_mass {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (k : RegisterKeys v 42) :
    let input := encodeRegister v 42 π k (fun a (r : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) r)
    (∑ raw, (runHonestNode π S k input raw).elim 0 (fun out => ∑ a, ‖out.2 a ()‖ ^ 2)) = 1 := by
  dsimp only
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans (honestNodeTrace_totalWeight Unit π S k)
  rw [runHonestNode_factor]
  cases honestNodeTrace Unit π S k raw with
  | none => rfl
  | some out =>
    simp only [Option.map_some, Option.elim_some, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, encodeRegister_total_weight, decodedMagicPair_weight, mul_one, acceptedTraceWeight]


end QSampVerif.TriorthogonalCCZ
