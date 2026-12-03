import Theorems.Lem_QSampVerif_TriorthogonalSyndromeCoordinateChart

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary GardenHose
open scoped Matrix Classical

/-- The physical operator supported on the distinguished live triple,
with all 39 other packets and the arbitrary reference retained. -/
noncomputable def syndromeLiveOperator {Ref : Type*} {v : ℕ} (i : Fin 14)
    (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (D : RegisterBasis v 42 → Ref → ℂ)
    (a : RegisterBasis v 42) (r : Ref) : ℂ :=
  let E := syndromeCoordinateChart v i
  (M *ᵥ (fun y => D (E.symm (y,(E a).2)) r)) (E a).1

theorem syndromeLiveOperator_expand {Ref : Type*} {v : ℕ} (i : Fin 14)
    (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (D : RegisterBasis v 42 → Ref → ℂ) :
    syndromeLiveOperator i M D = ∑ j : FlatCoordinateFrame v, localPauliCoefficient v M j •
      syndromeLivePauli i (localPauliLabel v j) D := by
  funext a r
  let E := syndromeCoordinateChart v i
  unfold syndromeLiveOperator
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,syndromeLivePauli_chart]
  exact localPauliExpansion v M (fun y (s : SyndromeOffData v i × Ref) => D (E.symm (y,s.1)) s.2)
    (E a).1 ((E a).2,r)

private theorem syndromeReadProduct_sum_smul {Ref J : Type*} [Fintype J] {v : ℕ}
    (D : J → RegisterBasis v 42 → Ref → ℂ) (C : SyndromeRegisters (Report v → Unit → ℂ)) (c : J → ℂ) :
    syndromeReadProduct (∑ j, c j • D j) C = ∑ j, c j • syndromeReadProduct (D j) C := by
  funext a r
  simp only [syndromeReadProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

private theorem physicalSyndromeRead_sum_smul {Ref J : Type*} [Fintype J] {v : ℕ}
    (F : J → RegisterBasis v 78 → Ref → ℂ) (c : J → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    physicalSyndromeRead (∑ j, c j • F j) raw a r = ∑ j, c j * physicalSyndromeRead (F j) raw a r := by
  unfold physicalSyndromeRead
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  exact mul_left_comm _ _ _

/-- Actual original sequence of independent padded initialization,
literal extraction CNOTs, arbitrary fixed ciphertext Pauli on the
measured subsystem, and retention of the original raw reports. -/
noncomputable def literalSyndromeOperator {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v)))
    (D : RegisterBasis v 42 → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (a : RegisterBasis v 42) (r : Ref) : ℂ :=
  physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher
    (appendSyndromeCipher π aux (applyRegisterPads π k (syndromeLiveOperator i M D))))) raw a r

/-- Exact physical amplitude expansion of the original padded
syndrome instrument on an arbitrary earlier local operator. -/
theorem literalSyndromeOperator_expand {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v))) (D : RegisterBasis v 42 → Ref → ℂ)
    (hHonest : runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v))
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
    let F (j : FlatCoordinateFrame v) :=
      extractedSyndromeAmplitude v π i (localPauliLabel v j) (syndromeReportKeys next) q raw •
        syndromeLivePauli i (localPauliLabel v j) D
    literalSyndromeOperator π i M k aux q D raw a r =
      applyRegisterPads π (syndromeDataKeys next) (∑ j, localPauliCoefficient v M j • F j) a r := by
  dsimp only
  let K := interleaveSyndromeKeys k aux
  let C := clearSyndromeAncillas v
  let D' (j : FlatCoordinateFrame v) := syndromeLivePauli i (localPauliLabel v j) D
  let c (j : FlatCoordinateFrame v) := localPauliCoefficient v M j
  let f (j : FlatCoordinateFrame v) := extractedSyndromeAmplitude v π i (localPauliLabel v j)
    (syndromeReportKeys (runSyndromeKeys K)) q raw
  unfold literalSyndromeOperator
  rw [appendSyndromeCipher_applyRegisterPads]
  change physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π K
    (syndromeReadProduct (syndromeLiveOperator i M D) C)))) raw a r =
    applyRegisterPads π (syndromeDataKeys (runSyndromeKeys K)) (∑ j, c j • (f j • D' j)) a r
  rw [syndromeLiveOperator_expand,syndromeReadProduct_sum_smul,applyRegisterPads_sum_smul,
    runSyndromeCipher_sum_smul,syndromeMeasuredFault_sum_smul,physicalSyndromeRead_sum_smul,
    applyRegisterPads_sum_smul]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h := physicalSyndromeRead_literalPauli π i (localPauliLabel v j) K q D hHonest raw a r
  dsimp only at h
  rw [syndromeCipherDataFault_product] at h
  rw [h]
  simp only [registerPads_explicit,Pi.smul_apply,smul_eq_mul]
  ring

/-- Clear physical encoding of the three source outer blocks, with
their common retained reference. -/
noncomputable def sourceClearSyndromeData {Ref : Type*} (v : ℕ) (ψ : Blocks Logical → Ref → ℂ) :
    RegisterBasis v 42 → Ref → ℂ :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun b r => encodeThree ψ (transversalBasis b) r)

/-- Exact accepted source amplitude after the literal original padded
syndrome circuit and measurement. The Pauli obtained from the accepted
syndrome is still under the actual surviving original key table. -/
theorem literalSyndromeOperator_reconstructed {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v)))
    (ψ : Blocks Logical → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (hAccept : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys k aux))) raw)
    (a : RegisterBasis v 42) (r : Ref) :
    let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let D := sourceClearSyndromeData v ψ
    literalSyndromeOperator π i M k aux q D raw a r =
      oneBadCoefficient v i M Q * (referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
        applyRegisterPads π (syndromeDataKeys next) (syndromeLivePauli i R D) a r) := by
  dsimp only
  let D := sourceClearSyndromeData v ψ
  let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
  let Q := unpermuteSyndromeFlips π q
  let R := reconstructedTriple i Q
  let keys := syndromeDataKeys next
  let kRaw := syndromeReportKeys next
  let a' (j : Fin 42) := rawZIndex π (keys j) (a j)
  let phase := ∏ j, sign ((keys j).z ⬝ᵥ (a j + (keys j).x))
  let E := syndromeCoordinateChart v i
  let φ (b : Qubits 42) (r : Ref) := encodeThree ψ (transversalBasis b) r
  let f := syndromeOtherEncoding v i φ
  have hLive (P : CoordinateFrame v) : syndromeLivePauli i P D a' r =
      coordinatePauli P (encodeTrapCoordinate v f) (E a').1 ((E a').2,r) := by
    rw [syndromeLivePauli_chart]
    apply congrFun (congrFun (congrArg (coordinatePauli P) ?_) (E a').1) ((E a').2,r)
    funext y u
    have h := encodeRegister_syndromeCoordinate v i φ (E.symm (y,u.1)) u.2
    dsimp only at h
    change D (E.symm (y,u.1)) u.2 = encodeTrapCoordinate v f (E (E.symm (y,u.1))).1 ((E (E.symm (y,u.1))).2,u.2) at h
    rwa [Equiv.apply_symm_apply,Prod.eta] at h
  have hHonest : runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v) := clearSyndromeReadProduct_honest v ψ
  rw [literalSyndromeOperator_expand π i M k aux q D hHonest raw a r]
  dsimp only
  simp only [registerPads_explicit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change phase * (∑ j : FlatCoordinateFrame v, localPauliCoefficient v M j *
      (extractedSyndromeAmplitude v π i (localPauliLabel v j) kRaw q raw * syndromeLivePauli i (localPauliLabel v j) D a' r)) =
    oneBadCoefficient v i M Q * (referenceSyndromeAmplitude v π kRaw q raw * (phase * syndromeLivePauli i R D a' r))
  simp only [hLive,← mul_assoc]
  have hs := acceptedSyndromeOperator v π i kRaw q raw hAccept M f (E a').1 ((E a').2,r)
  dsimp only at hs
  rw [hs]
  unfold oneBadCoefficient
  dsimp only
  by_cases hc : compatibleSyndromes i R Q
  · have hh : compatibleSyndromes i (reconstructedTriple i (unpermuteSyndromeFlips π q)) (unpermuteSyndromeFlips π q) := hc
    rw [if_pos hh,if_pos hc]
    simp only [Q,R]
    ring
  · have hh : ¬ compatibleSyndromes i (reconstructedTriple i (unpermuteSyndromeFlips π q)) (unpermuteSyndromeFlips π q) := hc
    simp only [Q,R,if_neg hh,mul_zero,zero_mul]

/-- The complete original accepted syndrome density, through any
specified subsequent linear decoder, has exactly the physical
reconstructed Pauli under the original surviving key and its exact
squared branch coefficient. -/
theorem literalSyndromeOperator_reconstructed_density {Ref Out : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v)))
    (ψ : Blocks Logical → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (hAccept : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys k aux))) raw)
    (decoder : Matrix (RegisterBasis v 42 × Ref) (RegisterBasis v 42 × Ref) ℂ →ₗ[ℂ] Matrix Out Out ℂ) :
    let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let D := sourceClearSyndromeData v ψ
    let A (w : RegisterBasis v 42 × Ref) := literalSyndromeOperator π i M k aux q D raw w.1 w.2
    let H (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
      applyRegisterPads π (syndromeDataKeys next) (syndromeLivePauli i R D) w.1 w.2
    decoder (Matrix.vecMulVec A (star A)) =
      (↑(‖oneBadCoefficient v i M Q‖ ^ 2) : ℂ) • decoder (Matrix.vecMulVec H (star H)) := by
  dsimp only
  rw [← map_smul]
  apply congrArg decoder
  ext a b
  let c := oneBadCoefficient v i M (unpermuteSyndromeFlips π q)
  let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
  let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
  let H (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
    applyRegisterPads π (syndromeDataKeys next) (syndromeLivePauli i R (sourceClearSyndromeData v ψ)) w.1 w.2
  change literalSyndromeOperator π i M k aux q (sourceClearSyndromeData v ψ) raw a.1 a.2 *
    star (literalSyndromeOperator π i M k aux q (sourceClearSyndromeData v ψ) raw b.1 b.2) = (↑(‖c‖^2) : ℂ) * (H a * star (H b))
  have h (w : RegisterBasis v 42 × Ref) :
      literalSyndromeOperator π i M k aux q (sourceClearSyndromeData v ψ) raw w.1 w.2 = c * H w :=
    literalSyndromeOperator_reconstructed π i M k aux q ψ raw hAccept w.1 w.2
  rw [h a,h b,star_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj c,← Complex.star_def]
  ring

end QSampVerif.TriorthogonalCCZ
