import Theorems.Lem_QSampVerif_TriorthogonalSyndromeLiteralOperator

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix Classical

/-- Physical pad table of one Pauli supported on the three distinguished
packet addresses. -/
def syndromeCoordinatePad {v : ℕ} (i : Fin 14) (P : CoordinateFrame v) : RegisterKeys v 42 :=
  fun j => let p := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    if p.2 = i then ⟨P.1 p.1,P.2 p.1⟩ else ⟨0,0⟩

private theorem syndromeCoordinatePad_at {v : ℕ} (i : Fin 14) (P : CoordinateFrame v) (r : Fin 3) (j : Fin 14) :
    syndromeCoordinatePad i P (transversalAddress j r) = if j = i then ⟨P.1 r,P.2 r⟩ else ⟨0,0⟩ := by
  simp [syndromeCoordinatePad,transversalAddress]

/-- The three-coordinate syndrome survivor is the actual Pauli in the
native 42-wire data chart, with identity on all other packets. -/
theorem syndromeLivePauli_applyRegisterPads {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ) :
    syndromeLivePauli i P D = applyRegisterPads (Equiv.refl _) (syndromeCoordinatePad i P) D := by
  funext a r
  rw [syndromeLivePauli_chart,registerPads_explicit]
  let E := syndromeCoordinateChart v i
  let p := syndromeCoordinatePad i P
  let y (j : Fin 42) := rawZIndex (Equiv.refl _) (p j) (a j)
  have hy : E y = ((E a).1 + P.1,(E a).2) := by
    refine Prod.ext ?_ ?_
    · funext r
      change (syndromeCoordinateChart v i y).1 r = ((syndromeCoordinateChart v i a).1 + P.1) r
      simp only [syndromeCoordinateChart_apply,Pi.add_apply,y,p,syndromeCoordinatePad_at,if_true]
      rfl
    · funext r j
      change (syndromeCoordinateChart v i y).2 r j = (syndromeCoordinateChart v i a).2 r j
      simp only [syndromeCoordinateChart_apply,y,p,syndromeCoordinatePad_at,if_neg j.2,rawZIndex,add_zero,
        Equiv.coe_refl,Function.comp_id]
  have hp : (∏ j : Fin 42, sign ((p j).z ⬝ᵥ (a j + (p j).x))) =
      ∏ r : Fin 3, sign (P.2 r ⬝ᵥ ((E a).1 r + P.1 r)) := by
    let f (j : Fin 42) := sign ((p j).z ⬝ᵥ (a j + (p j).x))
    change (∏ j, f j) = _
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) f,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro r _
    have hz (j : Fin 14) (hj : j ≠ i) : f (finProdFinEquiv (r,j)) = 1 := by
      change f (transversalAddress j r) = 1
      simp only [f,p,syndromeCoordinatePad_at,if_neg hj,zero_dotProduct,sign_zero]
    rw [Finset.prod_eq_single i (fun j _ hj => hz j hj) (by simp)]
    change f (transversalAddress i r) = _
    simp only [f,p,syndromeCoordinatePad_at,if_true,E,syndromeCoordinateChart_apply]
  unfold coordinatePauli
  dsimp only
  change _ = (∏ j, sign ((p j).z ⬝ᵥ (a j + (p j).x))) * D y r
  rw [hp]
  exact congrArg (fun x => (∏ r : Fin 3, sign (P.2 r ⬝ᵥ ((E a).1 r + P.1 r))) * D x r)
    ((congrArg E.symm hy).symm.trans (E.symm_apply_apply y))

/-- Move a clear Pauli label to the same actual physical order used by
the original pad. -/
def unpermutePhysicalPad {ι : Type*} (π : Equiv.Perm ι) (p : Pad ι) : Pad ι :=
  ⟨p.x ∘ π.symm,p.z ∘ π.symm⟩

private theorem dot_reindex {ι : Type*} [Fintype ι] (π : Equiv.Perm ι) (a b : BinaryWord ι) :
    a ⬝ᵥ (b ∘ π) = (a ∘ π.symm) ⬝ᵥ b := by
  let f (j : ι) := a j * b (π j)
  change (∑ j, f j) = ∑ j, a (π.symm j) * b j
  refine (Equiv.sum_comp π.symm f).symm.trans ?_
  simp only [f,Equiv.apply_symm_apply]

private theorem each_pad_commute {ι : Type*} [Fintype ι] (π : Equiv.Perm ι) (k p : Pad ι) (a : BinaryWord ι) :
    let q := unpermutePhysicalPad π p
    sign (k.z ⬝ᵥ (a+k.x)) * sign (p.z ⬝ᵥ (rawZIndex π k a+p.x)) =
      sign (q.z ⬝ᵥ k.x + k.z ⬝ᵥ q.x) * (sign (q.z ⬝ᵥ (a+q.x)) * sign (k.z ⬝ᵥ (a+q.x+k.x))) := by
  dsimp only
  simp only [← sign_add]
  apply congrArg sign
  let q := unpermutePhysicalPad π p
  have hWord : rawZIndex π k a+p.x = (a+k.x+q.x) ∘ π := by
    funext j
    simp [rawZIndex,q,unpermutePhysicalPad]
  rw [hWord,dot_reindex]
  change k.z ⬝ᵥ (a+k.x) + q.z ⬝ᵥ (a+k.x+q.x) =
    (q.z ⬝ᵥ k.x + k.z ⬝ᵥ q.x) + (q.z ⬝ᵥ (a+q.x) + k.z ⬝ᵥ (a+q.x+k.x))
  simp only [dotProduct_add]
  have h (x : ZMod 2) : x+x = 0 := by decide +revert
  calc
    _ = k.z ⬝ᵥ a + k.z ⬝ᵥ k.x + (q.z ⬝ᵥ a + q.z ⬝ᵥ k.x + q.z ⬝ᵥ q.x) := by abel
    _ = _ := by
      calc
        _ = k.z ⬝ᵥ a + k.z ⬝ᵥ k.x + (q.z ⬝ᵥ a + q.z ⬝ᵥ k.x + q.z ⬝ᵥ q.x) +
          (k.z ⬝ᵥ q.x + k.z ⬝ᵥ q.x) := by rw [h,add_zero]
        _ = _ := by abel

/-- Moving a physical Pauli outside a fixed original pad only adds the
explicit scalar phase. The transported Pauli depends on the common
permutation and the original Pauli labels, independently of pad keys. -/
theorem applyRegisterPads_commute_pauli {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k p : RegisterKeys v n) (D : RegisterBasis v n → Ref → ℂ) :
    let q := fun j => unpermutePhysicalPad π (p j)
    let c := ∏ j, sign ((q j).z ⬝ᵥ (k j).x + (k j).z ⬝ᵥ (q j).x)
    applyRegisterPads π k (applyRegisterPads (Equiv.refl _) p D) =
      c • applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) := by
  dsimp only
  funext a r
  let q := fun j => unpermutePhysicalPad π (p j)
  have hWord : (fun j => rawZIndex (Equiv.refl _) (p j) (rawZIndex π (k j) (a j))) =
      fun j => rawZIndex π (k j) (rawZIndex (Equiv.refl _) (q j) (a j)) := by
    funext j u
    simp [rawZIndex,q,unpermutePhysicalPad,add_right_comm]
  simp only [registerPads_explicit,Pi.smul_apply,smul_eq_mul,← mul_assoc,hWord]
  have hp := congrArg (fun f : Fin n → ℂ => ∏ j, f j)
    (funext fun j => each_pad_commute π (k j) (p j) (a j))
  simp only [Finset.prod_mul_distrib,rawZIndex,Equiv.coe_refl,Function.comp_id] at hp ⊢
  rw [← mul_assoc] at hp
  exact congrArg (· * D (fun j => (a j + (q j).x + (k j).x) ∘ π) r) hp

/-- The actual reconstructed Pauli before the decoder, flattened into
the original data packet addresses, is independent of the hidden trap
permutation when expressed outside the original pad. -/
theorem reconstructedDecoderInput_pad_eq {v : ℕ} (i : Fin 14) (π : Equiv.Perm (Positions v))
    (q : SyndromeRegisters (Pad (Positions v))) (j : Fin 42) :
    let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
    let addr := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    unpermutePhysicalPad π (syndromeCoordinatePad i R j) = reconstructedDecoderInput i q addr.1 addr.2 := by
  dsimp only
  obtain ⟨⟨r,l⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective j
  let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
  change unpermutePhysicalPad π (syndromeCoordinatePad i R (transversalAddress l r)) = _
  rw [syndromeCoordinatePad_at]
  simp only [Equiv.symm_apply_apply,reconstructedDecoderInput]
  by_cases hl : l = i
  · simp only [hl,if_true,unpermutePhysicalPad]
    rw [(reconstructedPhysicalKeys i π q r).1,(reconstructedPhysicalKeys i π q r).2]
  · simp [hl,unpermutePhysicalPad]

/-- The fixed reconstructed Pauli in the literal decoder's original
42-address packet register order. -/
def decoderReconstructedPadTable {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) : RegisterKeys v 42 :=
  fun j => let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    reconstructedDecoderInput i q a.1 a.2

/-- Only the original stored data keys enter the scalar required when
moving the reconstructed Pauli outside the surviving pad. -/
noncomputable def decoderPadCommutationPhase {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (keys : RegisterKeys v 42) : ℂ :=
  ∏ j, sign ((decoderReconstructedPadTable i q j).z ⬝ᵥ (keys j).x +
    (keys j).z ⬝ᵥ (decoderReconstructedPadTable i q j).x)

theorem decoderPadCommutationPhase_norm {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (keys : RegisterKeys v 42) :
    ‖decoderPadCommutationPhase i q keys‖ = 1 := by
  unfold decoderPadCommutationPhase
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro j _
  generalize (decoderReconstructedPadTable i q j).z ⬝ᵥ (keys j).x +
    (keys j).z ⬝ᵥ (decoderReconstructedPadTable i q j).x = x
  have hx : x = 0 ∨ x = 1 := by decide +revert
  rcases hx with rfl | rfl <;> simp

/-- Move the reconstructed operator to the actual native decoder data
packets, outside the original surviving pad and permutation. -/
theorem syndromeLivePauli_reconstructed_outsidePads {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (i : Fin 14) (q : SyndromeRegisters (Pad (Positions v))) (keys : RegisterKeys v 42)
    (D : RegisterBasis v 42 → Ref → ℂ) :
    let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
    applyRegisterPads π keys (syndromeLivePauli i R D) =
      decoderPadCommutationPhase i q keys • (applyRegisterPads (Equiv.refl _) (decoderReconstructedPadTable i q)
        (applyRegisterPads π keys D)) := by
  dsimp only
  rw [syndromeLivePauli_applyRegisterPads,applyRegisterPads_commute_pauli]
  have h : (fun j => unpermutePhysicalPad π (syndromeCoordinatePad i (reconstructedTriple i (unpermuteSyndromeFlips π q)) j)) =
      decoderReconstructedPadTable i q := funext (reconstructedDecoderInput_pad_eq i π q)
  rw [show (∏ j, sign ((unpermutePhysicalPad π (syndromeCoordinatePad i (reconstructedTriple i (unpermuteSyndromeFlips π q)) j)).z
      ⬝ᵥ (keys j).x + (keys j).z ⬝ᵥ (unpermutePhysicalPad π
        (syndromeCoordinatePad i (reconstructedTriple i (unpermuteSyndromeFlips π q)) j)).x)) =
      decoderPadCommutationPhase i q keys from congrArg (fun f : RegisterKeys v 42 =>
        ∏ j, sign ((f j).z ⬝ᵥ (keys j).x + (keys j).z ⬝ᵥ (f j).x)) h]
  rw [h]

/-- The original accepted syndrome density feeds the native decoder
with the key-independent reconstructed Pauli at its actual input
addresses. The phase from crossing the original pad cancels exactly. -/
theorem literalSyndromeOperator_decoderInput_density {Ref Out : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v)))
    (ψ : Blocks Logical → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (hAccept : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys k aux))) raw)
    (decoder : Matrix (RegisterBasis v 42 × Ref) (RegisterBasis v 42 × Ref) ℂ →ₗ[ℂ] Matrix Out Out ℂ) :
    let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
    let Q := unpermuteSyndromeFlips π q
    let D := sourceClearSyndromeData v ψ
    let A (w : RegisterBasis v 42 × Ref) := literalSyndromeOperator π i M k aux q D raw w.1 w.2
    let H (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
      applyRegisterPads (Equiv.refl _) (decoderReconstructedPadTable i q)
        (applyRegisterPads π (syndromeDataKeys next) D) w.1 w.2
    decoder (Matrix.vecMulVec A (star A)) =
      (↑(‖oneBadCoefficient v i M Q‖ ^ 2) : ℂ) • decoder (Matrix.vecMulVec H (star H)) := by
  dsimp only
  let D := sourceClearSyndromeData v ψ
  let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
  let keys := syndromeDataKeys next
  let c := decoderPadCommutationPhase i q keys
  let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
  let A' (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
    applyRegisterPads π keys (syndromeLivePauli i R D) w.1 w.2
  let H (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
    applyRegisterPads (Equiv.refl _) (decoderReconstructedPadTable i q) (applyRegisterPads π keys D) w.1 w.2
  have hA : A' = c • H := by
    funext x
    unfold A' H
    rw [syndromeLivePauli_reconstructed_outsidePads π i q keys D]
    simp only [Pi.smul_apply,smul_eq_mul,c]
    ring
  have hDensity : Matrix.vecMulVec A' (star A') = Matrix.vecMulVec H (star H) := by
    rw [hA]
    have hc : c * star c = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,decoderPadCommutationPhase_norm]
      norm_num
    ext x y
    simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
    calc
      _ = (c * star c) * (H x * star (H y)) := by ring
      _ = _ := by rw [hc,one_mul]
  have h := literalSyndromeOperator_reconstructed_density π i M k aux q ψ raw hAccept decoder
  dsimp only at h
  rw [show Matrix.vecMulVec A' (star A') = Matrix.vecMulVec H (star H) from hDensity] at h
  exact h

end QSampVerif.TriorthogonalCCZ
