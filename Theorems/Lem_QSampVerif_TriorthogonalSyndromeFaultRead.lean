import Theorems.Lem_QSampVerif_TriorthogonalHonestSyndromeRead
import Theorems.Lem_QSampVerif_CCZDecoderReduction

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary Distillation GardenHose
open scoped Matrix Classical

private def zeroKet (b : Bool) (_ : Unit) : ℂ := if b then 0 else 1
private noncomputable def plusKet (b : Bool) (_ : Unit) : ℂ := hadamard b false

/-- The physical amplitude with arbitrary live data and a product of
independent physical syndrome packets, in the literal 78-wire chart. -/
noncomputable def syndromeReadProduct {Ref : Type*} {v : ℕ}
    (D : RegisterBasis v 42 → Ref → ℂ) (A : SyndromeRegisters (Report v → Unit → ℂ)) :
    RegisterBasis v 78 → Ref → ℂ :=
  fun a r => let w := syndromeRegisterBasis (Report v) a
    (∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (w.2.2 j c) ()) *
      (∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (w.2.1 j c) ()) * D w.1 r

/-- The literal physical read gives the product of actual Z rows and
Fourier-transformed X rows on any such amplitude. -/
theorem physicalSyndromeRead_product {Ref : Type*} {v : ℕ}
    (D : RegisterBasis v 42 → Ref → ℂ) (A : SyndromeRegisters (Report v → Unit → ℂ))
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    physicalSyndromeRead (syndromeReadProduct D A) raw a r =
      ((∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (raw.1 j c) ()) *
        (∏ j : Fin 3, ∏ c : Fin 3, TrapCode.fourier (A.2 j c) (raw.2 j c) ())) * D a r := by
  let X (j c : Fin 3) (b : Report v) := plusTrapScale (Positions v) * sign (raw.2 j c ⬝ᵥ b) * A.2 j c b ()
  let Z := ∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (raw.1 j c) ()
  have hx (j c : Fin 3) : (∑ b, X j c b) = TrapCode.fourier (A.2 j c) (raw.2 j c) () := by
    unfold X TrapCode.fourier
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hX : (∑ b : Fin 3 → Fin 3 → Report v, ∏ j : Fin 3, ∏ c : Fin 3, X j c (b j c)) =
      ∏ j : Fin 3, ∏ c : Fin 3, TrapCode.fourier (A.2 j c) (raw.2 j c) () := by
    rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Fin 3 → Report v) => ∏ c : Fin 3, X j c (w c))]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Fintype.prod_sum (X j)]
    exact Finset.prod_congr rfl (fun c _ => hx j c)
  unfold physicalSyndromeRead syndromeReadProduct
  simp only [Equiv.apply_symm_apply]
  calc
    _ = (∑ b : Fin 3 → Fin 3 → Report v, ∏ j : Fin 3, ∏ c : Fin 3, X j c (b j c)) * (Z * D a r) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      simp only [X, Finset.prod_mul_distrib]
      unfold Z
      ring
    _ = _ := by rw [hX]; unfold Z; ring

/-- Exact measured packet inputs of the original syndrome read after
the selected input Pauli and the independent physical measured faults. -/
noncomputable def syndromeFaultAncillas (v : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin 14) (P : CoordinateFrame v) (k q : SyndromeRegisters (Pad (Positions v))) :
    SyndromeRegisters (Report v → Unit → ℂ) :=
  (fun j c => frame ((q.1 j c).z,(q.1 j c).x)
    (encrypt π (k.1 j c) (frame (0,zCheckFlip i (P.1 j) c) (encodeWithTraps v zeroKet))),
   fun j c => frame ((q.2 j c).z,(q.2 j c).x)
    (encrypt π (k.2 j c) (frame (xCheckFlip i (P.2 j) c,0) (encodeWithTraps v plusKet))))

/-- The extracted syndrome scalar is exactly the effect of the native
physical read on the propagated product of the measured packets. -/
theorem physicalSyndromeRead_fault_ancillas {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (P : CoordinateFrame v)
    (k q : SyndromeRegisters (Pad (Positions v))) (D : RegisterBasis v 42 → Ref → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    physicalSyndromeRead (syndromeReadProduct D (syndromeFaultAncillas v π i P k q)) raw a r =
      extractedSyndromeAmplitude v π i P k q raw * D a r :=
  physicalSyndromeRead_product D (syndromeFaultAncillas v π i P k q) raw a r

/-- The literal physical syndrome read preserves a coherent expansion
of local plaintext operators over their propagated Pauli components. -/
theorem physicalSyndromeRead_fault_sum {Ref J : Type*} [Fintype J] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (P : J → CoordinateFrame v)
    (k q : SyndromeRegisters (Pad (Positions v))) (D : J → RegisterBasis v 42 → Ref → ℂ) (coeff : J → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    physicalSyndromeRead (∑ j, coeff j • syndromeReadProduct (D j) (syndromeFaultAncillas v π i (P j) k q)) raw a r =
      ∑ j, coeff j * extractedSyndromeAmplitude v π i (P j) k q raw * D j a r := by
  unfold physicalSyndromeRead
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]
  have h := physicalSyndromeRead_fault_ancillas π i (P j) k q (D j) raw a r
  unfold physicalSyndromeRead at h
  rw [← h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The propagated one-coordinate instrument in the original physical
read coordinates. The chart retains every nonselected data packet and
all external reference information. -/
noncomputable def syndromePauliExpandedState {R Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (ψ : (Fin 3 → Bool) → Ref → ℂ)
    (E : RegisterBasis v 42 × R ≃ CoordinateTriple v × Ref) : RegisterBasis v 78 → R → ℂ :=
  ∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j •
    syndromeReadProduct
      (fun a r => coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) (E (a,r)).1 (E (a,r)).2)
      (syndromeFaultAncillas v π i (localPauliLabel v j) k q)

/-- The original physical syndrome read of a propagated local operator
has the exact reconstructed Pauli on the accepted component. Any later
linear decoder instrument may retain raw reports and output keys. -/
theorem physicalSyndromeRead_reconstructed_thenDecoder {R Ref Out : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (hAccept : zeroSyndromeAccepted v π k raw)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (ψ : (Fin 3 → Bool) → Ref → ℂ)
    (E : RegisterBasis v 42 × R ≃ CoordinateTriple v × Ref)
    (decoder : Matrix (CoordinateTriple v × Ref) (CoordinateTriple v × Ref) ℂ →ₗ[ℂ] Matrix Out Out ℂ) :
    let A (w : CoordinateTriple v × Ref) :=
      physicalSyndromeRead (syndromePauliExpandedState v π i k q K ψ E) raw (E.symm w).1 (E.symm w).2
    let Q := unpermuteSyndromeFlips π q
    let R' := reconstructedTriple i Q
    let H (w : CoordinateTriple v × Ref) :=
      referenceSyndromeAmplitude v π k q raw * coordinatePauli R' (encodeTrapCoordinate v ψ) w.1 w.2
    decoder (Matrix.vecMulVec A (star A)) =
      (↑(‖oneBadCoefficient v i K Q‖ ^ 2) : ℂ) • decoder (Matrix.vecMulVec H (star H)) := by
  dsimp only
  let A' (w : CoordinateTriple v × Ref) := ∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
    extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
    coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) w.1 w.2
  have hA : (fun w : CoordinateTriple v × Ref =>
      physicalSyndromeRead (syndromePauliExpandedState v π i k q K ψ E) raw (E.symm w).1 (E.symm w).2) = A' := by
    funext w
    unfold syndromePauliExpandedState
    rw [physicalSyndromeRead_fault_sum]
    unfold A'
    simp only [Prod.eta,Equiv.apply_symm_apply]
  rw [hA]
  exact acceptedSyndrome_thenDecoder v π i k q raw hAccept K ψ decoder

end QSampVerif.TriorthogonalCCZ
