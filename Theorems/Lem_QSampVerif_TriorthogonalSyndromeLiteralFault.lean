import Theorems.Lem_QSampVerif_TriorthogonalSyndromePacketPads

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary GardenHose
open scoped Matrix Classical

private abbrev Data (v : ℕ) := Fin 3 → Fin 14 → Report v
private abbrev X (v : ℕ) := Fin 3 → Fin 3 → Report v
private abbrev Z (v : ℕ) := Fin 3 → Fin 9 → Report v

private def dataWord {v : ℕ} (p : Data v) : RegisterBasis v 42 :=
  fun j => let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j; p a.1 a.2

private theorem dataWord_at {v : ℕ} (p : Data v) (r : Fin 3) (i : Fin 14) :
    dataWord p (transversalAddress i r) = p r i := by
  simp [dataWord,transversalAddress]

private theorem packetChart {v : ℕ} (p : Data v) (x : X v) (z : Z v) :
    syndromeRegisterBasis (Report v) (syndromePacketWord p x z) = (dataWord p,x,z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j u
    change syndromePacketWord p x z
        (syndromeSites (.inl ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j))) u = dataWord p j u
    simp [syndromePacketWord,syndromeBinaryWord,dataWord]
  · funext j c u
    change syndromePacketWord p x z (syndromeSites (.inr (.inl (j,c)))) u = x j c u
    simp [syndromePacketWord,syndromeBinaryWord]
  · funext j c u
    change syndromePacketWord p x z (syndromeSites (.inr (.inr (j,c)))) u = z j c u
    simp [syndromePacketWord,syndromeBinaryWord]

private theorem packetWord_surj {v : ℕ} (a : RegisterBasis v 78) :
    ∃ (p : Data v) (x : X v) (z : Z v), syndromePacketWord p x z = a := by
  refine ⟨fun j i => a (syndromeDataSite j i),fun j c => a (syndromeXSite j c),
    fun j c => a (syndromeZSite j c),?_⟩
  funext j u
  obtain ⟨j,rfl⟩ := syndromeSites.surjective j
  rcases j with ⟨j,i⟩ | (⟨j,c⟩ | ⟨j,c⟩)
  · simp [syndromePacketWord,syndromeBinaryWord,syndromeDataSite]
  · simp [syndromePacketWord,syndromeBinaryWord,syndromeXSite]
  · simp [syndromePacketWord,syndromeBinaryWord,syndromeZSite]

private def zeroKet (b : Bool) (_ : Unit) : ℂ := if b then 0 else 1
private noncomputable def plusKet (b : Bool) (_ : Unit) : ℂ := hadamard b false

/-- The actual clear independent |0⟩ and |+⟩ syndrome preparations. -/
noncomputable def clearSyndromeAncillas (v : ℕ) : SyndromeRegisters (Report v → Unit → ℂ) :=
  (fun _ _ => encodeWithTraps v zeroKet,fun _ _ => encodeWithTraps v plusKet)

/-- A physical Pauli on just the distinguished live triple, in the
actual data chart used by the syndrome and decoder circuits. -/
noncomputable def syndromeLivePauli {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ) : RegisterBasis v 42 → Ref → ℂ :=
  fun a r =>
    let p (j : Fin 3) (l : Fin 14) := a (transversalAddress l j)
    (∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j i + P.1 j))) *
      D (dataWord (fun j l => p j l + if l = i then P.1 j else 0)) r

/-- The actual clear extraction of a local Pauli on the honest input
has exactly the prescribed unpadded Pauli on data and each check
packet, preserving coherent phases. -/
theorem runSyndromeCipher_faultProduct {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ)
    (hHonest : runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v)) :
    runSyndromeCipher (syndromeCipherDataFault i P (syndromeReadProduct D (clearSyndromeAncillas v))) =
      syndromeReadProduct (syndromeLivePauli i P D) (clearSyndromePauliAncillas v i P) := by
  funext a r
  obtain ⟨p,x,z,rfl⟩ := packetWord_surj a
  rw [runSyndromeCipher_localPauli,hHonest]
  unfold syndromeReadProduct syndromeLivePauli clearSyndromeAncillas clearSyndromePauliAncillas
  simp only [packetChart,dataWord_at,frame,zero_dotProduct,sign_zero,one_mul,add_zero,
    Finset.prod_mul_distrib]
  let Q := ∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j i + P.1 j))
  let F := ∏ j : Fin 3, ∏ c : Fin 3, sign (xCheckFlip i (P.2 j) c ⬝ᵥ x j c)
  let Z' := ∏ j : Fin 3, ∏ c : Fin 9, encodeWithTraps v zeroKet (z j c + zCheckFlip i (P.1 j) c) ()
  let X' := ∏ j : Fin 3, ∏ c : Fin 3, encodeWithTraps v plusKet (x j c) ()
  let V := D (dataWord (fun j l => p j l + if l = i then P.1 j else 0)) r
  change (Q * F) * (Z' * X' * V) = Z' * (F * X') * (Q * V)
  ring

/-- A single actual originally padded syndrome branch, including its
literal CNOT network, native raw reports, measured ciphertext faults,
and exact surviving 42-key update. -/
theorem physicalSyndromeRead_literalPauli {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (P : CoordinateFrame v) (k : RegisterKeys v 78)
    (q : SyndromeRegisters (Pad (Positions v))) (D : RegisterBasis v 42 → Ref → ℂ)
    (hHonest : runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v))
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    let next := runSyndromeKeys k
    physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π k
      (syndromeCipherDataFault i P (syndromeReadProduct D (clearSyndromeAncillas v)))))) raw a r =
      extractedSyndromeAmplitude v π i P (syndromeReportKeys next) q raw *
        applyRegisterPads π (syndromeDataKeys next) (syndromeLivePauli i P D) a r := by
  dsimp only
  rw [runSyndromeCipher_applyRegisterPads,runSyndromeCipher_faultProduct i P D hHonest,physicalSyndromeRead_paddedPauli]

/-- The native syndrome extraction is linear separately in each
retained physical amplitude, including coherent Pauli expansions. -/
theorem runSyndromeCipher_sum_smul {Ref J : Type*} [Fintype J] {v : ℕ}
    (F : J → RegisterBasis v 78 → Ref → ℂ) (c : J → ℂ) :
    runSyndromeCipher (∑ j, c j • F j) = ∑ j, c j • runSyndromeCipher (F j) := by
  funext a r
  obtain ⟨p,x,z,rfl⟩ := packetWord_surj a
  rw [runSyndromeCipher_packet_pullback]
  simp only [Finset.sum_apply,Pi.smul_apply,runSyndromeCipher_packet_pullback]

/-- Faulting the full register below the pad is the same operation as
faulting only the live data part before attaching the clear checks. -/
theorem syndromeCipherDataFault_product {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ) (C : SyndromeRegisters (Report v → Unit → ℂ)) :
    syndromeCipherDataFault i P (syndromeReadProduct D C) = syndromeReadProduct (syndromeLivePauli i P D) C := by
  funext a r
  obtain ⟨p,x,z,rfl⟩ := packetWord_surj a
  have pd (j : Fin 3) (l : Fin 14) : syndromePacketWord p x z (syndromeDataSite j l) = p j l := by
    funext u
    simp [syndromePacketWord,syndromeBinaryWord,syndromeDataSite]
  have px (j c : Fin 3) : syndromePacketWord p x z (syndromeXSite j c) = x j c := by
    funext u
    simp [syndromePacketWord,syndromeBinaryWord,syndromeXSite]
  have pz (j : Fin 3) (c : Fin 9) : syndromePacketWord p x z (syndromeZSite j c) = z j c := by
    funext u
    simp [syndromePacketWord,syndromeBinaryWord,syndromeZSite]
  unfold syndromeCipherDataFault syndromeReadProduct syndromeLivePauli
  simp only [pd,px,pz,packetChart,dataWord_at]
  let Z' := ∏ j : Fin 3, ∏ c : Fin 9, C.1 j c (z j c) ()
  let X' := ∏ j : Fin 3, ∏ c : Fin 3, C.2 j c (x j c) ()
  let Q := ∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j i + P.1 j))
  let V := D (dataWord (fun j l => p j l + if l = i then P.1 j else 0)) r
  change Q * (Z' * X' * V) = Z' * X' * (Q * V)
  ring

/-- The literal unencrypted source preparation lies in the honest
syndrome sector, retaining arbitrary entangled auxiliary packets. -/
theorem clearSyndromeReadProduct_honest {Ref : Type*} (v : ℕ) (ψ : Blocks Logical → Ref → ℂ) :
    let φ := fun b r => encodeThree ψ (transversalBasis b) r
    let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
    runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v) := by
  dsimp only
  let φ := fun b r => encodeThree ψ (transversalBasis b) r
  let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
  let K : RegisterKeys v 78 := fun _ => ⟨0,0⟩
  have hState : syndromeReadProduct D (clearSyndromeAncillas v) =
      encodeRegister v 78 (Equiv.refl _) K (initializedSyndromeState φ) := by
    funext a r
    obtain ⟨⟨b,x,z⟩,rfl⟩ := (syndromeRegisterBasis (Report v)).symm.surjective a
    rw [initializedSyndrome_cipher_product]
    unfold syndromeReadProduct clearSyndromeAncillas
    simp only [Equiv.apply_symm_apply]
    have hd : syndromeDataKeys K = fun _ => ⟨0,0⟩ := rfl
    have hp₁ (j : Fin 3) (c : Fin 9) : (syndromeReportKeys K).1 j c = ⟨0,0⟩ := rfl
    have hp₂ (j c : Fin 3) : (syndromeReportKeys K).2 j c = ⟨0,0⟩ := rfl
    simp only [hd,D,hp₁,hp₂,encrypt,zero_dotProduct,sign_zero,one_mul,rawZIndex,add_zero,
      Equiv.coe_refl,Function.comp_id]
    let Z' := ∏ j : Fin 3, ∏ c : Fin 9, encodeWithTraps v zeroKet (z j c) ()
    let X' := ∏ j : Fin 3, ∏ c : Fin 3, encodeWithTraps v plusKet (x j c) ()
    change Z' * X' * D b r = D b r * X' * Z'
    ring
  have hFixed := runSyndromeCipher_clearHonest v ψ
  dsimp only at hFixed
  change runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) = _
  rw [hState]
  exact hFixed

end QSampVerif.TriorthogonalCCZ
