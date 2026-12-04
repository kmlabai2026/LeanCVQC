import Theorems.Lem_QSampVerif_TriorthogonalSyndromeFaultRead
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeCipherFault

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary GardenHose
open scoped Matrix Classical

private abbrev A (v : ℕ) := SyndromeRegisters (Report v → Unit → ℂ)
private abbrev K (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private theorem dataChart {α : Type*} (a : Fin 78 → α) (r : Fin 3) (i : Fin 14) :
    (syndromeRegisterBasis α a).1 (transversalAddress i r) = a (syndromeDataSite r i) := by
  change a (syndromeSites (.inl (finProdFinEquiv.symm (transversalAddress i r)))) = _
  simp [transversalAddress,syndromeDataSite]

private theorem xChart {α : Type*} (a : Fin 78 → α) (r c : Fin 3) :
    (syndromeRegisterBasis α a).2.1 r c = a (syndromeXSite r c) := rfl

private theorem zChart {α : Type*} (a : Fin 78 → α) (r : Fin 3) (c : Fin 9) :
    (syndromeRegisterBasis α a).2.2 r c = a (syndromeZSite r c) := rfl

private theorem prod_chart (f : Fin 78 → ℂ) :
    (∏ j, f j) = (∏ s : Fin 42, (syndromeRegisterBasis ℂ f).1 s) *
      ((∏ j : Fin 3, ∏ c : Fin 3, (syndromeRegisterBasis ℂ f).2.1 j c) *
        ∏ j : Fin 3, ∏ c : Fin 9, (syndromeRegisterBasis ℂ f).2.2 j c) := by
  rw [← Equiv.prod_comp syndromeSites f,Fintype.prod_sum_type,Fintype.prod_sum_type]
  have hD : (∏ x : Fin 3 × Fin 14, f (syndromeSites (.inl x))) = ∏ s : Fin 42, (syndromeRegisterBasis ℂ f).1 s := by
    have h := Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) ((syndromeRegisterBasis ℂ f).1)
    exact h
  have hX : (∏ x : Fin 3 × Fin 3, f (syndromeSites (.inr (.inl x)))) =
      ∏ j : Fin 3, ∏ c : Fin 3, (syndromeRegisterBasis ℂ f).2.1 j c := by
    rw [Fintype.prod_prod_type]; rfl
  have hZ : (∏ z : Fin 3 × Fin 9, f (syndromeSites (.inr (.inr z)))) =
      ∏ j : Fin 3, ∏ c : Fin 9, (syndromeRegisterBasis ℂ f).2.2 j c := by
    rw [Fintype.prod_prod_type]; rfl
  rw [hD,hX,hZ]

private theorem rawZIndex_chart {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (a : RegisterBasis v 78) :
    syndromeRegisterBasis (Report v) (fun j => rawZIndex π (k j) (a j)) =
      (fun j => rawZIndex π (syndromeDataKeys k j) ((syndromeRegisterBasis (Report v) a).1 j),
       fun j c => rawZIndex π ((syndromeReportKeys k).2 j c) ((syndromeRegisterBasis (Report v) a).2.1 j c),
       fun j c => rawZIndex π ((syndromeReportKeys k).1 j c) ((syndromeRegisterBasis (Report v) a).2.2 j c)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext addr
    obtain ⟨⟨r,i⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective addr
    change (syndromeRegisterBasis (Report v) (fun j => rawZIndex π (k j) (a j))).1 (transversalAddress i r) =
      rawZIndex π (syndromeDataKeys k (transversalAddress i r))
      ((syndromeRegisterBasis (Report v) a).1 (transversalAddress i r))
    simp only [dataChart,syndromeDataKeys]
  · funext j c
    rfl
  · funext j c
    rfl

/-- The full original pad acts by its product of phases and its
permuted computational address, for arbitrary physical input. -/
theorem registerPads_explicit {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (D : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    applyRegisterPads π k D a r = (∏ j, sign ((k j).z ⬝ᵥ (a j + (k j).x))) *
      D (fun j => rawZIndex π (k j) (a j)) r := rfl

/-- The original pad phases and shifted addresses in the data, X-check
and Z-check coordinates, with arbitrary joint input amplitude. -/
theorem applyRegisterPads_syndromeCoordinates {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (φ : RegisterBasis v 78 → Ref → ℂ)
    (a : RegisterBasis v 42) (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) (r : Ref) :
    let E := syndromeRegisterBasis (Report v)
    let aK := syndromeDataKeys k
    let sK := syndromeReportKeys k
    let phase (key : Pad (Positions v)) (label : Report v) := sign (key.z ⬝ᵥ (label+key.x))
    applyRegisterPads π k φ (E.symm (a,x,z)) r =
      ((∏ j : Fin 42, phase (aK j) (a j)) * ((∏ j : Fin 3, ∏ c : Fin 3, phase (sK.2 j c) (x j c)) *
        (∏ j : Fin 3, ∏ c : Fin 9, phase (sK.1 j c) (z j c)))) *
      φ (E.symm (fun j => rawZIndex π (aK j) (a j),fun j c => rawZIndex π (sK.2 j c) (x j c),
        fun j c => rawZIndex π (sK.1 j c) (z j c))) r := by
  intro E aK sK phase
  let pos := E.symm (a,x,z)
  let h (j : Fin 78) := phase (k j) (pos j)
  have hPos : E pos = (a,x,z) := E.apply_symm_apply _
  have hData (j : Fin 42) : (syndromeRegisterBasis ℂ h).1 j = phase (aK j) (a j) := by
    obtain ⟨⟨d,i⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective j
    change (syndromeRegisterBasis ℂ h).1 (transversalAddress i d) = _
    rw [dataChart]
    have he := congrArg (fun w : RegisterBasis v 42 × ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) =>
      w.1 (transversalAddress i d)) hPos
    change (syndromeRegisterBasis (Report v) pos).1 (transversalAddress i d) = a (transversalAddress i d) at he
    rw [dataChart] at he
    rw [show h (syndromeDataSite d i) = phase (k (syndromeDataSite d i)) (pos (syndromeDataSite d i)) from rfl,he]
    change _ = phase (aK (transversalAddress i d)) (a (transversalAddress i d))
    unfold aK syndromeDataKeys
    rw [dataChart]
  have hX (j c : Fin 3) : (syndromeRegisterBasis ℂ h).2.1 j c = phase (sK.2 j c) (x j c) := by
    rw [xChart]
    have he := congrArg (fun w : RegisterBasis v 42 × ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) =>
      w.2.1 j c) hPos
    change (syndromeRegisterBasis (Report v) pos).2.1 j c = x j c at he
    rw [xChart] at he
    change phase (sK.2 j c) (pos (syndromeXSite j c)) = _
    rw [he]
  have hZ (j : Fin 3) (c : Fin 9) : (syndromeRegisterBasis ℂ h).2.2 j c = phase (sK.1 j c) (z j c) := by
    rw [zChart]
    have he := congrArg (fun w : RegisterBasis v 42 × ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) =>
      w.2.2 j c) hPos
    change (syndromeRegisterBasis (Report v) pos).2.2 j c = z j c at he
    rw [zChart] at he
    change phase (sK.1 j c) (pos (syndromeZSite j c)) = _
    rw [he]
  have hPhase := prod_chart h
  simp only [hData,hX,hZ] at hPhase
  have hShift := rawZIndex_chart π k pos
  change E (fun j => rawZIndex π (k j) (pos j)) = _ at hShift
  rw [hPos] at hShift
  rw [registerPads_explicit]
  change (∏ j, h j) * φ _ r = _
  rw [hPhase,← hShift,Equiv.symm_apply_apply]

/-- Apply the original independent pad keys to the three actual tensor
factors, preserving arbitrary ciphertext data and syndrome packets. -/
theorem applyRegisterPads_syndromeReadProduct {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 78) (D : RegisterBasis v 42 → Ref → ℂ) (C : A v) :
    applyRegisterPads π k (syndromeReadProduct D C) =
      syndromeReadProduct (applyRegisterPads π (syndromeDataKeys k) D)
        (fun j c => encrypt π ((syndromeReportKeys k).1 j c) (C.1 j c),
         fun j c => encrypt π ((syndromeReportKeys k).2 j c) (C.2 j c)) := by
  funext a r
  let W := syndromeRegisterBasis (Report v) a
  let f (j : Fin 78) := sign ((k j).z ⬝ᵥ (a j + (k j).x))
  let fD (s : Fin 42) := sign ((syndromeDataKeys k s).z ⬝ᵥ (W.1 s + (syndromeDataKeys k s).x))
  let fX (j c : Fin 3) := sign (((syndromeReportKeys k).2 j c).z ⬝ᵥ (W.2.1 j c + ((syndromeReportKeys k).2 j c).x))
  let fZ (j : Fin 3) (c : Fin 9) := sign (((syndromeReportKeys k).1 j c).z ⬝ᵥ (W.2.2 j c + ((syndromeReportKeys k).1 j c).x))
  have hd (s : Fin 42) : (syndromeRegisterBasis ℂ f).1 s = fD s := by
    obtain ⟨⟨j,i⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective s
    change (syndromeRegisterBasis ℂ f).1 (transversalAddress i j) = fD (transversalAddress i j)
    simp only [dataChart,syndromeDataKeys,fD,W,f]
  have hx (j c : Fin 3) : (syndromeRegisterBasis ℂ f).2.1 j c = fX j c := rfl
  have hz (j : Fin 3) (c : Fin 9) : (syndromeRegisterBasis ℂ f).2.2 j c = fZ j c := rfl
  have hPhase := prod_chart f
  simp only [hd,hx,hz] at hPhase
  simp only [registerPads_explicit,syndromeReadProduct]
  change (∏ j, f j) * _ = _
  rw [hPhase,rawZIndex_chart]
  unfold encrypt
  simp only [Finset.prod_mul_distrib,W,fD,fX,fZ]
  ring

/-- Apply the independent physical measured faults after extraction,
leaving all live data coordinates untouched. -/
noncomputable def syndromeMeasuredFault {Ref : Type*} {v : ℕ} (q : K v) :
    (RegisterBasis v 78 → Ref → ℂ) → (RegisterBasis v 78 → Ref → ℂ) :=
  applyRegisterPads (Equiv.refl _) (interleaveSyndromeKeys (fun _ => ⟨0,0⟩) q)

/-- In the literal packet chart the measured fault only changes the
separate syndrome amplitudes. -/
theorem syndromeMeasuredFault_product {Ref : Type*} {v : ℕ} (q : K v)
    (D : RegisterBasis v 42 → Ref → ℂ) (C : A v) :
    syndromeMeasuredFault q (syndromeReadProduct D C) =
      syndromeReadProduct D (fun j c => frame ((q.1 j c).z,(q.1 j c).x) (C.1 j c),
        fun j c => frame ((q.2 j c).z,(q.2 j c).x) (C.2 j c)) := by
  unfold syndromeMeasuredFault
  rw [applyRegisterPads_syndromeReadProduct]
  have hzero : applyRegisterPads (Equiv.refl _) (fun _ => ⟨0,0⟩) D = D := by
    funext a r
    simp [registerPads_explicit,rawZIndex]
  simp only [syndromeReportKeys,syndromeDataKeys,interleaveSyndromeKeys,Equiv.apply_symm_apply,hzero]
  rfl

private def zeroKet (b : Bool) (_ : Unit) : ℂ := if b then 0 else 1
private noncomputable def plusKet (b : Bool) (_ : Unit) : ℂ := hadamard b false

/-- The measured syndrome ancillas immediately after propagating an
under-pad Pauli on the distinguished input data coordinate. -/
noncomputable def clearSyndromePauliAncillas (v : ℕ) (i : Fin 14) (P : CoordinateFrame v) : A v :=
  (fun j c => frame (0,zCheckFlip i (P.1 j) c) (encodeWithTraps v zeroKet),
   fun j c => frame (xCheckFlip i (P.2 j) c,0) (encodeWithTraps v plusKet))

/-- Restoring the original independent pad table and then the fixed
measured ciphertext Pauli gives exactly the syndrome packet input of
the native read. -/
theorem paddedSyndromePauli_product {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (i : Fin 14) (P : CoordinateFrame v) (k : RegisterKeys v 78) (q : K v) (D : RegisterBasis v 42 → Ref → ℂ) :
    syndromeMeasuredFault q (applyRegisterPads π k (syndromeReadProduct D (clearSyndromePauliAncillas v i P))) =
      syndromeReadProduct (applyRegisterPads π (syndromeDataKeys k) D)
        (syndromeFaultAncillas v π i P (syndromeReportKeys k) q) := by
  rw [applyRegisterPads_syndromeReadProduct,syndromeMeasuredFault_product]
  rfl

/-- The exact originally padded native syndrome read at a fixed
propagated local Pauli keeps the actual data pads and raw reported rows. -/
theorem physicalSyndromeRead_paddedPauli {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (i : Fin 14) (P : CoordinateFrame v) (k : RegisterKeys v 78) (q : K v) (D : RegisterBasis v 42 → Ref → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    physicalSyndromeRead (syndromeMeasuredFault q (applyRegisterPads π k
      (syndromeReadProduct D (clearSyndromePauliAncillas v i P)))) raw a r =
      extractedSyndromeAmplitude v π i P (syndromeReportKeys k) q raw *
        applyRegisterPads π (syndromeDataKeys k) D a r := by
  rw [paddedSyndromePauli_product,physicalSyndromeRead_fault_ancillas]

/-- Coherent private records can be summed before applying the fixed
original physical pad. -/
theorem applyRegisterPads_sum_smul {Ref J : Type*} [Fintype J] {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (F : J → RegisterBasis v n → Ref → ℂ) (c : J → ℂ) :
    applyRegisterPads π k (∑ j, c j • F j) = ∑ j, c j • applyRegisterPads π k (F j) := by
  funext a r
  simp only [registerPads_explicit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem syndromeMeasuredFault_sum_smul {Ref J : Type*} [Fintype J] {v : ℕ}
    (q : K v) (F : J → RegisterBasis v 78 → Ref → ℂ) (c : J → ℂ) :
    syndromeMeasuredFault q (∑ j, c j • F j) = ∑ j, c j • syndromeMeasuredFault q (F j) :=
  applyRegisterPads_sum_smul (Equiv.refl _) _ F c

/-- The original preparation of padded ancillas can be represented by
one complete input pad around the exact initialized physical product. -/
theorem appendSyndromeCipher_applyRegisterPads {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (aux : K v)
    (D : RegisterBasis v 42 → Ref → ℂ) :
    appendSyndromeCipher π aux (applyRegisterPads π k D) =
      applyRegisterPads π (interleaveSyndromeKeys k aux) (syndromeReadProduct D
        (fun _ _ => encodeWithTraps v zeroKet,fun _ _ => encodeWithTraps v plusKet)) := by
  rw [applyRegisterPads_syndromeReadProduct]
  funext a r
  unfold appendSyndromeCipher syndromeReadProduct syndromeDataKeys syndromeReportKeys interleaveSyndromeKeys
  simp only [Equiv.apply_symm_apply]
  let b := syndromeRegisterBasis (Report v) a
  let Z' := ∏ j : Fin 3, ∏ c : Fin 9, encrypt π (aux.1 j c) (encodeWithTraps v zeroKet) (b.2.2 j c) ()
  let X' := ∏ j : Fin 3, ∏ c : Fin 3, encrypt π (aux.2 j c) (encodeWithTraps v plusKet) (b.2.1 j c) ()
  let V := applyRegisterPads π k D b.1 r
  change V * X' * Z' = Z' * X' * V
  ring

end QSampVerif.TriorthogonalCCZ
