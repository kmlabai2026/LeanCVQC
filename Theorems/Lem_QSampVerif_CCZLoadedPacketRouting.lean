import Theorems.Lem_QSampVerif_CCZNativeMeasuredPadTransport
import Theorems.Lem_QSampVerif_CCZRegisterPadTransport

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

private noncomputable def phaseAt {v : ℕ} (p : Pad (Positions v)) (a : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (a + p.x))

private theorem updatePhase_product {v n : ℕ} (keys : RegisterKeys v n) (i : Fin n)
    (q : Pad (Positions v)) (a : RegisterBasis v n) (b : Report v) :
    phaseAt q (a i) * (∏ j, phaseAt (keys j) (Function.update a i b j)) =
      phaseAt (keys i) b * (∏ j, phaseAt (Function.update keys i q j) (a j)) := by
  let f (j : Fin n) := phaseAt (keys j) (Function.update a i b j)
  let g (j : Fin n) := phaseAt (Function.update keys i q j) (a j)
  have hEq : (∏ j ∈ Finset.univ.erase i, f j) = ∏ j ∈ Finset.univ.erase i, g j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    simp only [f, g, Function.update_of_ne hn]
  change phaseAt q (a i) * (∏ j, f j) = phaseAt (keys i) b * (∏ j, g j)
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i), hEq,
    ← Finset.prod_erase_mul _ g (Finset.mem_univ i)]
  simp only [f, g, Function.update_self]
  ring

private theorem updateRawWords {v n : ℕ} (keys : RegisterKeys v n) (i : Fin n)
    (q : Pad (Positions v)) (a : RegisterBasis v n) (b : Report v)
    (π : Equiv.Perm (Positions v)) :
    (fun j => rawZIndex π (keys j) (Function.update a i b j)) =
    Function.update (fun j => rawZIndex π (Function.update keys i q j) (a j)) i
      (rawZIndex π (keys i) b) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

/-- Loading H reroutes the outgoing data pad to the actual fresh right
endpoint, independently of any entanglement in the input packets. -/
theorem loadedHadamardPreparation_pad_routing {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (left right : Pad (Positions v)) (keys : RegisterKeys v n)
    (ψ : LoadedHadamardBasis v n Ref → ℂ)
    (w : Fin 1 → BellRecord v) (s : RegisterBasis v n × Ref) :
    (loadedHadamardPreparation v n i Ref *ᵥ (fun x : LoadedHadamardBasis v n Ref =>
      encryptPair π left right (fun u d (a : RegisterBasis v n × Ref) =>
        applyRegisterPads π keys (fun y r => ψ ((u,d),y,r)) a.1 a.2) x.1.1 x.1.2 x.2)) (w,s) =
    encryptBellPackets v 1 π (fun _ => keys i) (fun _ => left) (fun x a =>
      applyRegisterPads π (Function.update keys i right)
        (fun y r => ψ (((x 0).2,y i),Function.update y i (x 0).1,r)) a.1 a.2) w s := by
  rw [loadedHadamardPreparation_apply]
  simp only [encryptPair, encryptBellPackets, applyRegisterPads, applyPacketPads, Fin.prod_univ_one,
    PauliBinary.sign_add, Function.update_self]
  rw [updateRawWords keys i right s.1 (w 0).1 π]
  let z := ψ ((rawZIndex π left (w 0).2,rawZIndex π right (s.1 i)),
    Function.update (fun j => rawZIndex π (Function.update keys i right j) (s.1 j)) i
      (rawZIndex π (keys i) (w 0).1),s.2)
  change (phaseAt left (w 0).2 * phaseAt right (s.1 i)) *
      ((∏ j, phaseAt (keys j) (Function.update s.1 i (w 0).1 j)) * z) =
    (phaseAt (keys i) (w 0).1 * phaseAt left (w 0).2) *
      ((∏ j, phaseAt (Function.update keys i right j) (s.1 j)) * z)
  calc
    _ = (phaseAt left (w 0).2 *
      (phaseAt right (s.1 i) * ∏ j, phaseAt (keys j) (Function.update s.1 i (w 0).1 j))) * z := by ring
    _ = _ := by rw [updatePhase_product keys i right s.1 (w 0).1]; ring

private abbrev OffControl {n : ℕ} (select : Fin 2 ↪ Fin n) := {j : Fin n // j ∉ Set.range select}

private theorem controlledPhases_relabel {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (slot : Fin 2 ↪ Fin 8 × Bool) (P Q : Fin 8 → Pad (Positions v))
    (keys : RegisterKeys v n) (hk : packetData P Q ∘ slot = keys ∘ select)
    (w : Fin 8 → BellRecord v) (rest : OffControl select → Report v) :
    let pad := packetData P Q
    let a := packetData (fun j => (w j).1) (fun j => (w j).2)
    let data := (selectedRegister select (Report v)).symm (a ∘ slot,rest)
    (∏ j : BellResourceSite slot, phaseAt (pad j.1) (a j.1)) *
      (∏ j, phaseAt (keys j) (data j)) =
      (∏ j : Fin 8, phaseAt (P j) (w j).1 * phaseAt (Q j) (w j).2) *
        (∏ j : OffControl select, phaseAt (keys j.1) (rest j)) := by
  dsimp only
  let pad := packetData P Q
  let a := packetData (fun j => (w j).1) (fun j => (w j).2)
  let data := (selectedRegister select (Report v)).symm (a ∘ slot,rest)
  let E : Fin 2 ⊕ BellResourceSite slot ≃ Fin 8 × Bool :=
    ((Equiv.ofInjective slot slot.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl fun j => j ∈ Set.range slot)
  let f (j : Fin 8 × Bool) := phaseAt (pad j) (a j)
  have hProd : (∏ j : Fin 8 × Bool, f j) =
      ∏ j : Fin 8, phaseAt (P j) (w j).1 * phaseAt (Q j) (w j).2 := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.prod_bool]
    exact mul_comm _ _
  have hSite : (∏ j : Fin 8 × Bool, f j) =
      (∏ j : Fin 2, f (slot j)) * (∏ j : BellResourceSite slot, f j.1) := by
    rw [← Equiv.prod_comp E f, Fintype.prod_sum_type]
    rfl
  have hBank :
      (∏ j, phaseAt (keys j) (data j)) =
      (∏ j : Fin 2, f (slot j)) * (∏ j : OffControl select, phaseAt (keys j.1) (rest j)) := by
    rw [← Equiv.prod_comp (selectedBankSplit select) (fun j => phaseAt (keys j) (data j)),
      Fintype.prod_sum_type]
    simp only [selectedBankSplit_chosen, selectedBankSplit_remaining, data,
      selectedRegister_symm_used, selectedRegister_symm_unused]
    have hKeys (j : Fin 2) : keys (select j) = pad (slot j) := (congrFun hk j).symm
    simp only [hKeys, f]
    rfl
  change (∏ j : BellResourceSite slot, f j.1) * (∏ j, phaseAt (keys j) (data j)) = _
  rw [← hProd, hSite, hBank]
  ring

private theorem controlledWords_relabel {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (slot : Fin 2 ↪ Fin 8 × Bool) (P Q : Fin 8 → Pad (Positions v))
    (keys : RegisterKeys v n) (hk : packetData P Q ∘ slot = keys ∘ select)
    (π : Equiv.Perm (Positions v)) (w : Fin 8 → BellRecord v)
    (rest : OffControl select → Report v) :
    let a := packetData (fun j => (w j).1) (fun j => (w j).2)
    let a' := packetData (fun j => rawZIndex π (P j) (w j).1)
      (fun j => rawZIndex π (Q j) (w j).2)
    let data := (selectedRegister select (Report v)).symm (a ∘ slot,rest)
    (fun j => rawZIndex π (keys j) (data j)) =
      (selectedRegister select (Report v)).symm (a' ∘ slot,fun j => rawZIndex π (keys j.1) (rest j)) := by
  dsimp only
  apply (selectedRegister select (Report v)).injective
  refine Prod.ext ?_ ?_
  · funext j
    simp only [selectedRegister_apply_used, Equiv.apply_symm_apply, Function.comp_apply,
      selectedRegister_symm_used]
    have hp := (congrFun hk j).symm
    change keys (select j) = packetData P Q (slot j) at hp
    rw [hp]
    rcases hs : slot j with ⟨u,b⟩
    cases b <;> rfl
  · simp only [selectedRegister_apply_unused, Equiv.apply_symm_apply, selectedRegister_symm_unused]

/-- Route the original data and all actually loaded controlled auxiliary
pads to their measured and surviving coordinates, with arbitrary joint
amplitudes on both upper and lower targets and the entire reference. -/
theorem loadedControlledPreparation_pad_routing {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (P Q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v))
    (keys : RegisterKeys v n)
    (hk : packetData P Q ∘ controlledInputSites split tr = keys ∘ select)
    (ψ : LoadedControlledBasis v (n := n) split tr Ref → ℂ) (w : Fin 8 → BellRecord v)
    (s : LoadedControlledSurvivors v select Ref) :
    let slot := controlledInputSites split tr
    let resourceKeys := fun j : BellResourceSite slot => packetData P Q j.1
    (loadedControlledPreparation v select split tr Ref *ᵥ
      (fun x : LoadedControlledBasis v (n := n) split tr Ref =>
        applyPacketPads π resourceKeys (fun u (_ : Unit) =>
          applyPacketPads π output (fun y (_ : Unit) =>
            applyRegisterPads π keys (fun z r => ψ ((u,y),z,r)) x.2.1 x.2.2) x.1.2 ())
          x.1.1 ())) (w,s) =
      encryptBellPackets v 8 π P Q (fun a out =>
        let packet := packetData (fun j => (a j).1) (fun j => (a j).2)
        applyPacketPads π output (fun y (_ : Unit) =>
          applyPacketPads π (fun j : OffControl select => keys j.1)
            (fun u r => ψ ((fun j => packet j.1,y),
              (selectedRegister select (Report v)).symm (packet ∘ slot,u),r))
            out.2.1 out.2.2) out.1 ()) w s := by
  dsimp only
  rw [loadedControlledPreparation_apply]
  let slot := controlledInputSites split tr
  let pad := packetData P Q
  let a := packetData (fun j => (w j).1) (fun j => (w j).2)
  let a' := packetData (fun j => rawZIndex π (P j) (w j).1) (fun j => rawZIndex π (Q j) (w j).2)
  let data := (selectedRegister select (Report v)).symm (a ∘ slot,s.2.1)
  have hResource (j : BellResourceSite slot) :
      rawZIndex π (pad j.1) (a j.1) = a' j.1 := by
    rcases hj : j.1 with ⟨i,b⟩
    cases b <;> rfl
  have hData := controlledWords_relabel select slot P Q keys hk π w s.2.1
  have hPhases := controlledPhases_relabel select slot P Q keys hk w s.2.1
  simp only [applyRegisterPads, applyPacketPads, encryptBellPackets, PauliBinary.sign_add]
  change (∏ j : BellResourceSite slot, phaseAt (pad j.1) (a j.1)) *
      ((∏ j, phaseAt (output j) (s.1 j)) *
        ((∏ j, phaseAt (keys j) (data j)) *
          ψ ((fun j => rawZIndex π (pad j.1) (a j.1),fun j => rawZIndex π (output j) (s.1 j)),
            (fun j => rawZIndex π (keys j) (data j)),s.2.2))) =
    (∏ j : Fin 8, phaseAt (P j) (w j).1 * phaseAt (Q j) (w j).2) *
      ((∏ j, phaseAt (output j) (s.1 j)) *
        ((∏ j : OffControl select, phaseAt (keys j.1) (s.2.1 j)) *
          ψ ((fun j => a' j.1,fun j => rawZIndex π (output j) (s.1 j)),
            (selectedRegister select (Report v)).symm (a' ∘ slot,fun j => rawZIndex π (keys j.1) (s.2.1 j)),
              s.2.2)))
  rw [show (fun j : BellResourceSite slot => rawZIndex π (pad j.1) (a j.1)) = (fun j => a' j.1)
    from funext hResource, hData]
  have hS (u b c z : ℂ) : u * (b * (c * z)) = (u * c) * (b * z) := by ring
  rw [hS, hS, hPhases]

/-- The final addressed X/Z packet separates from all surviving encrypted
packets with exactly the original last wire's independent pad. -/
theorem lastPacketPreparation_pad_routing {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (n + 1))
    (ψ : RegisterBasis v (n+1) → Ref → ℂ) (raw : Report v) (s : RegisterBasis v n × Ref) :
    (lastPacketPreparation v n Ref *ᵥ (fun x => applyRegisterPads π keys ψ x.1 x.2)) (raw,s) =
      encrypt π (keys (Fin.last n)) (fun b out =>
        applyRegisterPads π (keys ∘ Fin.castSucc) (fun y r => ψ (Fin.snoc y b) r) out.1 out.2) raw s := by
  rw [lastPacketPreparation_apply]
  simp only [applyRegisterPads, applyPacketPads, encrypt, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Function.comp_apply]
  let input : RegisterBasis v (n + 1) := Fin.snoc s.1 raw
  let upper : RegisterBasis v n := fun j => rawZIndex π (keys j.castSucc) (s.1 j)
  let last := rawZIndex π (keys (Fin.last n)) raw
  have h : (fun j => rawZIndex π (keys j) (input j)) = Fin.snoc upper last := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [input, last]
    · simp [input, upper]
  rw [h]
  change ((∏ j : Fin n, phaseAt (keys j.castSucc) (s.1 j)) * phaseAt (keys (Fin.last n)) raw) *
      ψ (Fin.snoc upper last) s.2 = phaseAt (keys (Fin.last n)) raw *
        ((∏ j : Fin n, phaseAt (keys j.castSucc) (s.1 j)) * ψ (Fin.snoc upper last) s.2)
  ring

/-- The literal loaded Bell matrix satisfies the transport condition of the
shared-residual theorem whenever the prepared Bell slots use the routed
physical pads. The surviving packet amplitudes may remain encrypted. -/
theorem preparePhysicalBellRead_pad_transport {C A : Type*}
    [Fintype C] [Fintype A] [DecidableEq A]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) (seed : C → ℂ)
    (ψ : (Fin n → BellRecord v) → A → ℂ)
    (hPad : ∀ w a, (P *ᵥ seed) (w,a) = encryptBellPackets v n π p q ψ w a) :
    preparePhysicalBellRead v n (Equiv.refl _) P *ᵥ seed =
      PauliBinary.sign (∑ i, let k := (cnotPadUpdate (p i) (q i)).1; k.x ⬝ᵥ k.z) •
        measuredBasisPad (physicalBellWordPad v n p q) (fun x =>
          measureRawPairs v n ψ (fun i => let a := (packBellWords v n).symm x.1 i;
            (a.1 ∘ π,a.2 ∘ π)) x.2) := by
  funext x
  obtain ⟨word,a⟩ := x
  let raw := (packBellWords v n).symm word
  have hWord : packBellWords v n raw = word := (packBellWords v n).apply_symm_apply word
  have hLoad : (fun w a => (P *ᵥ seed) (w,a)) = encryptBellPackets v n π p q ψ :=
    funext fun w => funext (hPad w)
  rw [← hWord, preparePhysicalBellRead_apply_physicalReport, sequentialBellReads_eq_measureRawPairs, hLoad]
  simpa only [Pi.smul_apply, smul_eq_mul] using nativeBellRead_pad_transport v n π p q ψ raw a

/-- The same literal loaded transport condition for a direct X or Z read. -/
theorem preparePhysicalDirectRead_pad_transport {C A : Type*}
    [Fintype C] [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (P : Matrix (Report v × A) C ℂ) (seed : C → ℂ) (ψ : Report v → A → ℂ)
    (hPad : ∀ w a, (P *ᵥ seed) (w,a) = encrypt π p ψ w a) :
    preparePhysicalDirectRead v basis (Equiv.refl _) P *ᵥ seed =
      PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) •
        measuredBasisPad (directWordPad v basis p) (fun x =>
          basis.amplitude ψ ((useReportWord v).symm x.1 ∘ π) x.2) := by
  funext x
  obtain ⟨word,a⟩ := x
  let raw := (useReportWord v).symm word
  have hWord : useReportWord v raw = word := (useReportWord v).apply_symm_apply word
  have hLoad : (fun w a => (P *ᵥ seed) (w,a)) = encrypt π p ψ := funext fun w => funext (hPad w)
  rw [← hWord, preparePhysicalDirectRead_apply_physicalReport, hLoad]
  simpa only [Pi.smul_apply, smul_eq_mul] using nativeDirectRead_pad_transport v basis π p ψ raw a

end QSampVerif.CCZInjection
