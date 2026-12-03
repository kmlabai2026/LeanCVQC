import Theorems.Lem_QSampVerif_CCZGroupedReadPads
import Theorems.Lem_QSampVerif_CCZNativeHadamardTwirl
import Theorems.Lem_QSampVerif_CCZNativeControlledTwirl
import Theorems.Lem_QSampVerif_CCZNativeLastReadTwirl
import Theorems.Lem_QSampVerif_CCZUseActiveKeys

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private abbrev Cipher (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref

/-- The addressed magic H pair is present in the input with its two physical
endpoint coordinates. It can be entangled with the entire incoming reference. -/
abbrev LoadedHadamardBasis (v n : ℕ) (Ref : Type*) :=
  BellRecord v × Cipher v n Ref

/-- Reassign the three relevant ciphertext packets without reading them.
The original addressed data and resource left endpoint enter the Bell cut;
the original right endpoint takes the live data position. -/
def loadedHadamardEquiv (v n : ℕ) (i : Fin n) (Ref : Type*) :
    ((Fin 1 → BellRecord v) × Cipher v n Ref) ≃ LoadedHadamardBasis v n Ref where
  toFun x := (((x.1 0).2,x.2.1 i), Function.update x.2.1 i (x.1 0).1,x.2.2)
  invFun x := (fun _ => (x.2.1 i,x.1.1), Function.update x.2.1 i x.1.2,x.2.2)
  left_inv x := by
    rcases x with ⟨w,a,r⟩
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
  right_inv x := by
    rcases x with ⟨⟨p,q⟩,a,r⟩
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]

private noncomputable def relabelMatrix {A B : Type*} (e : B ≃ A) : Matrix B A ℂ :=
  Matrix.of fun z y => if y = e z then 1 else 0

private theorem relabelMatrix_mulVec {A B : Type*} [Fintype A] (e : B ≃ A)
    (ψ : A → ℂ) (z : B) : (relabelMatrix e *ᵥ ψ) z = ψ (e z) := by
  simp only [relabelMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem relabelMatrix_unitary {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : B ≃ A) :
    (relabelMatrix e)ᴴ * relabelMatrix e = 1 ∧ relabelMatrix e * (relabelMatrix e)ᴴ = 1 := by
  constructor
  · have h : relabelMatrix e = (1 : Matrix A A ℂ).submatrix e id := by
      ext z y
      simp only [relabelMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq, eq_comm]
      by_cases he : y = e z <;> simp only [he, if_true, if_false]
    rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, Matrix.conjTranspose_one, Matrix.one_mul]
  · have h : relabelMatrix e = (1 : Matrix B B ℂ).submatrix id e.symm := by
      ext z y
      simp only [relabelMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      rw [← e.symm_apply_eq]
      simp only [eq_comm]
    rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Key-independent preparation when the physical resource has been loaded
already. The full register is simply permuted into Bell and survivor slots. -/
noncomputable def loadedHadamardPreparation (v n : ℕ) (i : Fin n) (Ref : Type*) :
    Matrix ((Fin 1 → BellRecord v) × Cipher v n Ref) (LoadedHadamardBasis v n Ref) ℂ :=
  relabelMatrix (loadedHadamardEquiv v n i Ref)

theorem loadedHadamardPreparation_apply {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (i : Fin n) (ψ : LoadedHadamardBasis v n Ref → ℂ)
    (w : Fin 1 → BellRecord v) (a : Cipher v n Ref) :
    (loadedHadamardPreparation v n i Ref *ᵥ ψ) (w,a) =
      ψ (((w 0).2,a.1 i),Function.update a.1 i (w 0).1,a.2) :=
  relabelMatrix_mulVec (loadedHadamardEquiv v n i Ref) ψ (w,a)

theorem loadedHadamardPreparation_unitary {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (i : Fin n) :
    let P := loadedHadamardPreparation v n i Ref
    Pᴴ * P = 1 ∧ P * Pᴴ = 1 :=
  relabelMatrix_unitary (loadedHadamardEquiv v n i Ref)

private abbrev OffControl {n : ℕ} (select : Fin 2 ↪ Fin n) :=
  {j : Fin n // j ∉ Set.range select}

abbrev LoadedControlledSurvivors (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n) (Ref : Type*) :=
  (Fin 4 → Report v) × ((OffControl select → Report v) × Ref)

/-- All original physical auxiliary packets are already present in the input.
The 14 measured auxiliaries are indexed by their prescribed Bell slots and
the four output endpoints keep the actual ordered controlled-gadget layout. -/
abbrev LoadedControlledBasis (v : ℕ) {n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :=
  ((BellResourceSite (controlledInputSites split tr) → Report v) × (Fin 4 → Report v)) ×
    Cipher v n Ref

private noncomputable def packetSites (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Fin 2 ⊕ BellResourceSite (controlledInputSites split tr) ≃ Fin 8 × Bool :=
  ((Equiv.ofInjective (controlledInputSites split tr) (controlledInputSites split tr).injective).sumCongr
    (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range (controlledInputSites split tr))

private def bellRecordSites (v : ℕ) : (Fin 8 → BellRecord v) ≃ ((Fin 8 × Bool) → Report v) where
  toFun w := packetData (fun i => (w i).1) (fun i => (w i).2)
  invFun p i := (p (i,false),p (i,true))
  left_inv w := by funext i; rfl
  right_inv p := by funext x; obtain ⟨i,b⟩ := x; cases b <;> rfl

private noncomputable def separateControlledSites (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    (Fin 8 → BellRecord v) ≃ ((Fin 2 → Report v) × (BellResourceSite (controlledInputSites split tr) → Report v)) :=
  (bellRecordSites v).trans ((Equiv.piCongrLeft' (fun _ : Fin 8 × Bool => Report v)
    (packetSites split tr).symm).trans (Equiv.sumArrowEquivProdArrow _ _ _))

/-- The pad-independent routing of the two data inputs and fourteen fresh
auxiliary packets to their actual controlled-gadget Bell input slots. -/
noncomputable def loadedControlledEquiv (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    ((Fin 8 → BellRecord v) × LoadedControlledSurvivors v select Ref) ≃
      LoadedControlledBasis v (n := n) split tr Ref where
  toFun x :=
    let routed := separateControlledSites v split tr x.1
    ((routed.2,x.2.1),(selectedRegister select (Report v)).symm (routed.1,x.2.2.1),x.2.2.2)
  invFun x :=
    let data := selectedRegister select (Report v) x.2.1
    ((separateControlledSites v split tr).symm (data.1,x.1.1),x.1.2,data.2,x.2.2)
  left_inv x := by
    rcases x with ⟨w,out,rest,r⟩
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.eta]
  right_inv x := by
    rcases x with ⟨⟨measured,out⟩,data,r⟩
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.eta]

noncomputable def loadedControlledPreparation (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    Matrix ((Fin 8 → BellRecord v) × LoadedControlledSurvivors v select Ref)
      (LoadedControlledBasis v (n := n) split tr Ref) ℂ :=
  relabelMatrix (loadedControlledEquiv v select split tr Ref)

theorem loadedControlledPreparation_apply {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (ψ : LoadedControlledBasis v (n := n) split tr Ref → ℂ)
    (w : Fin 8 → BellRecord v) (a : LoadedControlledSurvivors v select Ref) :
    (loadedControlledPreparation v select split tr Ref *ᵥ ψ) (w,a) =
      let packet := packetData (fun j => (w j).1) (fun j => (w j).2)
      ψ ((fun j : BellResourceSite (controlledInputSites split tr) => packet j.1,a.1),
        (selectedRegister select (Report v)).symm (packet ∘ controlledInputSites split tr,a.2.1),a.2.2) :=
  relabelMatrix_mulVec (loadedControlledEquiv v select split tr Ref) ψ (w,a)

theorem loadedControlledPreparation_unitary {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    let P := loadedControlledPreparation v select split tr Ref
    Pᴴ * P = 1 ∧ P * Pᴴ = 1 :=
  relabelMatrix_unitary (loadedControlledEquiv v select split tr Ref)

/-- The exact restoration of controlled output addresses, with the two lower
packets explicitly retained as an independent pair of basis coordinates. -/
noncomputable def loadedControlledOutputEquiv (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    LoadedControlledSurvivors v select Ref ≃ ((Fin 2 → Report v) × Cipher v n Ref) where
  toFun out := (controlledOutputLower tr out, controlledOutputRegister select tr out,out.2.2)
  invFun out := (fun j => if (tr j).1 then out.1 (tr j).2 else out.2.1 (select (tr j).2),
    (fun j => out.2.1 j.1),out.2.2)
  left_inv out := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j
      have h : tr.symm ((tr j).1,(tr j).2) = j := tr.symm_apply_apply j
      cases hb : (tr j).1 with
      | false => simpa [hb, controlledOutputRegister, selectedRegister_symm_used] using
          congrArg out.1 (by simpa [hb] using h)
      | true => simpa [hb, controlledOutputLower] using congrArg out.1 (by simpa [hb] using h)
    · funext j
      simp [controlledOutputRegister, selectedRegister_symm_unused]
  right_inv out := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j
      simp [controlledOutputLower]
    · change (selectedRegister select (Report v)).symm
        ((fun j => if (tr (tr.symm (false,j))).1 then out.1 (tr (tr.symm (false,j))).2
          else out.2.1 (select (tr (tr.symm (false,j))).2)),fun j => out.2.1 j.1) = out.2.1
      simp only [Equiv.apply_symm_apply, Bool.false_eq_true, if_false]
      have hParts : ((fun j : Fin 2 => out.2.1 (select j)),fun j : OffControl select => out.2.1 j.1) =
          selectedRegister select (Report v) out.2.1 := by
        ext <;> rfl
      rw [hParts, Equiv.symm_apply_apply]

/-- Native H loading applied to the literal initialized ciphertext resource,
with arbitrary already-padded incoming ciphertext amplitudes. -/
theorem loadedHadamardPreparation_initialized {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (first second : Pad (Positions v)) (ψ : RegisterBasis v n → Ref → ℂ)
    (w : Fin 1 → BellRecord v) (a : Cipher v n Ref) :
    (loadedHadamardPreparation v n i Ref *ᵥ
      (fun s : LoadedHadamardBasis v n Ref =>
        ψ s.2.1 s.2.2 * encryptedHadamardResource v π first second s.1.1 s.1.2)) (w,a) =
      ψ (Function.update a.1 i (w 0).1) a.2 *
        encryptedHadamardResource v π first second (w 0).2 (a.1 i) := by
  rw [loadedHadamardPreparation_apply]

/-- Native controlled-gadget loading applied to the actual initialized
auxiliary ciphertexts, with the working register kept entirely arbitrary. -/
theorem loadedControlledPreparation_initialized {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p q : Fin 8 → Pad (Positions v)) (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : RegisterBasis v n → Ref → ℂ)
    (w : Fin 8 → BellRecord v) (s : LoadedControlledSurvivors v select Ref) :
    (loadedControlledPreparation v select split tr Ref *ᵥ
      (fun s : LoadedControlledBasis v (n := n) split tr Ref =>
        ψ s.2.1 s.2.2 * controlledResourceCipher split tr π p q k c s.1.1 s.1.2)) (w,s) =
      let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
      ψ ((selectedRegister select (Report v)).symm (packet ∘ controlledInputSites split tr,s.2.1)) s.2.2 *
        controlledResourceCipher split tr π p q k c (fun j => packet j.1) s.1 := by
  rw [loadedControlledPreparation_apply]

private def hadamardCount (call : Fin 4) : ℕ := ![6,5,5,3] call

private def hadamardAddress (call : Fin 4) : Fin (hadamardCount call) :=
  ⟨![5,1,1,2] call, by fin_cases call <;> decide⟩

private def controlledCount (call : Fin 3) : ℕ := ![5,4,3] call

private def controlledSelect (call : Fin 3) : Fin 2 ↪ Fin (controlledCount call) :=
  useAddressPair
    ⟨![0,0,1] call, by fin_cases call <;> decide⟩
    ⟨![1,2,2] call, by fin_cases call <;> decide⟩
    (by fin_cases call <;> decide)

private def directCount (call : Fin 3) : ℕ := 5 - call

private def directBasis (call : Fin 3) : MeasurementBasis := if call = 0 then .x else .z

abbrev nativeHadamardCount := hadamardCount
abbrev nativeHadamardAddress := hadamardAddress
abbrev nativeControlledCount := controlledCount
abbrev nativeControlledSelect := controlledSelect
abbrev nativeDirectCount := directCount
abbrev nativeDirectBasis := directBasis

/-- Live decoded wires just before each read, plus the addressed resource
packets already in ciphertext and any additional entangled coordinates. -/
abbrev NativeUseGroup.loadedBasis (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*)
    (g : NativeUseGroup) : Type _ :=
  match g with
  | .hadamard call => LoadedHadamardBasis v (hadamardCount call) Ref
  | .controlled call => LoadedControlledBasis v (n := controlledCount call) split tr Ref
  | .direct call => Cipher v (directCount call + 1) Ref

/-- Surviving physical basis immediately after the Bell or direct cut,
including the physical controlled-gadget lower outputs. -/
abbrev NativeUseGroup.survivingBasis (v : ℕ) (Ref : Type*) (g : NativeUseGroup) : Type _ :=
  match g with
  | .hadamard call => Cipher v (hadamardCount call) Ref
  | .controlled call => LoadedControlledSurvivors v (controlledSelect call) Ref
  | .direct call => Cipher v (directCount call) Ref

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v Ref) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

private abbrev GroupWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- The actual native prepared cut on a complete loaded ciphertext, including
all prescribed basis changes and the strict shifted raw-report predicate.
Already loaded ciphertext is in its physical basis. The secret permutation
enters only the verifier predicate, which interprets the physical raw word. -/
noncomputable def loadedNativeUseRound {Out Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (GroupWord v g × Out) (GroupWord v g × g.survivingBasis v Ref) ℂ) :
    UseFreshRound (g.loadedBasis v split tr Ref) (g.survivingBasis v Ref) Out
      (GroupWord v g) (g.width v) :=
  match g with
  | .hadamard call =>
      let P := loadedHadamardPreparation v (hadamardCount call) (hadamardAddress call) Ref
      { physicalBellUseRound v 1 π P M (fun _ => raw.1 call) (fun _ => b.1 call) with
        prepare := preparePhysicalBellRead v 1 (Equiv.refl _) P }
  | .controlled call =>
      let P := loadedControlledPreparation v (controlledSelect call) split tr Ref
      { physicalBellUseRound v 8 π P M (raw.2.1 call) (b.2.1 call) with
        prepare := preparePhysicalBellRead v 8 (Equiv.refl _) P }
  | .direct call =>
      let basis := directBasis call
      let P := lastPacketPreparation v (directCount call) Ref
      { physicalDirectUseRound v basis π P M (raw.2.2 call) (useDecodedBit b.2.2 call) with
        prepare := preparePhysicalDirectRead v basis (Equiv.refl _) P }

/-- The loaded physical transport can be shared by every secret permutation,
fixed decoded refinement, and original raw branch. -/
theorem loadedNativeUseRound_prepare_independent {Out Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (g : NativeUseGroup) (π₁ π₂ : Equiv.Perm (Positions v))
    (raw₁ raw₂ : UseRawRecord v) (b₁ b₂ : UseDecodedRecord)
    (M₁ M₂ : Matrix (GroupWord v g × Out) (GroupWord v g × g.survivingBasis v Ref) ℂ) :
    (loadedNativeUseRound v split tr π₁ g raw₁ b₁ M₁).prepare =
      (loadedNativeUseRound v split tr π₂ g raw₂ b₂ M₂).prepare := by
  cases g <;> rfl

/-- With loaded ciphertext, the raw word indexes the actual physical direct
readout in the prescribed X or Z basis. -/
theorem preparePhysicalDirectRead_apply_physicalReport {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (P : Matrix (Report v × A) C ℂ)
    (ψ : C → ℂ) (raw : Report v) (a : A) :
    (preparePhysicalDirectRead v basis (Equiv.refl _) P *ᵥ ψ) (useReportWord v raw,a) =
      basis.amplitude (fun x b => (P *ᵥ ψ) (x,b)) raw a := by
  simpa only [Equiv.symm_apply_apply, Equiv.coe_refl, Function.comp_id] using
    preparePhysicalDirectRead_apply v basis (Equiv.refl _) P ψ (useReportWord v raw) a

/-- The packed raw Bell record extracts the actual sequential physical raw
Bell measurements when applied to a fully loaded state. -/
theorem preparePhysicalBellRead_apply_physicalReport {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (ψ : C → ℂ) (raw : Fin n → BellRecord v) (a : A) :
    (preparePhysicalBellRead v n (Equiv.refl _) P *ᵥ ψ) (packBellWords v n raw,a) =
      sequentialBellReads v n (fun x b => (P *ᵥ ψ) (x,b)) raw a := by
  rw [sequentialBellReads_eq_measureRawPairs]
  simpa only [Equiv.symm_apply_apply, Equiv.coe_refl, Function.comp_id, Prod.eta] using
    preparePhysicalBellRead_apply v n (Equiv.refl _) P ψ (packBellWords v n raw) a

theorem loadedNativeUseRound_attack {Out Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (GroupWord v g × Out) (GroupWord v g × g.survivingBasis v Ref) ℂ) :
    (loadedNativeUseRound v split tr π g raw b M).attack = keepMeasuredWord M := by
  cases g <;> rfl

/-- The original keys consumed by a single native read group, in the actual
physical packet basis before the Bell CNOTs and direct basis changes. -/
abbrev NativeUseGroup.measuredPads (v : ℕ) (g : NativeUseGroup) : Type :=
  match g with
  | .hadamard _ => Pad (Positions v) × Pad (Positions v)
  | .controlled _ => (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v))
  | .direct _ => Pad (Positions v)

noncomputable def NativeUseGroup.physicalWordPad (v : ℕ) (g : NativeUseGroup) :
    g.measuredPads v → GroupWord v g × GroupWord v g :=
  match g with
  | .hadamard _ => fun p => physicalBellWordPad v 1 (fun _ => p.1) (fun _ => p.2)
  | .controlled _ => fun p => physicalBellWordPad v 8 p.1 p.2
  | .direct call => directWordPad v (directBasis call)

noncomputable def NativeUseGroup.verifierAccepts (v : ℕ) (g : NativeUseGroup)
    (π : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b : UseDecodedRecord) :
    g.measuredPads v → Prop :=
  match g with
  | .hadamard call => fun p => decodeBell v π p.1 p.2 (raw.1 call) = some (b.1 call)
  | .controlled call => fun p => decodeBellPairs v 8 π p.1 p.2 (raw.2.1 call) =
      some (b.2.1 call)
  | .direct call => fun p => (directBasis call).decode v π p (raw.2.2 call) =
      some (useDecodedBit b.2.2 call)

/-- The original native verifier checks exactly the grouped round's shifted
raw word membership. The attack matrix does not enter this verifier check. -/
theorem loadedNativeUseRound_accept {Out Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (GroupWord v g × Out) (GroupWord v g × g.survivingBasis v Ref) ℂ)
    (p : g.measuredPads v) :
    let a := loadedNativeUseRound v split tr π g raw b M
    a.raw + (g.physicalWordPad v p).1 ∈ a.accept a.raw ↔ g.verifierAccepts v π raw b p := by
  cases g with
  | hadamard call =>
    dsimp only [loadedNativeUseRound, physicalBellUseRound, NativeUseGroup.physicalWordPad,
      NativeUseGroup.verifierAccepts]
    refine (physicalBellWordPad_accept v 1 π (fun _ => p.1) (fun _ => p.2)
      (fun _ => raw.1 call) (fun _ => b.1 call)).trans ?_
    rw [decodeBellPairs_eq_some]
    exact ⟨fun h => h 0,fun h _ => h⟩
  | controlled call =>
    exact physicalBellWordPad_accept v 8 π p.1 p.2 (raw.2.1 call) (b.2.1 call)
  | direct call =>
    exact physicalDirectUseRound_accept v (directBasis call) π
      (lastPacketPreparation v (directCount call) Ref) M (raw.2.2 call)
      (useDecodedBit b.2.2 call) p

end QSampVerif.CCZInjection
