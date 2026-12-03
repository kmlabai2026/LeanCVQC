import Theorems.Lem_QSampVerif_NativeDistillationMixedBasis
import Theorems.Lem_QSampVerif_ProtocolDistillationFeedback
import Theorems.Lem_QSampVerif_GadgetMeasuredPad

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode CSS PauliBinary
open scoped Classical

noncomputable section

private abbrev Block (v : ℕ) := 3*7^v
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- The outcome for a single block after removing the physical shift
mask from the reported copy. The original endpoint and trap permutation
are used unchanged in the strict decoder. -/
def distillationDecodedBlock {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : Reports (blocks*Block v)) (child : Fin 3) (j : Fin blocks) : Option Bool :=
  (distillationBlockBasis orientation child j).decode v π ⟨0,0⟩
    (fun q => r child (finProdFinEquiv (j,finProdFinEquiv q)))

/-- The unpermuted plaintext report of one block, in the common
coordinate convention of the CSS support tests. -/
def distillationPlainBlock {v blocks : ℕ} (π : Equiv.Perm (Positions v))
    (r : Reports (blocks*Block v)) (child : Fin 3) (j : Fin blocks) : Word (Block v) :=
  trapUnpermute (flatTrapPermutation π) (fun q => r child (finProdFinEquiv (j,q)))

theorem distillationDecodedBlock_plain {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : Reports (blocks*Block v)) (child : Fin 3) (j : Fin blocks) :
    let b := if child = 1 then !orientation j else orientation j
    let u := distillationPlainBlock π r child j
    distillationDecodedBlock orientation π r child j =
      if b then
        if trapBlock u 2 = 0 then strictDecX (Steane.checks v) (trapBlock u 0) else none
      else
        if trapBlock u 1 = 0 then strictDecZ (Steane.checks v) (trapBlock u 0) else none := by
  intro b u
  let raw (q : Positions v) := r child (finProdFinEquiv (j,finProdFinEquiv q))
  have hBlock (i : Fin 3) : trapBlock u i = fun q => raw (π (i,q)) := by
    funext q
    change r child (finProdFinEquiv (j,finProdFinEquiv (π (finProdFinEquiv.symm (finProdFinEquiv (i,q)))))) = _
    rw [Equiv.symm_apply_apply]
  have hZ : rawZIndex π ⟨0,0⟩ raw = raw ∘ π := by
    simp only [rawZIndex,add_zero]
  have hX : rawXIndex π ⟨0,0⟩ raw = raw ∘ π := by
    simp only [rawXIndex,add_zero]
  have hData : dataPart (raw ∘ π) = trapBlock u 0 := (hBlock 0).symm
  have hPlus : plusPart (raw ∘ π) = trapBlock u 2 := (hBlock 2).symm
  have hZero : zeroTraps (raw ∘ π) ↔ trapBlock u 1 = 0 := by
    rw [hBlock]
    exact funext_iff.symm
  change (if b then MeasurementBasis.x else .z).decode v π ⟨0,0⟩ raw = _
  cases b with
  | false =>
    simp only [Bool.false_eq_true,if_false,MeasurementBasis.decode,decodeRawZ,hZ,hData]
    exact if_congr hZero rfl rfl
  | true =>
    simp only [if_true,MeasurementBasis.decode,decodeRawX,hX,hData,hPlus]

private theorem decodeSome_iff (condition : Prop) [Decidable condition] (o : Option Bool) (b : Bool) :
    (if condition then o else none) = some b ↔ condition ∧ o = some b := by
  by_cases h : condition <;> simp [h]

private theorem decodeValid_iff (condition : Prop) [Decidable condition] (o : Option Bool) :
    (if condition then o else none).isSome ↔ condition ∧ ∃ b, o = some b := by
  by_cases h : condition <;> cases o <;> simp [h]

/-- For the ordinary zero resources, the original decoded single-block
test is the strict CSS support test in the Z/X/Z frame. -/
theorem distillationDecodedZero_plain {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : Reports (blocks*Block v)) (j : Fin blocks)
    (hOrientation : orientation j = false) :
    acceptSingleDistillation (fun i => distillationDecodedBlock orientation π r i j) ↔
      trapZeroAcceptZ v (distillationPlainBlock π r 0 j) ∧
      trapZeroAcceptX v (distillationPlainBlock π r 1 j) ∧
      trapZeroAcceptZ v (distillationPlainBlock π r 2 j) := by
  unfold acceptSingleDistillation trapZeroAcceptZ trapZeroAcceptX
  simp only [distillationDecodedBlock_plain,hOrientation,show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide,if_false,if_true,Bool.false_eq_true,Bool.not_false,decodeSome_iff,
    decodeValid_iff]

/-- For the ordinary plus resources the original check uses X/Z/X.
The outer reports certify the logical plus outcome under the X decoder,
and the middle report is any valid Z decoding. -/
theorem distillationDecodedPlus_plain {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : Reports (blocks*Block v)) (j : Fin blocks)
    (hOrientation : orientation j = true) :
    let x (i : Fin 3) := distillationPlainBlock π r i j
    acceptSingleDistillation (fun i => distillationDecodedBlock orientation π r i j) ↔
      (trapBlock (x 0) 2 = 0 ∧ strictDecX (Steane.checks v) (trapBlock (x 0) 0) = some false) ∧
      (trapBlock (x 1) 1 = 0 ∧ ∃ b, strictDecZ (Steane.checks v) (trapBlock (x 1) 0) = some b) ∧
      (trapBlock (x 2) 2 = 0 ∧ strictDecX (Steane.checks v) (trapBlock (x 2) 0) = some false) := by
  dsimp only
  unfold acceptSingleDistillation
  simp only [distillationDecodedBlock_plain,hOrientation,show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide,if_false,if_true,Bool.false_eq_true,Bool.not_true,decodeSome_iff,
    decodeValid_iff]

private theorem decodedPairValid {α : Type} (o p : Option α) :
    o.isSome ∧ o = p ↔ ∃ b, o = some b ∧ p = some b := by
  cases o <;> cases p <;> simp [eq_comm]

/-- The original decoded equal-outcome test for each pair is its
strict unpermuted pair support test, with the literal endpoint
orientation on both outer and complementary reports. -/
theorem distillationDecodedPair_plain {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : Reports (blocks*Block v)) (pair : Fin 2 → Fin blocks)
    (hFirst : orientation (pair 0) = false) :
    acceptPairDistillation (fun i q => distillationDecodedBlock orientation π r i (pair q)) ↔
      ∀ i : Fin 3, trapPairAccept v (orientation (pair 1)) (decide (i = 1))
        (pairJoin (fun q => distillationPlainBlock π r i (pair q))) := by
  unfold acceptPairDistillation
  apply forall_congr'
  intro i
  rw [decodedPairValid]
  simp only [distillationDecodedBlock_plain,trapPairAccept,pairBlock_pairJoin]
  cases orientation (pair 1) <;> by_cases hMiddle : i = 1 <;>
    simp only [hFirst,hMiddle,if_pos,if_false,Bool.false_eq_true,
      Bool.not_false,Bool.not_true,decide_true,decide_false,Bool.xor_false,Bool.xor_true,decodeSome_iff] <;>
    change _ ↔ _ ∧ _ ∧ ∃ _, _ ∧ _ <;>
    aesop

private theorem bit_read (b : ZMod 2) : ((Bool.toNat (decide (b = 1)) : ℕ) : ZMod 2) = b := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with h | h <;> simp [h]

private theorem nativeBlockRaw_coordinate {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (r : Reports (blocks*Block v)) (x z : Fin 4 → Word (blocks*Block v))
    (child : Fin 3) (j : Fin blocks) (q : Positions v) :
    (nativeDistillationBlockReport orientation (distillationRawBits r) x z child j).raw q =
      r child (finProdFinEquiv (j,finProdFinEquiv q)) := by
  unfold nativeDistillationBlockReport distillationRawBits
  simp only [Equiv.symm_apply_apply]
  exact bit_read _

private theorem decodedReport_coordinate {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (k : Fin 4 → Key (blocks*Block v)) (r : Reports (blocks*Block v))
    (child : Fin 3) (j : Fin blocks) (q : Fin (Block v)) :
    let p := distillationBlockPattern (v := v) orientation
    let a := mixedDistillationPadUpdate p (fun m => (k m).1,fun m => (k m).2)
    decodeGadgetReport (distillationMixedKeySplit p k).2 r child (finProdFinEquiv (j,q)) =
      r child (finProdFinEquiv (j,q)) +
        if (if child = 1 then !orientation j else orientation j) then
          a.2 child.succ (finProdFinEquiv (j,q))
        else a.1 child.succ (finProdFinEquiv (j,q)) := by
  intro p a
  let i := finProdFinEquiv (j,q)
  change r child i + (distillationMixedKeySplit p k).2.1 (finProdFinEquiv (child,i)) = _
  change r child i + (if measuredPattern p (finProdFinEquiv (child,i)) then
    trapJoin (fun m => a.2 m.succ) (finProdFinEquiv (child,i)) else
    trapJoin (fun m => a.1 m.succ) (finProdFinEquiv (child,i))) = _
  simp only [p,i,distillationBlock_measuredPattern,trapJoin,Equiv.symm_apply_apply]

/-- The native typed decoder on the still-encrypted physical report
removes exactly the shift from the checked mixed-basis branch law. -/
theorem nativeDistillationBlock_decode {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → Key (blocks*Block v)) (r : Reports (blocks*Block v))
    (child : Fin 3) (j : Fin blocks) :
    let p := distillationBlockPattern (v := v) orientation
    let a := mixedDistillationPadUpdate p (fun m => (k m).1,fun m => (k m).2)
    let b := nativeDistillationBlockReport orientation (distillationRawBits r) a.1 a.2 child j
    b.basis.decode v π b.pad b.raw =
      distillationDecodedBlock orientation π (decodeGadgetReport (distillationMixedKeySplit p k).2 r) child j := by
  intro p a b
  let t := if child = 1 then !orientation j else orientation j
  have hBasis : b.basis = if t then .x else .z := rfl
  have hShift (q : Positions v) :
      decodeGadgetReport (distillationMixedKeySplit p k).2 r child (finProdFinEquiv (j,finProdFinEquiv q)) =
        b.raw q + if t then b.pad.z q else b.pad.x q := by
    rw [show b.raw q = r child (finProdFinEquiv (j,finProdFinEquiv q)) from
      nativeBlockRaw_coordinate orientation r a.1 a.2 child j q]
    exact decodedReport_coordinate orientation k r child j (finProdFinEquiv q)
  cases h : t
  · have hIndex : rawZIndex π b.pad b.raw = rawZIndex π ⟨0,0⟩
        (fun q => decodeGadgetReport (distillationMixedKeySplit p k).2 r child (finProdFinEquiv (j,finProdFinEquiv q))) := by
      funext q
      simp only [rawZIndex,Function.comp_apply,Pi.add_apply,add_zero]
      simpa only [h,Bool.false_eq_true,if_false] using (hShift (π q)).symm
    unfold distillationDecodedBlock
    change b.basis.decode v π b.pad b.raw = b.basis.decode v π ⟨0,0⟩ _
    simp only [hBasis,h,Bool.false_eq_true,if_false,MeasurementBasis.decode,decodeRawZ,hIndex]
  · have hIndex : rawXIndex π b.pad b.raw = rawXIndex π ⟨0,0⟩
        (fun q => decodeGadgetReport (distillationMixedKeySplit p k).2 r child (finProdFinEquiv (j,finProdFinEquiv q))) := by
      funext q
      simp only [rawXIndex,Function.comp_apply,Pi.add_apply,add_zero]
      simpa only [h,if_true] using (hShift (π q)).symm
    unfold distillationDecodedBlock
    change b.basis.decode v π b.pad b.raw = b.basis.decode v π ⟨0,0⟩ _
    simp only [hBasis,h,if_true,MeasurementBasis.decode,decodeRawX,hIndex]
    split <;> rfl

/-- The verifier's single-block or paired comparison on reports whose
physical measurement shift has already been removed. -/
def distillationDecodedCheck {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : Reports (blocks*Block v)) :
    Sum (Fin blocks) (Fin 2 → Fin blocks) → Prop
  | .inl j => acceptSingleDistillation (fun child => distillationDecodedBlock orientation π r child j)
  | .inr pair => acceptPairDistillation (fun child j => distillationDecodedBlock orientation π r child (pair j))

/-- The native verdict and decoded measurement branch use the same
strict single-block and paired comparisons. -/
theorem nativeDistillationCheck_decode {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → Key (blocks*Block v)) (r : Reports (blocks*Block v))
    (check : Sum (Fin blocks) (Fin 2 → Fin blocks)) :
    let p := distillationBlockPattern (v := v) orientation
    let a := mixedDistillationPadUpdate p (fun m => (k m).1,fun m => (k m).2)
    PreparationTreeKind.distillationCheckAccept π orientation (distillationRawBits r) a.1 a.2 check =
      decide (distillationDecodedCheck orientation π (decodeGadgetReport (distillationMixedKeySplit p k).2 r) check) := by
  intro p a
  have hRead (i : Fin 3) (j : Fin blocks) :
      let b := nativeDistillationBlockReport orientation (distillationRawBits r) a.1 a.2 i j
      b.basis.decode v π b.pad b.raw =
        distillationDecodedBlock orientation π (decodeGadgetReport (distillationMixedKeySplit p k).2 r) i j :=
    nativeDistillationBlock_decode orientation π k r i j
  cases check <;> simp only [PreparationTreeKind.distillationCheckAccept,distillationDecodedCheck,hRead] <;>
    exact Bool.decide_congr Iff.rfl

/-- All strict tests of the original Section 7 or Section 8 resource
bundle, expressed on the decoded report in original coordinates. -/
def preparationDistillationDecodedChecks (kind : PreparationTreeKind) (secret : Bool)
    {v : ℕ} (π : Equiv.Perm (Positions v)) (r : Reports (kind.resourceRows v)) : Prop :=
  ∀ check ∈ kind.distillationChecks secret, distillationDecodedCheck kind.distillationBlockOrientation π r check

/-- The original typed verifier verdict is the check used by the
physical accepted-branch law for every kind of four-ary resource. -/
theorem preparationDistillationVerdict_decode (kind : PreparationTreeKind) (secret : Bool)
    {v : ℕ} (π : Equiv.Perm (Positions v)) (k : Fin 4 → Key (kind.resourceRows v))
    (r : Reports (kind.resourceRows v)) :
    let p := kind.distillationOrientation v
    let a := mixedDistillationPadUpdate p (fun m => (k m).1,fun m => (k m).2)
    ((kind.distillationChecks secret).map (PreparationTreeKind.distillationCheckAccept π
      kind.distillationBlockOrientation (distillationRawBits r) a.1 a.2)).all id = true ↔
      preparationDistillationDecodedChecks kind secret π (decodeGadgetReport (distillationMixedKeySplit p k).2 r) := by
  intro p a
  have hCheck (check : Sum (Fin kind.logicalWires) (Fin 2 → Fin kind.logicalWires)) :
      PreparationTreeKind.distillationCheckAccept π kind.distillationBlockOrientation (distillationRawBits r)
        a.1 a.2 check =
      decide (distillationDecodedCheck kind.distillationBlockOrientation π
        (decodeGadgetReport (distillationMixedKeySplit p k).2 r) check) :=
    nativeDistillationCheck_decode kind.distillationBlockOrientation π k r check
  simp [List.all_eq_true,hCheck,preparationDistillationDecodedChecks]

end

end QSampVerif.Distillation
