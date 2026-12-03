import Theorems.Lem_QSampVerif_CCZNativeHonestFirstUse
import Theorems.Lem_QSampVerif_AuthenticatedLastRead

set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 4600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)

noncomputable def secondUseWorkingPlace : Fin 6 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place

noncomputable def secondUseReadPlace : Fin 1 × Fin (3*7^v) ↪ Fin ambient where
  toFun p := P.secondUseWorkingPlace node member i (5,p.2)
  inj' := fun _ _ h => Prod.ext (Subsingleton.elim _ _)
    (congrArg (Prod.snd : Fin 6 × Fin (3*7^v) → Fin (3*7^v)) ((P.secondUseWorkingPlace node member i).injective h))

private theorem secondUseReadPlace_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    (cczUseReadSplit 1).selected (P.useReadPlace node member split tracks i 1) = P.secondUseReadPlace node member i := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change Fin 1 at r
  rw [Subsingleton.elim r 0]
  rfl

theorem secondUseRead_placement (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    (cczUseReadSplit 1).selected (P.useReadPlace node member split tracks i 1) = P.secondUseReadPlace node member i :=
  P.secondUseReadPlace_eq node member i split tracks

private theorem secondUseRead_off (r : Fin 5) (j : Fin (3*7^v)) :
    P.secondUseWorkingPlace node member i (r.castSucc,j) ∉ Set.range (P.secondUseReadPlace node member i) := by
  rintro ⟨⟨a,k⟩,h⟩
  change P.secondUseWorkingPlace node member i (5,k) = _ at h
  exact Fin.castSucc_ne_last r (congrArg Prod.fst ((P.secondUseWorkingPlace node member i).injective h)).symm

/-- The complete old working basis after the first H, with the measured
trailing packet ready to be removed. -/
noncomputable def secondUseWorkingFiberBase (r : AmbientPacketReference (P.secondUseWorkingPlace node member i)) : Qubits ambient :=
  (ambientPacketBasis (P.secondUseWorkingPlace node member i)).symm (0,r)

noncomputable def secondUseReadFiberBase (r : AmbientPacketReference (P.secondUseReadPlace node member i)) : Qubits ambient :=
  (ambientPacketBasis (P.secondUseReadPlace node member i)).symm (0,r)

noncomputable def secondUseRemaining (x : Qubits ambient) : RegisterBasis v 5 :=
  fun j => (ambientPacketBasis (P.secondUseWorkingPlace node member i) x).1 j.castSucc

private theorem secondUseRemaining_fiber (x : Qubits ambient) :
    P.secondUseRemaining node member i (P.secondUseReadFiberBase node member i
      (ambientPacketBasis (P.secondUseReadPlace node member i) x).2) = P.secondUseRemaining node member i x := by
  let q := P.secondUseReadPlace node member i
  let z := P.secondUseReadFiberBase node member i (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  funext r p
  unfold secondUseRemaining
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  let k := P.secondUseWorkingPlace node member i (r.castSucc,finProdFinEquiv p)
  have hh := ambientPacketBasis_unused q z ⟨k,P.secondUseRead_off node member i r (finProdFinEquiv p)⟩
  rw [hz] at hh
  exact congrArg packetBit hh.symm

private theorem secondUseWorking_snoc (x : Qubits ambient) :
    (ambientPacketBasis (P.secondUseWorkingPlace node member i) x).1 = Fin.snoc (P.secondUseRemaining node member i x)
      ((ambientPacketBasis (P.secondUseReadPlace node member i) x).1 0) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc]
    rfl

/-- The next literal group applies the transversal CNOT from the first
H recipient and then measures it in X, leaving five original live packets. -/
theorem secondUseCommand_honestPhysical {Ref : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (memory : Qubits ambient → Ref) (φ : RegisterBasis v 6 → Ref → ℂ) (x : Qubits ambient)
    (hWorking : ∀ y, memory (P.secondUseWorkingFiberBase node member i
      (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).2) = memory y)
    (hRead : ∀ y, memory (P.secondUseReadFiberBase node member i
      (ambientPacketBasis (P.secondUseReadPlace node member i) y).2) = memory y) :
    let work := P.secondUseWorkingPlace node member i
    let read := P.secondUseReadPlace node member i
    let b := (ambientPacketBasis read x).1 0
    let ψ : QState ambient := fun y => φ (ambientPacketBasis work y).1 (memory y)
    runLayered (packetCliffordEval (cczUseReadGateWord 1) (cczUseReadWord 1) (P.useReadPlace node member split tracks i 1)).circ ψ x =
      physicalReadLast .x b (physicalCNOTAt (useAddressPair 5 2 (by decide)) φ) (P.secondUseRemaining node member i x) (memory x) := by
  intro work read b ψ
  let q := P.useReadPlace node member split tracks i 1
  let before : Layered ambient := (cczUseReadSplit 1).beforeCircuit q
  let after : Layered ambient := (nativePacketReadEval .x read).circ
  have hAfter : (EvalCircuit.restrictWires ((cczUseReadSplit 1).finalEval q)
      ((cczUseReadSplit 1).read.eval_wires ((cczUseReadSplit 1).selected q))).1 = after := by
    have he : (cczUseReadSplit 1).finalEval q = nativePacketReadEval .x read := by
      change nativePacketReadEval .x ((cczUseReadSplit 1).selected q) = _
      rw [P.secondUseReadPlace_eq node member i split tracks]
    exact congrArg Prod.fst (EvalCircuit.restrictWires_congr _ (show (nativePacketReadEval .x read).N = ambient from rfl) he)
  have hSplit := cczUseEval_run_before_after 1 q ψ
  dsimp only at hSplit
  rw [hAfter] at hSplit
  rw [hSplit]
  let χ (a : RegisterBasis v 6) (r : AmbientPacketReference work) := φ a (memory (P.secondUseWorkingFiberBase node member i r))
  have hInput : ψ = ambientPacketState work χ := by
    funext y
    change φ (ambientPacketBasis work y).1 (memory y) =
      φ (ambientPacketBasis work y).1 (memory (P.secondUseWorkingFiberBase node member i (ambientPacketBasis work y).2))
    rw [hWorking y]
  let f := physicalCNOTAt (useAddressPair (5 : Fin 6) 2 (by decide)) φ
  have hPre : runLayered before (ambientPacketState work χ) = fun y => f (ambientPacketBasis work y).1 (memory y) := by
    have h := P.secondUsePrelude_run node member split tracks i χ
    dsimp only at h
    change runLayered before (ambientPacketState work χ) = _ at h
    rw [h]
    funext y
    change f (ambientPacketBasis work y).1 (memory (P.secondUseWorkingFiberBase node member i (ambientPacketBasis work y).2)) = _
    rw [hWorking y]
  let f' (u : Report v) (r : AmbientPacketReference read) :=
    let y := P.secondUseReadFiberBase node member i r
    f (Fin.snoc (P.secondUseRemaining node member i y) u) (memory y)
  have hState : (fun y => f (ambientPacketBasis work y).1 (memory y)) = ambientPacketState read (fun a => f' (a 0)) := by
    funext y
    unfold ambientPacketState f'
    dsimp only
    rw [P.secondUseWorking_snoc node member i y,P.secondUseRemaining_fiber node member i y,hRead y]
  change runLayered after (runLayered before ψ) x = _
  rw [hInput,hPre,hState]
  refine (nativePacketReadEval_amplitude .x read f' x).trans ?_
  rw [physicalReadLast_eq_basisAmplitude]
  unfold MeasurementBasis.amplitude TrapCode.fourier f'
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [P.secondUseRemaining_fiber node member i x,hRead x]

/-- The second actual command gives the final verifier's strict X result
and the encoded five-packet logical branch after the second prelude CNOT. -/
theorem secondUseCommand_honestFactor {Ref : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 6)
    (ψ : Qubits 6 → Ref → ℂ) (x : Qubits ambient)
    (hWorking : ∀ y, memory (P.secondUseWorkingFiberBase node member i
      (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).2) = memory y)
    (hRead : ∀ y, memory (P.secondUseReadFiberBase node member i
      (ambientPacketBasis (P.secondUseReadPlace node member i) y).2) = memory y) :
    let a := P.secondUseRemaining node member i x
    let b := (ambientPacketBasis (P.secondUseReadPlace node member i) x).1 0
    let g := useAddressPair (5 : Fin 6) 2 (by decide)
    let k := registerCNOTKeys g keys
    let E := packetCliffordEval (cczUseReadGateWord 1) (cczUseReadWord 1) (P.useReadPlace node member split tracks i 1)
    runLayered E.circ (fun y => encodeRegister v 6 π keys ψ
      (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).1 (memory y)) x =
      match decodeRawX (strictDecX (Steane.checks v)) π (k 5) b with
      | none => 0
      | some label => xBranchScale v (k 5) b *
          encodeRegister v 5 π (fun j => k j.castSucc) (logicalReadLast .x label (logicalCNOTAt g ψ)) a (memory x) := by
  intro a b g k E
  have hCipher : physicalCNOTAt g (encodeRegister v 6 π keys ψ) =
      encodeRegister v 6 π k (logicalCNOTAt g ψ) := by
    funext y m
    exact physicalCNOTAt_factor g π keys ψ y m
  refine (P.secondUseCommand_honestPhysical node member i split tracks memory (encodeRegister v 6 π keys ψ)
    x hWorking hRead).trans ?_
  change physicalReadLast .x b (physicalCNOTAt g (encodeRegister v 6 π keys ψ)) a (memory x) = _
  rw [hCipher]
  exact physicalReadLast_x π k (logicalCNOTAt g ψ) b a (memory x)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
