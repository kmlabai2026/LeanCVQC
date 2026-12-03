import Theorems.Lem_QSampVerif_CCZNativePlacedUseSyndromeInput

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- The initial logical plus rows of the three outer code blocks. -/
noncomputable def outerEncodedPlus (a : Qubits 42) : ℂ :=
  encodeThree (fun _ (_ : Unit) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * (1 : ℂ)) (transversalBasis a) ()

private theorem encodeRegister_initOuter_spectator {Ref : Type*} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 42) (η : Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    encodeRegister v 42 π keys (fun b t => initializeThreeOuterBlocks η (transversalBasis b) t) a r =
      encodeRegister v 42 π keys (fun b (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1)
        (transversalBasis b) ()) a () * η r := by
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  unfold initializeThreeOuterBlocks
  split <;> simp_all only [zero_mul,mul_zero,mul_one,mul_assoc]

private theorem encodeRegister_encodedOuter_spectator {Ref : Type*} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 42) (η : Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    encodeRegister v 42 π keys (fun b t => encodeThree (fun _ u => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η u)
      (transversalBasis b) t) a r =
      encodeRegister v 42 π keys (fun b (_ : Unit) => outerEncodedPlus b) a () * η r := by
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  have h : encodeThree (fun _ u => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η u) (transversalBasis b) r =
      outerEncodedPlus b * η r := by
    unfold outerEncodedPlus encodeThree
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    split <;> simp_all only [zero_mul,mul_one,mul_assoc]
  rw [h,mul_assoc]

/-- The native outer encoder on the original core preserves an arbitrary
amplitude on disjoint packet resources, including the supplied child bank. -/
theorem outerEncoder_originalResourceProduct (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (resources : QState ambient)
    (hIndependent : ∀ x, let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
      resources ((ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2)) = resources x) :
    let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let initial : QState ambient := fun x => encodeRegister v 42 π keys
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
        (ambientPacketBasis q x).1 () * resources x
    runLayered (nativeOuterEncoderEval q).circ initial =
      fun x => encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys) (fun a (_ : Unit) => outerEncodedPlus a)
        (ambientPacketBasis q x).1 () * resources x := by
  intro q initial
  let η (r : AmbientPacketReference q) := resources ((ambientPacketBasis q).symm (0,r))
  let φ := fun a r => initializeThreeOuterBlocks η (transversalBasis a) r
  let χ := fun a r => encodeThree (fun _ u => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η u) (transversalBasis a) r
  have hIn : initial = ambientPacketState q (encodeRegister v 42 π keys φ) := by
    funext x
    change _ = encodeRegister v 42 π keys φ (ambientPacketBasis q x).1 (ambientPacketBasis q x).2
    rw [encodeRegister_initOuter_spectator π keys η]
    exact congrArg (_ * ·) (hIndependent x).symm
  have hRun : runLayered (nativeOuterEncoderEval q).circ (ambientPacketState q (encodeRegister v 42 π keys φ)) =
      ambientPacketState q (encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys) χ) :=
    (nativeOuterEncoderEval_run q _).trans (congrArg (ambientPacketState q) (prepareThreeOuterCipher π keys η))
  let C : Layered ambient := (nativeOuterEncoderEval q).circ
  change @runLayered ambient C initial = _
  rw [hIn]
  refine hRun.trans ?_
  funext x
  change encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys) χ
    (ambientPacketBasis q x).1 (ambientPacketBasis q x).2 = _
  rw [encodeRegister_encodedOuter_spectator π (runThreeBlockCnotKeys outerEncoderGates keys) η]
  exact congrArg (_ * ·) (hIndependent x)

/-- All original node commands after the three outer code encoders, with
separate original measurement records for injection, syndrome and decoder. -/
noncomputable def projectPlacedNodeFromEncoded (useRaw : Fin 14 → UseBankReports v)
    (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v)
    (input : QState ambient) : QState ambient :=
  let fromUse := P.projectNodeUseLayer node member split tracks useRaw input
  let fromSyndrome := P.syndromeDecoderBranch node member syndromeRaw fromUse
  let fromDecoder := runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ fromSyndrome
  P.decoderCommandPrefix node member split tracks decoderRaw fromDecoder 11

/-- Honest amplitudes on the three retained packets, reduced to one
three-bit local column identity per injection and the original independent
syndrome/decoder resource factor. The outcome indices are the literal raw
words of all 153 commands after the initial outer encoder. -/
theorem projectPlacedNodeFromEncoded_retained {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42) (syndromeKeys : RegisterKeys v 78)
    (decoderKeys : DecoderPairKeys v) (useRaw : Fin 14 → UseBankReports v)
    (syndromeRaw : SyndromeRegisters (Report v)) (decoderRaw : Fin 11 → BellRecord v)
    (resource gain : Fin 14 → BankBasis v → ℂ) (η : QState ambient)
    (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x)
    (hLocal : ∀ i d, useBankBranch node member split tracks useRaw i (useBankEncodedInput π keys resource i d) =
      useBankEncodedOutput node member π (syndromeDataKeys syndromeKeys) gain i d)
    (memory : Qubits ambient → Ref) (discarded : Ref → ℂ)
    (hLoaded : ∀ x, encodeRegister v 42 π (syndromeDataKeys syndromeKeys) (fun a (_ : Unit) =>
      let z := transversalBasis a
      PauliBinary.sign (parity z.1 z.2.1 z.2.2) * outerEncodedPlus a)
        (P.decoderWorkingReport node member 0 x) () * P.useBankProduct node member gain η x =
      P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys discarded x)
    (hSyndromeMemory : ∀ x, memory (P.syndromeFiberBase node member
      (ambientPacketBasis (P.syndromePlace node member) x).2) = memory x)
    (hOuterMemory : ∀ x, memory (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = memory x)
    (hBellMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (final : RegisterKeys v 42) (c : ℂ)
    (hAccepted : decoderFramePrefix π decoderKeys decoderRaw
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndromeKeys))) 11 = some (final,c)) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let input : QState ambient := fun x => encodeRegister v 42 π keys (fun a (_ : Unit) => outerEncodedPlus a)
      (ambientPacketBasis place x).1 () * P.useBankProduct node member resource η x
    let state := P.projectPlacedNodeFromEncoded node member split tracks useRaw syndromeRaw decoderRaw input
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys syndromeKeys)) (zeroSyndromePads v) syndromeRaw
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, P.syndromeBasisReport node member x = syndromeRaw →
        (∀ g, P.decoderBasisBellReport node member g x = decoderRaw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        state x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept *
          (discarded (memory x) * coeff)) * outside rest) := by
  intro place input state coeff
  have hUse : P.projectNodeUseLayer node member split tracks useRaw input =
      P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys discarded := by
    have h := P.projectNodeUseLayer_syndromeInput node member split tracks π keys (syndromeDataKeys syndromeKeys)
      useRaw outerEncodedPlus resource gain η hη hLocal
    dsimp only at h
    change P.projectNodeUseLayer node member split tracks useRaw input = _ at h
    exact h.trans (funext hLoaded)
  unfold state projectPlacedNodeFromEncoded
  rw [hUse]
  exact P.honestSyndromeFinalDecoder_retained node member memory split tracks π syndromeKeys decoderKeys syndromeRaw decoderRaw
    discarded final c hSyndromeMemory hOuterMemory hBellMemory hAccepted

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
