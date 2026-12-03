import Theorems.Lem_QSampVerif_CCZNativeHonestFinalDecoder

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The original data-and-ancilla placement for the actual syndrome command. -/
noncomputable def syndromePlace : Fin 78 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.syndromePacket member) P.place

noncomputable def syndromeBasisReport (x : Qubits ambient) : SyndromeRegisters (Report v) :=
  syndromeRawPackets (HonestSourceEval.evalReport (nativeSyndromeEval (P.syndromePlace node member)) (36*(3*7^v)) x)

/-- The syndrome command's actual original readout gives its Z/X report in
exactly the analysis's register chart. -/
theorem syndromeBasisReport_eq (x : Qubits ambient) :
    let b := ambientPacketBasis (P.syndromePlace node member) x
    let a := syndromeRegisterBasis (Report v) b.1
    P.syndromeBasisReport node member x = (a.2.2,a.2.1) := by
  exact nativeSyndromeEval_rawPackets (P.syndromePlace node member) x

/-- The 42 unmeasured syndrome rows are literally the inverse decoder's
starting wires, in the same packet order. -/
theorem syndromeData_eq_decoderWorking (x : Qubits ambient) :
    (syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) x).1).1 =
      P.decoderWorkingReport node member 0 x := by
  funext j p
  let t : Fin 3 × Fin 14 := finProdFinEquiv.symm j
  change (ambientPacketBasis (P.syndromePlace node member) x).1 (syndromeDataSite t.1 t.2) p =
    P.decoderPacketReport x (node.decoderWorkingPackets member 0 j) p
  rw [ambientPacketBasis_used,node.decoderWorkingPackets_zero member]
  change packetBit (x (P.place (node.syndromePacket member (syndromeDataSite t.1 t.2),finProdFinEquiv p))) = _
  rfl

/-- Physical syndrome extraction with arbitrary joint reference, expressed
in the original public report and the next literal working register. -/
theorem syndromeEval_honest_factor {Ref : Type*} (memory : AmbientPacketReference (P.syndromePlace node member) → Ref)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (ψ : Blocks Logical → Ref → ℂ)
    (x : Qubits ambient) :
    let b := ambientPacketBasis (P.syndromePlace node member) x
    let raw := P.syndromeBasisReport node member x
    let next := runSyndromeKeys keys
    let φ := fun a t => encodeThree ψ (transversalBasis a) t
    runLayered (nativeSyndromeEval (P.syndromePlace node member)).circ
      (ambientPacketState (P.syndromePlace node member)
        (fun a r => encodeRegister v 78 π keys (initializedSyndromeState φ) a (memory r))) x =
      referenceSyndromeAmplitude v π (syndromeReportKeys next) (zeroSyndromePads v) raw *
        encodeRegister v 42 π (syndromeDataKeys next) φ (P.decoderWorkingReport node member 0 x) (memory b.2) := by
  intro b raw next φ
  let q := P.syndromePlace node member
  let φ' := fun a (r : AmbientPacketReference q) => φ a (memory r)
  let state := encodeRegister v 78 π keys (initializedSyndromeState φ')
  have he : state = fun a r => encodeRegister v 78 π keys (initializedSyndromeState φ) a (memory r) := by
    funext a r
    rfl
  have h := nativeSyndromeEval_run q state x
  rw [he] at h
  have hR : raw = ((syndromeRegisterBasis (Report v) b.1).2.2,(syndromeRegisterBasis (Report v) b.1).2.1) :=
    P.syndromeBasisReport_eq node member x
  have hD : (syndromeRegisterBasis (Report v) b.1).1 = P.decoderWorkingReport node member 0 x :=
    P.syndromeData_eq_decoderWorking node member x
  change _ = _
  refine h.trans ?_
  have hs := runHonestSyndromeRead_factor π keys (fun a r => ψ a (memory r)) raw
    (P.decoderWorkingReport node member 0 x) b.2
  dsimp only at hs
  change physicalSyndromeRead (runSyndromeCipher state)
    ((syndromeRegisterBasis (Report v) b.1).2.2,(syndromeRegisterBasis (Report v) b.1).2.1)
    (syndromeRegisterBasis (Report v) b.1).1 b.2 = _
  rw [← hR,hD]
  exact hs

/-- The source's local round 141 is this syndrome command on the same
original placed wires. -/
theorem roundEval_syndrome_eq
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    P.roundEval split tracks node member ⟨141,by decide⟩ = nativeSyndromeEval (P.syndromePlace node member) := rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
