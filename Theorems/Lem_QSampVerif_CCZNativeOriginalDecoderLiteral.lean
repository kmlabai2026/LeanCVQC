import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPads
import Theorems.Lem_QSampVerif_CCZNativeOriginalStaticReadout
import Theorems.Lem_QSampVerif_NativePacketOriginalPadReplay

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9200
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection PauliBinary Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev PairPad (v : ℕ) := Pad (Positions v) × Pad (Positions v)
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (BellWidth v)

/-- The strict original two-packet Bell record from the clipped complete
prover reply. -/
def originalDecoderClippedBell (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) : BellRecord v :=
  nativeSingleBellRawEquiv v (fun i => ((List.ofFn raw).take cap).getD i.val false)

/-- The associated original physical measured word, with every
uninspected reply bit remaining in the native ciphertext response. -/
def originalDecoderBellSelector (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) : Word v :=
  packBellWords v 1 (fun _ => originalDecoderClippedBell v cap raw)

/-- The guard for the exact successful mathematical refinements of
the original eleven Bell commands. Short original replies fail. -/
noncomputable def originalDecoderLiteralReadPath {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) : NativePacketReadPath ambient (fun _ => BellWidth v) :=
  F.readPath (fun _ => originalDecoderBellSelector v cap) (fun k =>
    if h : k < 11 then
      if 2*(3*7^v) ≤ ((List.ofFn (F.raw k)).take cap).length then strictBellWords v 1 π (fun _ => decoded ⟨k,h⟩) else ∅
    else ∅)

private theorem originalDecoderBellGuard {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (p : Fin 11 → PairPad v) (i : Fin 11) :
    let path := originalDecoderLiteralReadPath cap F π decoded
    let z := physicalBellWordPad v 1 (fun _ => (p i).1) (fun _ => (p i).2)
    path.select i (path.raw i)+z.1 ∈ path.accept i ↔
      2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length ∧
        decodeBell v π (p i).1 (p i).2 (originalDecoderClippedBell v cap (F.raw i)) = some (decoded i) := by
  intro path z
  let raw := (List.ofFn (F.raw i)).take cap
  change originalDecoderBellSelector v cap (F.raw i)+z.1 ∈
    (if h : i.val < 11 then if 2*(3*7^v) ≤ raw.length then strictBellWords v 1 π (fun _ => decoded ⟨i.val,h⟩) else ∅ else ∅) ↔ _
  rw [dif_pos i.isLt]
  by_cases hWidth : 2*(3*7^v) ≤ raw.length
  · rw [if_pos hWidth]
    simp only [show 2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length from hWidth,true_and]
    unfold originalDecoderBellSelector
    rw [physicalBellWordPad_accept,decodeBellPairs_eq_some]
    exact ⟨fun h => h 0,fun h _ => h⟩
  · rw [if_neg hWidth]
    simp only [Finset.notMem_empty,show ¬ 2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length from hWidth,false_and]

theorem originalDecoderLiteralReadPath_passes {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (p : Fin 11 → PairPad v) :
    (originalDecoderLiteralReadPath cap F π decoded).passes 0 11 (originalDecoderPadTape v p) ↔
      ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length ∧
        decodeBell v π (p i).1 (p i).2 (originalDecoderClippedBell v cap (F.raw i)) = some (decoded i) := by
  rw [originalDecoderPadTape_table,NativePacketReadPath.passes_table]
  apply forall_congr'
  intro i
  let path := originalDecoderLiteralReadPath cap F π decoded
  let z := physicalBellWordPad v 1 (fun _ => (p i).1) (fun _ => (p i).2)
  let test (k : ℕ) := path.select k (path.raw k)+z.1 ∈ path.accept k
  change test (0+i.val) ↔ _
  rw [Nat.zero_add]
  exact originalDecoderBellGuard cap F π decoded p i

/-- The complete original physical arbitrary-prover density through
the eleven original decoder replies. The same outside operator is
carried through the native Bell word average to the retained chart. -/
theorem originalDecoderLiteralLayer_density {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (T : Matrix Ref Ref ℂ)
    (G : Matrix (Qubits ambient) (OriginalDecoderBasis v Ref 0) ℂ) (ψ : OriginalDecoderBasis v Ref 0 → ℂ) :
    let m : ℕ → ℕ := fun _ => BellWidth v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
    let U := originalDecoderPrepareAt v Ref π
    let E := originalDecoderPadTape v
    let P (p : Fin 11 → PairPad v) := originalDecoderPadMatrix π p T
    let terminal := P (fun _ => (⟨0,0⟩,⟨0,0⟩))
    (Fintype.card (FutureUseMasks m 0 11) : ℂ)⁻¹ • (∑ q : FutureUseMasks m 0 11,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 q
        (amplitudeDensity (G *ᵥ (P (E.symm q) 0 *ᵥ ψ)))) =
      nativePacketDirectTwirledSuffix m path.step path.msg path.raw path.select path.accept
        U (fun k => (W k)ᴴ) terminal 0 11 G ψ := by
  intro m path W U E P terminal
  apply path.physicalSuffix_directOriginalPads W U terminal 0 11 (fun q => P (E.symm q))
  · intro k _ h
    exact originalDecoderPrepareAt_isometry v Ref (Equiv.refl _) k h
  · intro q
    let p := E.symm q
    have hp := originalDecoder_completePadTransport π p T
    change loadedPadTransportAlong m (OriginalDecoderBasis v Ref) W U (P p) (P p) 0 11 (E p) at hp
    rw [show E p = q from E.apply_symm_apply q] at hp
    exact loadedPadTransportAlong_terminal_congr W U (P p) (P p) terminal 0 11 q
      ((originalDecoderPadMatrix_terminal π p T).trans (originalDecoderPadMatrix_terminal π _ T).symm) hp

end QSampVerif.TriorthogonalCCZ
