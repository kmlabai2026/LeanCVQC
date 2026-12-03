import Theorems.Lem_QSampVerif_RSPRetainedIdealMass
import Theorems.Lem_QSampVerif_NativeSharedPipelineInput

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript NativeEvalProgram
open HNTest.RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private theorem rawResponse_remapEquiv {n m : ℕ} (e : Fin n ≃ Fin m) (s : RoundStep n)
    (msg raw : Str) (ψ : QState n) :
    rawResponse (some (remapStep e.toEmbedding s)) msg raw (fun x => ψ (x ∘ e)) =
      fun x => rawResponse (some s) msg raw ψ (x ∘ e) := by
  funext x
  rw [rawResponse_remapStep_apply]
  have hFiber : (fun y => ψ (Steane.replaceBits e.toEmbedding x y ∘ e)) = ψ := by
    funext y
    exact congrArg ψ (funext fun i => Steane.replaceBits_inside e.toEmbedding x y i)
  exact congrArg (fun u => rawResponse (some s) msg raw u (x ∘ e)) hFiber

private theorem referenceMarginal_castFin {n m k : ℕ} (h : n=m) (place : Fin k ↪ Fin n) (ψ : QState n) :
    referenceMarginal (place.trans (finCongr h).toEmbedding)
      (Matrix.vecMulVec (fun x => ψ (x ∘ finCongr h)) (star (fun x => ψ (x ∘ finCongr h)))) =
    referenceMarginal place (Matrix.vecMulVec ψ (star ψ)) := by
  subst m
  rfl

private theorem appendZeroState_assoc {n : ℕ} (ψ : QState n) (m k : ℕ) :
    (fun y => appendZeroState ψ (m+k) (y ∘ finCongr (Nat.add_assoc n m k).symm)) =
      appendZeroState (appendZeroState ψ m) k := by
  funext y
  let e : Fin (n+(m+k)) ≃ Fin (n+m+k) := finCongr (Nat.add_assoc n m k).symm
  have hLeft : (y ∘ e ∘ Fin.castAdd (m+k)) = (y ∘ Fin.castAdd k) ∘ Fin.castAdd m := by
    funext j
    exact congrArg y (Fin.ext rfl)
  have hMiddle : (y ∘ e ∘ Fin.natAdd n) ∘ Fin.castAdd k = (y ∘ Fin.castAdd k) ∘ Fin.natAdd n := by
    funext j
    exact congrArg y (Fin.ext rfl)
  have hRight : (y ∘ e ∘ Fin.natAdd n) ∘ Fin.natAdd m = y ∘ Fin.natAdd (n+m) := by
    funext j
    apply congrArg y
    apply Fin.ext
    change n+(m+j.val) = n+m+j.val
    rw [Nat.add_assoc]
  change ψ (y ∘ e ∘ Fin.castAdd (m+k)) * zeroState (m+k) (y ∘ e ∘ Fin.natAdd n) = _
  rw [← appendZeroState_zeroState m k,hLeft]
  change ψ _ * (zeroState m ((y ∘ e ∘ Fin.natAdd n) ∘ Fin.castAdd k) *
    zeroState k ((y ∘ e ∘ Fin.natAdd n) ∘ Fin.natAdd m)) = _
  rw [hMiddle,hRight,← mul_assoc]
  rfl

variable {r : ℕ} [NeZero r]

/-- The canonical Bell round initializes the compact MBQC input on its
actual data and work coordinates. The scalar is the mass of the original
Bell report, which is unchanged by the scratch and wire relabeling. -/
theorem idealBell_compactMarginal (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9)
    (scale : ℂ) (raw keyTape : Str) :
    let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
    let ψ : QState (r*r*9) := fun u => (∏ v : RSPTagVertex r,
      sourceBankAmplitude (axes (rspTagVertexOrder r v)) (labels (rspTagVertexOrder r v))
        (fun j => u (rspTagReferenceOrder r (v,j)))) * scale
    let m := mbqcVertexCount copies
    let place := mbqcSplitPlacement (n := width r copies) m (r*r*9) (r*r*9+r*r)
      (by omega) (by unfold width work; omega)
    let branch := rawResponse (some (tag r copies)) [] raw (appendZeroState ψ (work r copies))
    let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
    referenceMarginal place (Matrix.vecMulVec branch (star branch)) =
      (bornWeight branch : ℂ) • Matrix.vecMulVec initial (star initial) := by
  intro log ψ m place branch initial
  let n := r*r*9+r*r
  let scratch := m*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let shape : Fin (width r copies) ≃ Fin (n+scratch) := finCongr (Nat.add_assoc _ _ _).symm
  let words := fun i => List.ofFn (labels i)
  let hKeep : r*r ≤ log.retained.length := tagLabelLog_keep axes words
  let b := tagLabelLog_banks axes words
  let keep := rspTagChosenAttempts r log hKeep b.1 b.2
  let bank : (Fin log.attempts × Fin 9) ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right _ _))
  let out : RSPTagVertex r ↪ Fin n := (rspTagVertexOrder r).toEmbedding.trans (wireOffset (r*r*9) le_rfl)
  have hApart (i : Fin log.attempts × Fin 9) (v : RSPTagVertex r) : bank i ≠ out v := by
    intro h
    have hn := congrArg Fin.val h
    have hi : (finProdFinEquiv i).val < r*r*9 := (finProdFinEquiv i).isLt
    change (finProdFinEquiv i).val = r*r*9+(rspTagVertexOrder r v).val at hn
    omega
  have hIndex (v : RSPTagVertex r) : keep v = rspTagVertexOrder r v := by
    apply Fin.ext
    change (keptAtTagVertex r log hKeep v).attempt = (rspTagVertexOrder r v).val
    rw [tagLabelLog_entry]
  let unused : QState n := fun y => scale * zeroState (r*r) (y ∘ Fin.natAdd (r*r*9))
  have hUnused (y : Qubits n) (v : RSPTagVertex r) (j : Fin 9) (c : Bool) :
      unused (Function.update y (bank (keep v,j)) c) = unused y := by
    have hOff (t : Fin (r*r)) : Fin.natAdd (r*r*9) t ≠ bank (keep v,j) := by
      intro h
      have hv := congrArg Fin.val h
      have hb : (finProdFinEquiv (keep v,j)).val < r*r*9 := (finProdFinEquiv (keep v,j)).isLt
      change r*r*9+t.val = (finProdFinEquiv (keep v,j)).val at hv
      omega
    have he : Function.update y (bank (keep v,j)) c ∘ Fin.natAdd (r*r*9) = y ∘ Fin.natAdd (r*r*9) := by
      funext t
      exact Function.update_of_ne (hOff t) c y
    unfold unused
    rw [he]
  let input := chronologicalBankInput r log hKeep b.1 b.2 bank unused
  have hInput : input = appendZeroState ψ (r*r) := by
    funext y
    have hBank (v : RSPTagVertex r) (j : Fin 9) :
        bank (keep v,j) = Fin.castAdd (r*r) (rspTagReferenceOrder r (v,j)) := by rw [hIndex]; rfl
    change (∏ v : RSPTagVertex r, sourceBankAmplitude (keptAtTagVertex r log hKeep v).axes
      (keptAtTagVertex r log hKeep v).label (fun j => y (bank (keep v,j)))) * unused y =
      ψ (y ∘ Fin.castAdd (r*r)) * zeroState (r*r) (y ∘ Fin.natAdd (r*r*9))
    simp only [hBank,unused,ψ,Function.comp_apply,mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [show keptAtTagVertex r log hKeep v = _ from tagLabelLog_entry axes words v]
    congr 1
    funext j
    change (List.ofFn (labels (rspTagVertexOrder r v))).getD j.val false = labels (rspTagVertexOrder r v) j
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]
  let low := rspTagRoutedStep bank keep out hApart
  have hStep : remapStep shape.toEmbedding (tag r copies) = remapStep lift low := by
    unfold tag low
    rw [rspTagRoutedStep_remap,rspTagRoutedStep_remap]
    have hOutput : (output r copies).trans shape.toEmbedding = out.trans lift := by
      apply Function.Embedding.ext
      intro v
      apply Fin.ext
      rfl
    have hRef (v : RSPTagVertex r) (j : Fin 9) :
        ((original r copies).trans shape.toEmbedding) (rspTagVertexOrder r v,j) = (bank.trans lift) (keep v,j) := by
      rw [hIndex]
      apply Fin.ext
      rfl
    exact rspTagRoutedStep_congrSelected _ _ _ _ _ _ hOutput _ _ hRef
  let lowBranch := rawResponse (some low) [] raw input
  have hChoice : (fun y => branch (y ∘ shape)) = appendZeroState lowBranch scratch := by
    have he : (fun y => appendZeroState ψ (work r copies) (y ∘ shape)) = appendZeroState input scratch := by
      rw [hInput]
      exact appendZeroState_assoc ψ (r*r) scratch
    have hh := rawResponse_remapEquiv shape (tag r copies) [] raw (appendZeroState ψ (work r copies))
    rw [hStep,he,rawResponse_appendZero] at hh
    exact hh.symm
  have hFit : r*r*9+m ≤ n := Nat.add_le_add_left hM _
  have hPlace : place.trans shape.toEmbedding = appendScratchPlacement (wireOffset (r*r*9) hFit) scratch := by
    rw [mbqcSplitPlacement_appendScratch]
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (mbqcSplitPlacement (n := width r copies) m (r*r*9) n hFit
      (by unfold width work; dsimp only [m]; omega) i).val =
      (mbqcSplitPlacement (n := n+scratch) m (r*r*9) n hFit (Nat.le_refl _) i).val
    rw [mbqcSplitPlacement_val,mbqcSplitPlacement_val]
  have hActive : (Fin.castLEEmb hM).trans ((rspTagVertexOrder r).symm.toEmbedding.trans out) = wireOffset (r*r*9) hFit := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (out ((rspTagVertexOrder r).symm (Fin.castLE hM i))).val = r*r*9+i.val
    change r*r*9+(rspTagVertexOrder r ((rspTagVertexOrder r).symm (Fin.castLE hM i))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hLow := rspIdealRoutedReply_activeMBQC log hKeep hM b.1 b.2 bank out hApart unused hUnused raw keyTape
  have hLowBranch : lowBranch = fun x => if low.outW.map x = raw then runLayered low.circ input x else 0 := by
    have hLoad : loadX [] (padEnc []) input = input := by
      funext x
      change input (fun j => xor (x j) false) = input x
      simp
    unfold lowBranch rawResponse
    change (fun x => if low.outW.map x = raw then runLayered low.circ (loadX [] (padEnc []) input) x else 0) = _
    rw [hLoad]
  have hLow' : referenceMarginal (wireOffset (r*r*9) hFit) (Matrix.vecMulVec lowBranch (star lowBranch)) =
      (bornWeight lowBranch : ℂ) • Matrix.vecMulVec (rspMBQCPaddedInput log m keyTape) (star (rspMBQCPaddedInput log m keyTape)) := by
    rw [hLowBranch,← hActive]
    exact hLow
  have hWide := referenceMarginal_appendZero_rankOne (wireOffset (r*r*9) hFit) scratch lowBranch _ _ hLow'
  have hMass : bornWeight branch = bornWeight lowBranch := by
    calc
      _ = bornWeight (fun y => branch (y ∘ shape)) := ((Equiv.arrowCongr shape.symm (Equiv.refl Bool)).sum_comp
        (fun x => ‖branch x‖^2)).symm
      _ = _ := by rw [hChoice,appendZeroState_bornWeight]
  rw [← referenceMarginal_castFin (Nat.add_assoc _ _ _).symm,hPlace,hChoice,hMass]
  exact hWide

end

end QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC
