import Theorems.Lem_QSampVerif_TrapCodeXMeasurement

set_option autoImplicit false

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary
open TrapCode
open scoped Matrix Classical

/-- Positions holding the basis words on the upper and lower tracks. -/
abbrev Tracks (ι : Type*) := BinaryWord ι × BinaryWord ι

/-- First and second components of a Bell record are the X- and Z-basis reports. -/
abbrev BellReports (ι : Type*) := Tracks ι × Tracks ι

/-- The routing bit swaps the two endpoint bundles simultaneously. -/
def route {A : Type*} (c : Bool) (a : A × A) : A × A := if c then a.swap else a

private theorem route_involutive {A : Type*} (c : Bool) : Function.Involutive (@route A c) := by
  intro a
  cases c <;> cases a <;> rfl

/-- The member at the public masked selector uses exactly the verifier's private routing bit. -/
theorem maskedRoute (c γ : Bool) : xor (xor c γ) γ = c := by
  cases c <;> cases γ <;> rfl

/-- The input resource is the product of the track EPR states with second endpoints routed,
then decorated by the lower-track gate. An output resource uses the identity for that gate.
Rows index second endpoints, columns index first endpoints. -/
noncomputable def resourceLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) :
    Matrix (Tracks ι) (Tracks ι) ℂ :=
  fun out endpoint => if out.1 = (route c endpoint).1 then
    plusTrapScale ι ^ 2 * E out.2 (route c endpoint).2 else 0

/-- Componentwise addition controls two bundles of transversal CNOTs and reports. -/
def addTracks {ι : Type*} (a b : Tracks ι) : Tracks ι :=
  (a.1 + b.1, a.2 + b.2)

/-- Binary phase exponent across the two tracks. -/
def trackDot {ι : Type*} [Fintype ι] (a b : Tracks ι) : ZMod 2 :=
  (a.1 ⬝ᵥ b.1) + (a.2 ⬝ᵥ b.2)

private theorem addTracks_cancel {ι : Type*} (a b : Tracks ι) :
    addTracks (addTracks a b) b = a := by
  have h (x y : ZMod 2) : x + y + y = x := by decide +revert
  exact Prod.ext (funext fun i => h (a.1 i) (b.1 i)) (funext fun i => h (a.2 i) (b.2 i))

private def addTracksEquiv {ι : Type*} (a : Tracks ι) : Tracks ι ≃ Tracks ι :=
  Function.Involutive.toPerm (fun b => addTracks b a) (fun b => addTracks_cancel b a)

/-- The logical Pauli frame induced by the two Bell outcomes, in X-then-Z order. -/
noncomputable def teleportFrame {ι Ref : Type*} [Fintype ι]
    (reports : BellReports ι) (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) : ℂ :=
  sign (trackDot reports.1 (addTracks out reports.2)) * ψ (addTracks out reports.2) r

/-- Measuring CNOT targets in Z fixes their pre-CNOT values. The remaining sum is the
X-basis transform on the CNOT controls, one over each of the two tracks. -/
noncomputable def measureLayer {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (resource : Matrix (Tracks ι) (Tracks ι) ℂ) (reports : BellReports ι)
    (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) : ℂ :=
  plusTrapScale ι ^ 2 * ∑ a : Tracks ι,
    sign (trackDot reports.1 a) * ψ a r * resource out (addTracks a reports.2)

/-- The routed ideal action within a layer. The upper output track has no gate decoration. -/
noncomputable def applyLayer {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (ψ : Tracks ι → Ref → ℂ)
    (out : Tracks ι) (r : Ref) : ℂ :=
  ∑ w, E out.2 w * ψ (route c (out.1, w)) r

/-- Exact branch of one garden-hose layer, including its Bell probability amplitude. -/
theorem measureLayer_resourceLayer {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (reports : BellReports ι)
    (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureLayer (resourceLayer c E) reports ψ out r =
      plusTrapScale ι ^ 4 * applyLayer c E (teleportFrame reports ψ) out r := by
  unfold measureLayer
  let e := addTracksEquiv reports.2
  rw [← Equiv.sum_comp e]
  change _ * (∑ a : Tracks ι,
    sign (trackDot reports.1 (addTracks a reports.2)) *
      ψ (addTracks a reports.2) r * resourceLayer c E out
        (addTracks (addTracks a reports.2) reports.2)) = _
  simp only [addTracks_cancel]
  change _ * (∑ a, _ * resourceLayer c E out a) = _
  let f := (route_involutive (A := BinaryWord ι) c).toPerm
  rw [← Equiv.sum_comp f]
  change _ * (∑ a : Tracks ι,
    teleportFrame reports ψ (route c a) r * resourceLayer c E out (route c a)) = _
  unfold resourceLayer applyLayer
  have hroute (a : Tracks ι) : route c (route c a) = a := route_involutive c a
  simp only [hroute, Fintype.sum_prod_type_right, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem applyLayer_identity {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    applyLayer c (1 : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) ψ out r = ψ (route c out) r := by
  simp [applyLayer, Matrix.one_apply, ite_mul]

/-- One-track frame, parametrized by the X and Z measurement reports in that order. -/
noncomputable def frame {ι Ref : Type*} [Fintype ι] (report : BinaryWord ι × BinaryWord ι)
    (ψ : BinaryWord ι → Ref → ℂ) (o : BinaryWord ι) (r : Ref) : ℂ :=
  sign (report.1 ⬝ᵥ (o + report.2)) * ψ (o + report.2) r

/-- Select the upper track's two Bell reports. -/
def upperReports {ι : Type*} (m : BellReports ι) : BinaryWord ι × BinaryWord ι :=
  (m.1.1, m.2.1)

/-- Select the lower track's two Bell reports. -/
def lowerReports {ι : Type*} (m : BellReports ι) : BinaryWord ι × BinaryWord ι :=
  (m.1.2, m.2.2)

/-- Tensor product of the input with the independent lower-track ancilla. -/
def tensorTracks {ι Ref : Type*} (ψ χ : BinaryWord ι → Ref → ℂ)
    (a : Tracks ι) (r : Ref) : ℂ := ψ a.1 r * χ a.2 r

private theorem teleportFrame_tensor {ι Ref : Type*} [Fintype ι]
    (reports : BellReports ι) (ψ χ : BinaryWord ι → Ref → ℂ) :
    teleportFrame reports (tensorTracks ψ χ) =
      tensorTracks (frame (upperReports reports) ψ) (frame (lowerReports reports) χ) := by
  funext o r
  simp only [teleportFrame, tensorTracks, frame, upperReports, lowerReports, trackDot,
    addTracks, sign_add]
  ring

/-- Action of a gate on one track, leaving all reference coordinates intact. -/
noncomputable def trackGate {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (ψ : BinaryWord ι → Ref → ℂ)
    (o : BinaryWord ι) (r : Ref) : ℂ := ∑ a, E o a * ψ a r

private theorem applyLayer_tensor_false {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (ψ χ : BinaryWord ι → Ref → ℂ) :
    applyLayer false E (tensorTracks ψ χ) = tensorTracks ψ (trackGate E χ) := by
  funext o r
  simp only [applyLayer, route, Bool.false_eq_true, if_false, tensorTracks, trackGate,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem applyLayer_tensor_true {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (ψ χ : BinaryWord ι → Ref → ℂ) :
    applyLayer true E (tensorTracks ψ χ) = tensorTracks χ (trackGate E ψ) := by
  funext o r
  simp only [applyLayer, route, if_true, tensorTracks, trackGate, Prod.swap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Literal contraction of the selected input resource followed by the output resource. -/
noncomputable def measureGadget {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) : ℂ :=
  measureLayer (resourceLayer c 1) o (measureLayer (resourceLayer c E) i ψ) out r

private theorem measureGadget_eq {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget c E i o ψ out r = plusTrapScale ι ^ 8 *
      teleportFrame o (applyLayer c E (teleportFrame i ψ)) (route c out) r := by
  unfold measureGadget
  rw [measureLayer_resourceLayer, applyLayer_identity]
  unfold teleportFrame
  rw [measureLayer_resourceLayer]
  ring_nf
  rfl

/-- Straight routing sends the lower input through the decorated gate. The live data is
on the upper track throughout and its Bell frame is updated in that track. -/
theorem measureGadget_straight {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget false E i o (tensorTracks ψ χ) out r = plusTrapScale ι ^ 8 *
      tensorTracks (frame (upperReports o) (frame (upperReports i) ψ))
        (frame (lowerReports o) (trackGate E (frame (lowerReports i) χ))) out r := by
  rw [measureGadget_eq, teleportFrame_tensor, applyLayer_tensor_false, teleportFrame_tensor]
  rfl

/-- Crossed routing sends the live data through the decorated gate and back to the upper
track, while the other input returns to the lower track. -/
theorem measureGadget_crossed {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget true E i o (tensorTracks ψ χ) out r = plusTrapScale ι ^ 8 *
      tensorTracks (frame (lowerReports o) (trackGate E (frame (upperReports i) ψ)))
        (frame (upperReports o) (frame (lowerReports i) χ)) out r := by
  rw [measureGadget_eq, teleportFrame_tensor, applyLayer_tensor_true, teleportFrame_tensor]
  unfold tensorTracks
  rw [mul_comm (frame (upperReports o) (frame (lowerReports i) χ) _ _)]
  rfl

/-- Frame addition is exact after accounting for the phase from commuting X and Z. -/
theorem frame_merge {ι Ref : Type*} [Fintype ι]
    (p q : BinaryWord ι × BinaryWord ι) (ψ : BinaryWord ι → Ref → ℂ)
    (out : BinaryWord ι) (r : Ref) :
    frame p (frame q ψ) out r =
      sign (p.1 ⬝ᵥ q.2) * frame (p.1 + q.1, p.2 + q.2) ψ out r := by
  have hdouble (a : ZMod 2) : a + a = 0 := by decide +revert
  have hexp :
      p.1 ⬝ᵥ (out + p.2) + q.1 ⬝ᵥ (out + p.2 + q.2) =
        p.1 ⬝ᵥ q.2 + (p.1 + q.1) ⬝ᵥ (out + (p.2 + q.2)) := by
    rw [add_dotProduct, ← add_assoc out p.2 q.2,
      dotProduct_add p.1 (out + p.2) q.2]
    rw [← add_assoc (p.1 ⬝ᵥ q.2), add_left_comm (p.1 ⬝ᵥ q.2),
      hdouble, add_zero]
  simp only [frame, ← mul_assoc, ← sign_add, hexp]
  rw [add_assoc out p.2 q.2]

/-- Transversal H swaps the two frame labels, with the specified global phase. -/
theorem fourier_frame {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (p : BinaryWord ι × BinaryWord ι) (ψ : BinaryWord ι → Ref → ℂ)
    (out : BinaryWord ι) (r : Ref) :
    fourier (frame p ψ) out r =
      sign (p.2 ⬝ᵥ p.1) * frame p.swap (fourier ψ) out r := by
  change fourier (encrypt (Equiv.refl ι) ⟨p.2, p.1⟩ ψ) out r = _
  rw [fourier_encrypt]
  have hdouble (a : ZMod 2) : a + a = 0 := by decide +revert
  have hexp : out ⬝ᵥ p.2 = p.2 ⬝ᵥ p.1 + p.2 ⬝ᵥ (out + p.1) := by
    rw [dotProduct_add, dotProduct_comm p.2 out,
      ← add_assoc, add_comm (p.2 ⬝ᵥ p.1) (out ⬝ᵥ p.2), add_assoc, hdouble, add_zero]
  change sign (out ⬝ᵥ p.2) * fourier ψ (out + p.1) r =
    sign (p.2 ⬝ᵥ p.1) * (sign (p.2 ⬝ᵥ (out + p.1)) * fourier ψ (out + p.1) r)
  rw [← mul_assoc, ← sign_add, hexp]

/-- Matrix of the tensor product of Hadamards on a track. -/
noncomputable def bundleH {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix (BinaryWord ι) (BinaryWord ι) ℂ := fun a b => plusTrapScale ι * sign (a ⬝ᵥ b)

theorem trackGate_bundleH {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : BinaryWord ι → Ref → ℂ) :
    trackGate bundleH ψ = fourier ψ := by
  funext a r
  simp only [trackGate, bundleH, TrapCode.fourier, Finset.mul_sum, mul_assoc]

/-- CNOT on the two positions of a two-qubit track. -/
def bundleCNOTWord (w : BinaryWord (Fin 2)) : BinaryWord (Fin 2) :=
  ![w 0, w 1 + w 0]

private theorem bundleCNOTWord_involutive : Function.Involutive bundleCNOTWord := by
  intro w
  have h (a b : ZMod 2) : a + b + b = a := by decide +revert
  funext j
  fin_cases j <;> simp [bundleCNOTWord, h]

/-- Basis permutation matrix of a gate decorating a two-qubit lower track. -/
noncomputable def bundleCNOT : Matrix (BinaryWord (Fin 2)) (BinaryWord (Fin 2)) ℂ :=
  fun a b => if bundleCNOTWord b = a then 1 else 0

theorem trackGate_bundleCNOT {Ref : Type*} (ψ : BinaryWord (Fin 2) → Ref → ℂ)
    (a : BinaryWord (Fin 2)) (r : Ref) :
    trackGate bundleCNOT ψ a r = ψ (bundleCNOTWord a) r := by
  have h (b : BinaryWord (Fin 2)) : bundleCNOTWord b = a ↔ b = bundleCNOTWord a :=
    ⟨fun hb => by rw [← hb, bundleCNOTWord_involutive b],
      fun hb => by rw [hb, bundleCNOTWord_involutive a]⟩
  simp [trackGate, bundleCNOT, h, ite_mul]

/-- In X/Z report order the phase covector and bit-flip vector update contravariantly. -/
def cnotFrameUpdate (p : BinaryWord (Fin 2) × BinaryWord (Fin 2)) :
    BinaryWord (Fin 2) × BinaryWord (Fin 2) :=
  (![p.1 0 + p.1 1, p.1 1], bundleCNOTWord p.2)

theorem bundleCNOT_frame {Ref : Type*}
    (p : BinaryWord (Fin 2) × BinaryWord (Fin 2))
    (ψ : BinaryWord (Fin 2) → Ref → ℂ) (a : BinaryWord (Fin 2)) (r : Ref) :
    trackGate bundleCNOT (frame p ψ) a r =
      frame (cnotFrameUpdate p) (trackGate bundleCNOT ψ) a r := by
  rw [trackGate_bundleCNOT]
  unfold frame
  rw [trackGate_bundleCNOT]
  have hw : bundleCNOTWord a + p.2 = bundleCNOTWord (a + (cnotFrameUpdate p).2) := by
    have h (x y z w : ZMod 2) : y + x + w = y + (w + z) + (x + z) := by decide +revert
    funext j
    fin_cases j
    · rfl
    · change a 1 + a 0 + p.2 1 = a 1 + (p.2 1 + p.2 0) + (a 0 + p.2 0)
      exact h (a 0) (a 1) (p.2 0) (p.2 1)
  rw [hw]
  congr 2
  let b := a + (cnotFrameUpdate p).2
  change p.1 ⬝ᵥ bundleCNOTWord b = (cnotFrameUpdate p).1 ⬝ᵥ b
  simp only [dotProduct, Fin.sum_univ_two, bundleCNOTWord, cnotFrameUpdate]
  change p.1 0 * b 0 + p.1 1 * (b 1 + b 0) =
    (p.1 0 + p.1 1) * b 0 + p.1 1 * b 1
  ring

/-- Merge Bell frames in the paper's X-report/Z-report order. -/
def addFrame {ι : Type*} (p q : BinaryWord ι × BinaryWord ι) :
    BinaryWord ι × BinaryWord ι :=
  (p.1 + q.1, p.2 + q.2)

/-- Global phase when applying one Pauli frame after another. -/
noncomputable def frameMergePhase {ι : Type*} [Fintype ι] (p q : BinaryWord ι × BinaryWord ι) : ℂ :=
  sign (p.1 ⬝ᵥ q.2)

/-- Frame update for the live upper track when routing is straight. -/
theorem measureGadget_straight_upperFrame {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget false E i o (tensorTracks ψ χ) out r =
      (plusTrapScale ι ^ 8 * frameMergePhase (upperReports o) (upperReports i)) *
      tensorTracks (frame (addFrame (upperReports o) (upperReports i)) ψ)
        (frame (lowerReports o) (trackGate E (frame (lowerReports i) χ))) out r := by
  rw [measureGadget_straight]
  unfold tensorTracks
  rw [frame_merge]
  unfold addFrame frameMergePhase
  ring

/-- Frame update for the live upper output when routing is crossed. The two concrete
Clifford covariance laws below discharge the premise. -/
theorem measureGadget_crossed_upperFrame {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref)
    (updated : BinaryWord ι × BinaryWord ι) (phase : ℂ)
    (h : ∀ a, trackGate E (frame (upperReports i) ψ) a r =
      phase * frame updated (trackGate E ψ) a r) :
    measureGadget true E i o (tensorTracks ψ χ) out r =
      (plusTrapScale ι ^ 8 * phase * frameMergePhase (lowerReports o) updated) *
      tensorTracks (frame (addFrame (lowerReports o) updated) (trackGate E ψ))
        (frame (upperReports o) (frame (lowerReports i) χ)) out r := by
  rw [measureGadget_crossed]
  unfold tensorTracks
  have ho : frame (lowerReports o) (trackGate E (frame (upperReports i) ψ)) out.1 r =
      phase * frame (lowerReports o) (frame updated (trackGate E ψ)) out.1 r := by
    let a := out.1 + (lowerReports o).2
    let s := sign ((lowerReports o).1 ⬝ᵥ a)
    change s * trackGate E (frame (upperReports i) ψ) a r =
      phase * (s * frame updated (trackGate E ψ) a r)
    rw [h]
    ring
  rw [ho, frame_merge]
  unfold addFrame frameMergePhase
  ring

theorem bundleH_frame {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (p : BinaryWord ι × BinaryWord ι) (ψ : BinaryWord ι → Ref → ℂ)
    (a : BinaryWord ι) (r : Ref) :
    trackGate bundleH (frame p ψ) a r =
      sign (p.2 ⬝ᵥ p.1) * frame p.swap (trackGate bundleH ψ) a r := by
  rw [trackGate_bundleH, trackGate_bundleH, fourier_frame]

end QSampVerif.GardenHose
