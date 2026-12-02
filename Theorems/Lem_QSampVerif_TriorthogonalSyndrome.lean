import Theorems.Lem_QSampVerif_TriorthogonalCCZ
import Theorems.Lem_QSampVerif_GardenHoseRouting

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix Classical

/-- The three X check rows are the three even rows of the printed generator. -/
def xCheck : Matrix (Fin 3) (Fin 14) (ZMod 2) :=
  fun c i => generator (Fin.natAdd 2 c) i

/-- The nine Z check rows printed in Section 10, in order. -/
def zCheck : Matrix (Fin 9) (Fin 14) (ZMod 2) :=
  !![0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0;
     1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
     0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]

/-- The first X-check row incident to each of the fourteen data coordinates. -/
def selectedX : Fin 14 → Fin 3 := ![0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0]

/-- The first Z-check row incident to each of the fourteen data coordinates. -/
def selectedZ : Fin 14 → Fin 9 := ![1, 0, 0, 0, 0, 1, 2, 3, 3, 4, 5, 6, 7, 8]

set_option maxRecDepth 16000 in
theorem selectedX_correct :
    ∀ i : Fin 14, xCheck (selectedX i) i = 1 ∧
      ∀ a : Fin 3, xCheck a i = 1 → selectedX i ≤ a := by
  decide

set_option maxRecDepth 16000 in
theorem selectedZ_correct :
    ∀ i : Fin 14, zCheck (selectedZ i) i = 1 ∧
      ∀ a : Fin 9, zCheck a i = 1 → selectedZ i ≤ a := by
  decide

def xPivot : Fin 3 → Fin 14 := ![0, 1, 3]

def zPivot : Fin 9 → Fin 14 := ![4, 5, 6, 8, 9, 10, 11, 12, 13]

set_option maxRecDepth 16000 in
theorem xCheck_pivot : ∀ a b : Fin 3, xCheck a (xPivot b) = if a = b then 1 else 0 := by
  decide

set_option maxRecDepth 16000 in
theorem zCheck_pivot : ∀ a b : Fin 9, zCheck a (zPivot b) = if a = b then 1 else 0 := by
  decide

set_option maxRecDepth 16000 in
theorem zCheck_generator_orthogonal :
    ∀ a : Fin 9, ∀ b : Fin 5, zCheck a ⬝ᵥ generator b = 0 := by
  decide

theorem css_orthogonal (a : Fin 9) (b : Fin 3) : zCheck a ⬝ᵥ xCheck b = 0 :=
  zCheck_generator_orthogonal a (Fin.natAdd 2 b)

/-- The nine printed Z checks have trivial syndrome on every encoded row combination. -/
theorem zCheck_encodeRows (a : Fin 9) (l : Fin 5 → ZMod 2) :
    zCheck a ⬝ᵥ encodeRows l = 0 := by
  simp only [dotProduct, encodeRows, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have h : (∑ i, zCheck a i * (l b * generator b i)) = l b * (zCheck a ⬝ᵥ generator b) := by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, zCheck_generator_orthogonal, mul_zero]

/-- Pure bit-label propagation for a collection of syndrome CNOTs incident to one check.
Each active wire adds its mask into the outcome-flipping mask on that ancilla. -/
def gatherMasks {ι : Type*} (H : Fin 14 → ZMod 2) (mask : Fin 14 → BinaryWord ι) :
    BinaryWord ι :=
  fun j => ∑ k : Fin 14, H k * mask k j

theorem gatherMasks_single {ι : Type*} (H : Fin 14 → ZMod 2) (i : Fin 14)
    (w : BinaryWord ι) :
    gatherMasks H (Pi.single i w) = fun j => H i * w j := by
  funext j
  unfold gatherMasks
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- The X-type frame on a data coordinate propagates to the Z-check targets. -/
def zCheckFlip {ι : Type*} (i : Fin 14) (w : BinaryWord ι) (a : Fin 9) : BinaryWord ι :=
  gatherMasks (zCheck a) (Pi.single i w)

/-- The Z-type frame on a data coordinate propagates to the X-check controls. -/
def xCheckFlip {ι : Type*} (i : Fin 14) (w : BinaryWord ι) (a : Fin 3) : BinaryWord ι :=
  gatherMasks (xCheck a) (Pi.single i w)

theorem zCheckFlip_selected {ι : Type*} (i : Fin 14) (w : BinaryWord ι) :
    zCheckFlip i w (selectedZ i) = w := by
  rw [zCheckFlip, gatherMasks_single, (selectedZ_correct i).1]
  simp

theorem xCheckFlip_selected {ι : Type*} (i : Fin 14) (w : BinaryWord ι) :
    xCheckFlip i w (selectedX i) = w := by
  rw [xCheckFlip, gatherMasks_single, (selectedX_correct i).1]
  simp

/-- Reconstruct the data-coordinate Pauli from the outcome-flipping components of the
post-extraction syndrome Pauli, in bit-flip then phase-flip order. -/
def reconstructedMask {ι : Type*} (i : Fin 14)
    (zPauli : Fin 9 → BinaryWord ι) (xPauli : Fin 3 → BinaryWord ι) : BinaryWord ι × BinaryWord ι :=
  (zPauli (selectedZ i), xPauli (selectedX i))

/-- The recorded outcome disappears from the quotient only after its propagated flip
lies in the appropriate visible support. This gives exactly the two reconstructed
components in the paper for every factored Pauli that passes all checks. -/
theorem oneCoordinate_accepted_masks {ι : Type*}
    (Sx Sz : AddSubgroup (BinaryWord ι)) (i : Fin 14)
    (a b : BinaryWord ι) (u : Fin 9 → BinaryWord ι) (v : Fin 3 → BinaryWord ι)
    (hz : ∀ c, zCheckFlip i a c + u c ∈ Sx)
    (hx : ∀ c, xCheckFlip i b c + v c ∈ Sz) :
    a + (reconstructedMask i u v).1 ∈ Sx ∧
      b + (reconstructedMask i u v).2 ∈ Sz := by
  constructor
  · simpa only [reconstructedMask, zCheckFlip_selected] using hz (selectedZ i)
  · simpa only [reconstructedMask, xCheckFlip_selected] using hx (selectedX i)

/-- A measured honest support word and a reported accepted support word can differ only
by an element of the support subgroup. Useful on individual fine-grained branches. -/
theorem supportShift_of_two_reports {ι : Type*} (S : AddSubgroup (BinaryWord ι))
    (w shift : BinaryWord ι) (h : w ∈ S) (h' : w + shift ∈ S) : shift ∈ S := by
  have h'' := S.sub_mem h' h
  rwa [add_comm, add_sub_cancel_right] at h''

/-- Simultaneous reconstruction for the three independently checked encoded blocks. -/
theorem threeCoordinate_accepted_masks {ι : Type*}
    (Sx Sz : AddSubgroup (BinaryWord ι)) (i : Fin 14)
    (a b : Fin 3 → BinaryWord ι) (u : Fin 3 → Fin 9 → BinaryWord ι)
    (v : Fin 3 → Fin 3 → BinaryWord ι)
    (hz : ∀ r c, zCheckFlip i (a r) c + u r c ∈ Sx)
    (hx : ∀ r c, xCheckFlip i (b r) c + v r c ∈ Sz) :
    ∀ r, a r + (reconstructedMask i (u r) (v r)).1 ∈ Sx ∧
      b r + (reconstructedMask i (u r) (v r)).2 ∈ Sz :=
  fun r => oneCoordinate_accepted_masks Sx Sz i (a r) (b r) (u r) (v r) (hz r) (hx r)

end QSampVerif.TriorthogonalCCZ
