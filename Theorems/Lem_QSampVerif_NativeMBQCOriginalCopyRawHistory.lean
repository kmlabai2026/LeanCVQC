import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyRawTape
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyChronology

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key
private abbrev Angle := mbqcOriginalCopyPublicAngle
private abbrev Mask := mbqcOriginalCopyFreshMask

/-- Exact chronological finite choices on the original graph clocks. -/
def MBQCOriginalCopyChoices (D : ℕ → Type) : (k h : ℕ) → Type
  | _,0 => Unit
  | k,h+1 => D k × MBQCOriginalCopyChoices D (k+1) h

noncomputable instance mbqcOriginalCopyChoices_fintype (D : ℕ → Type) [∀ i, Fintype (D i)] :
    (k h : ℕ) → Fintype (MBQCOriginalCopyChoices D k h)
  | _,0 => inferInstanceAs (Fintype Unit)
  | k,h+1 => @instFintypeProd (D k) (MBQCOriginalCopyChoices D (k+1) h) inferInstance
      (mbqcOriginalCopyChoices_fintype D (k+1) h)

private noncomputable def mbqcOriginalDefaultAngle (rows cols k : ℕ) : Angle rows cols k := by
  unfold Angle mbqcOriginalCopyPublicAngle
  split
  · exact 0
  · exact ()

/-- Project a finite actual public angle tape to its chronological
instruction family. Outside its window the value is unused. -/
noncomputable def mbqcOriginalCopyAngles (rows cols : ℕ) : (k h : ℕ) →
    MBQCOriginalCopyChoices (Angle rows cols) k h → ∀ j, Angle rows cols j
  | _,0,_,j => mbqcOriginalDefaultAngle rows cols j
  | k,h+1,(a,tail),j => if he : k = j then he ▸ a else mbqcOriginalCopyAngles rows cols (k+1) h tail j

/-- Join a native first cut and its complete future tape reindexing. -/
def nativeMBQCKeyTapeCons {A B M N F G J P Q : Type} (e : (A × M) ≃ B × F × P) (f : (B × N) ≃ G × J × Q) :
    (A × M × N) ≃ G × (F × J) × (P × Q) :=
  { toFun := fun (x,m,n) => let b := e (x,m); let g := f (b.1,n); (g.1,(b.2.1,g.2.1),(b.2.2,g.2.2))
    invFun := fun (g,(a,j),(p,q)) => let b := f.symm (g,j,q); let x := e.symm (b.1,a,p); (x.1,x.2,b.2)
    left_inv := by
      rintro ⟨x,m,n⟩
      dsimp only
      rw [f.symm_apply_apply,e.symm_apply_apply]
    right_inv := by
      rintro ⟨g,⟨a,j⟩,p,q⟩
      dsimp only
      rw [e.apply_symm_apply,f.apply_symm_apply] }

/-- With every complete original raw reply fixed, all original initial
keys and fresh masks are in bijection with the terminal keys, public
angle tape and consumed measured Pauli pads. -/
noncomputable def mbqcOriginalCopyFixedRawKeyTape {n rows cols : ℕ} (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length) (ed : ℕ) (he : ed ≤ (brickworkEdges rows cols).length) :
    (k h : ℕ) → k+h = ed →
      (Keys rows cols k × MBQCOriginalCopyChoices (Mask rows cols) k h) ≃
        Keys rows cols ed × MBQCOriginalCopyChoices (Angle rows cols) k h ×
          FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h
  | k,0,hk =>
    let _ : Unique (Unit × Unit) := uniqueOfSubsingleton ((),())
    (Equiv.cast (congrArg (Keys rows cols) (show k = ed from hk))).prodCongr (Equiv.ofUnique Unit (Unit × Unit))
  | k,h+1,hk => nativeMBQCKeyTapeCons (mbqcOriginalCopyFixedRawKeyStep (by omega) cap mode (step k) (raw k))
      (mbqcOriginalCopyFixedRawKeyTape cap mode step raw ed he (k+1) h (by omega))

private theorem deferredKeys_eqAngles {n rows cols : ℕ} (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (ang ang' : ∀ j, Angle rows cols j) (finish : ∀ j, Keys rows cols j) (k h : ℕ)
    (eqAng : ∀ j, k ≤ j → j < k+h → ang j = ang' j)
    (tape : FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h) :
    mbqcOriginalCopyDeferredKeys rows cols cap mode step raw ang finish k h tape =
      mbqcOriginalCopyDeferredKeys rows cols cap mode step raw ang' finish k h tape := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨p,t⟩ := tape
    rw [mbqcOriginalCopyDeferredKeys,mbqcOriginalCopyDeferredKeys,eqAng k (by omega) (by omega)]
    rw [ih (k+1) (fun j hj hj' => eqAng j (by omega) (by omega)) t]

/-- Reconstructing the first live keys from the finite original tape
is exactly the backwards evaluator with the same final key table. -/
theorem mbqcOriginalCopyFixedRawKeyTape_inverse {n rows cols : ℕ} (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length) (ed : ℕ) (he : ed ≤ (brickworkEdges rows cols).length)
    (k h : ℕ) (hk : k+h = ed) (finish : ∀ j, Keys rows cols j)
    (ang : MBQCOriginalCopyChoices (Angle rows cols) k h)
    (pad : FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h) :
    ((mbqcOriginalCopyFixedRawKeyTape cap mode step raw ed he k h hk).symm (finish ed,ang,pad)).1 =
      mbqcOriginalCopyDeferredKeys rows cols cap mode step raw (mbqcOriginalCopyAngles rows cols k h ang) finish k h pad := by
  induction h generalizing k with
  | zero =>
    have hk' : k = ed := hk
    subst ed
    rfl
  | succ h ih =>
    obtain ⟨a,ang⟩ := ang
    obtain ⟨p,pad⟩ := pad
    let r := mbqcOriginalCopyFixedRawKeyTape cap mode step raw ed he (k+1) h (by omega)
    let s := mbqcOriginalCopyFixedRawKeyStep (show k < (brickworkEdges rows cols).length by omega) cap mode (step k) (raw k)
    let angles := mbqcOriginalCopyAngles rows cols k (h+1) (a,ang)
    change (s.symm ((r.symm (finish ed,ang,pad)).1,a,p)).1 = _
    have hA : angles k = a := by simp only [angles,mbqcOriginalCopyAngles,dif_pos (show k = k from rfl)]
    have hStep := mbqcOriginalCopyFixedRawKeyStep_inverse (show k < (brickworkEdges rows cols).length by omega)
      cap mode angles (step k) (raw k) (r.symm (finish ed,ang,pad)).1 p
    rw [hA] at hStep
    rw [hStep,ih (k+1) (by omega) ang pad]
    have hTail : mbqcOriginalCopyDeferredKeys rows cols cap mode step raw
        (mbqcOriginalCopyAngles rows cols (k+1) h ang) finish (k+1) h pad =
        mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles finish (k+1) h pad := by
      apply deferredKeys_eqAngles
      intro j hJ _
      simp only [angles,mbqcOriginalCopyAngles,dif_neg (show k ≠ j by omega)]
    rw [hTail]
    change _ = (mbqcOriginalCopyInverseKeyStep rows cols mode k (angles k) p
      (mbqcOriginalCopyProjectedRaw rows cols cap k (step k) (raw k)+p.1)
      (mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles finish (k+1) h pad)).1
    rw [hA]

end QSampVerif
