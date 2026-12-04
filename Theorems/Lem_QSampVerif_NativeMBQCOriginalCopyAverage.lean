import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyRawHistory

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key
private abbrev Angle := mbqcOriginalCopyPublicAngle
private abbrev Mask := mbqcOriginalCopyFreshMask
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- Reindex a uniform finite ensemble and condition on its outer coordinate. -/
theorem nativeMBQCUniform_reindex_split {T A B M : Type*} [Fintype T] [Fintype A] [Fintype B]
    [AddCommMonoid M] [Module ℂ M] (E : T ≃ A × B) (f : T → M) (g : A → B → M)
    (h : ∀ a b, f (E.symm (a,b)) = g a b) :
    (Fintype.card T : ℂ)⁻¹ • (∑ t, f t) =
      (Fintype.card A : ℂ)⁻¹ • (∑ a, (Fintype.card B : ℂ)⁻¹ • (∑ b, g a b)) := by
  rw [Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,← E.symm.sum_comp f,Fintype.sum_prod_type]
  simp only [h,mul_comm,smul_smul,Finset.smul_sum]

private noncomputable def finishedKeys {rows cols : ℕ} (ed : ℕ) (atEnd : Keys rows cols ed) (j : ℕ) : Keys rows cols j :=
  if h : ed = j then h ▸ atEnd else fun _ => (0,0)

/-- The exact original fixed-reply graph calculation with uniformly
random initial pads and actual fresh masks. The final key and angle
tape are available to any subsequent linear experiment. -/
theorem nativeMBQCOriginalCopyUniform_average {n rows cols : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (k h : ℕ) (hk : k+h ≤ (brickworkEdges rows cols).length) (aux : Matrix S S ℂ)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ)
    (read : Keys rows cols (k+h) → MBQCOriginalCopyChoices (Angle rows cols) k h → Den n →ₗ[ℂ] Y) :
    let m := mbqcOriginalCopyMeasuredWidth rows cols
    let T := Keys rows cols k × MBQCOriginalCopyChoices (Mask rows cols) k h
    let F := Keys rows cols (k+h) × MBQCOriginalCopyChoices (Angle rows cols) k h
    let e := mbqcOriginalCopyFixedRawKeyTape cap mode step raw (k+h) hk k h rfl
    let select j := mbqcOriginalCopyProjectedRaw rows cols cap j (step j)
    let accept := mbqcOriginalCopyAccept rows cols mode
    (Fintype.card T : ℂ)⁻¹ • (∑ x : T, let y := e x
      let angles := mbqcOriginalCopyAngles rows cols k h y.2.1
      read y.1 y.2.1 (nativePacketPhysicalSuffix m step (mbqcOriginalCopyPublicMessage rows cols angles) raw select accept k h y.2.2
        (amplitudeDensity (G *ᵥ (mbqcOriginalPadBank x.1 aux *ᵥ ψ))))) =
    (Fintype.card F : ℂ)⁻¹ • (∑ f : F,
      let angles := mbqcOriginalCopyAngles rows cols k h f.2
      let cipher j (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S j) ℂ)
          (_ : MBQCOriginalCopyBasis rows cols S j → ℂ) :=
        mbqcOriginalCopyCipherAdvance rows cols S cap angles j (step j) (raw j) K
      let finish := finishedKeys (k+h) f.1
      let seed j (u : MBQCOriginalCopyBasis rows cols S j → ℂ) := mbqcOriginalPadBank (finish j) aux *ᵥ u
      read f.1 f.2 (nativeFourFramedSuffix m accept cipher (mbqcOriginalCopyPlainAdvance rows cols S mode) seed k h G ψ)) := by
  intro m T F e select accept
  let B := FutureUseMasks m k h
  let E : T ≃ F × B := e.trans (Equiv.prodAssoc _ _ _).symm
  let f (x : T) := let y := e x
    let angles := mbqcOriginalCopyAngles rows cols k h y.2.1
    read y.1 y.2.1 (nativePacketPhysicalSuffix m step (mbqcOriginalCopyPublicMessage rows cols angles) raw select accept k h y.2.2
      (amplitudeDensity (G *ᵥ (mbqcOriginalPadBank x.1 aux *ᵥ ψ))))
  let g (a : F) (b : B) :=
    let angles := mbqcOriginalCopyAngles rows cols k h a.2
    let keys := mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles (finishedKeys (k+h) a.1) k h b
    read a.1 a.2 (nativePacketPhysicalSuffix m step (mbqcOriginalCopyPublicMessage rows cols angles) raw select accept k h b
      (amplitudeDensity (G *ᵥ (mbqcOriginalPadBank keys aux *ᵥ ψ))))
  have hTerm (a : F) (b : B) : f (E.symm (a,b)) = g a b := by
    have ht : e (E.symm (a,b)) = (a.1,a.2,b) := by
      change e (e.symm (a.1,a.2,b)) = (a.1,a.2,b)
      exact e.apply_symm_apply _
    have he : (E.symm (a,b)).1 = mbqcOriginalCopyDeferredKeys rows cols cap mode step raw
        (mbqcOriginalCopyAngles rows cols k h a.2) (finishedKeys (k+h) a.1) k h b := by
      have hInv := mbqcOriginalCopyFixedRawKeyTape_inverse cap mode step raw (k+h) hk k h rfl
        (finishedKeys (k+h) a.1) a.2 b
      change (e.symm (finishedKeys (k+h) a.1 (k+h),a.2,b)).1 = _ at hInv
      rw [show finishedKeys (k+h) a.1 (k+h) = a.1 by simp [finishedKeys]] at hInv
      exact hInv
    simp only [f,g,ht,he]
  rw [nativeMBQCUniform_reindex_split E f g hTerm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let angles := mbqcOriginalCopyAngles rows cols k h a.2
  have hSuffix := nativeMBQCOriginalCopySuffix_density cap mode angles step raw (finishedKeys (k+h) a.1) aux k h hk G ψ
  simp only [g,← map_sum,← map_smul]
  exact congrArg (read a.1 a.2) hSuffix

end QSampVerif
