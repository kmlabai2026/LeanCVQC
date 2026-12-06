import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterGeometry

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9000

namespace QSampVerif

open scoped Classical

noncomputable section

universe u

private theorem cast_apply_trans {A B C : Type u} (h : A = B) (k : B = C) (l : A = C) (x : A) :
    Equiv.cast k (Equiv.cast h x) = Equiv.cast l x := by
  subst B C
  rfl

private theorem finitePiCast_trans {a b c : ℕ} (h : a = b) (k : b = c)
    (X : Fin a → Type u) (Y : Fin b → Type u) (Z : Fin c → Type u)
    (f : ∀ i, X i ≃ Y (finCongr h i)) (g : ∀ i, Y i ≃ Z (finCongr k i))
    (w : ∀ i, X i ≃ Z (finCongr (h.trans k) i))
    (hf : ∀ i, ∃ e : X i = Y (finCongr h i), f i = Equiv.cast e)
    (hg : ∀ i, ∃ e : Y i = Z (finCongr k i), g i = Equiv.cast e)
    (hw : ∀ i, ∃ e : X i = Z (finCongr (h.trans k) i), w i = Equiv.cast e) :
    ((finCongr h).piCongr f).trans ((finCongr k).piCongr g) = (finCongr (h.trans k)).piCongr w := by
  subst b c
  apply Equiv.ext
  intro u
  funext i
  change g i (f i (u i)) = w i (u i)
  obtain ⟨h₁,he₁⟩ := hf i
  obtain ⟨h₂,he₂⟩ := hg i
  obtain ⟨h₃,he₃⟩ := hw i
  rw [he₁,he₂,he₃]
  exact cast_apply_trans h₁ h₂ h₃ (u i)

/-- The common original ciphertext basis is independent of which
private ranked roster serves as the intermediate chart. -/
theorem mbqcOriginalRosterGeometryBasis_trans {p q r : List MBQCCopyPlan} (S : Type*) (clock : ℕ)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (k : q.map MBQCCopyPlan.dimensions = r.map MBQCCopyPlan.dimensions) :
    (mbqcOriginalRosterGeometryBasis h S clock).trans (mbqcOriginalRosterGeometryBasis k S clock) =
      mbqcOriginalRosterGeometryBasis (h.trans k) S clock := by
  let W (p : List MBQCCopyPlan) (i : Fin p.length) := MBQCOriginalRosterVertex p clock i → Bool
  let f := (mbqcOriginalRosterGeometryCopies h).piCongr (mbqcOriginalRosterGeometryWord h clock)
  let g := (mbqcOriginalRosterGeometryCopies k).piCongr (mbqcOriginalRosterGeometryWord k clock)
  let w := (mbqcOriginalRosterGeometryCopies (h.trans k)).piCongr (mbqcOriginalRosterGeometryWord (h.trans k) clock)
  have hc : f.trans g = w := by
    let hLen := congrArg List.length h
    let kLen := congrArg List.length k
    change ((finCongr (by simpa only [List.length_map] using hLen : p.length = q.length)).piCongr
      (W := W p) (Z := W q) (mbqcOriginalRosterGeometryWord h clock)).trans
      ((finCongr (by simpa only [List.length_map] using kLen : q.length = r.length)).piCongr
        (W := W q) (Z := W r) (mbqcOriginalRosterGeometryWord k clock)) = w
    apply finitePiCast_trans _ _ (W p) (W q) (W r)
    all_goals intro i; unfold mbqcOriginalRosterGeometryWord; exact ⟨_,rfl⟩
  apply Equiv.ext
  intro x
  exact Prod.ext (congrFun (congrArg DFunLike.coe hc) x.1) rfl

private theorem castArrow {A B X : Type u} (h : A = B) :
    (Equiv.cast h).arrowCongr (Equiv.refl X) = Equiv.cast (congrArg (fun A => A → X) h) := by
  subst B
  rfl

/-- The actual source frequency tags compose on the same public
original live vertex chart as the ciphertext. -/
theorem mbqcOriginalRosterGeometryCharacters_trans {p q r : List MBQCCopyPlan} (clock : ℕ)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (k : q.map MBQCCopyPlan.dimensions = r.map MBQCCopyPlan.dimensions) :
    (mbqcOriginalRosterGeometryCharacters h clock).trans (mbqcOriginalRosterGeometryCharacters k clock) =
      mbqcOriginalRosterGeometryCharacters (h.trans k) clock := by
  let W (p : List MBQCCopyPlan) (i : Fin p.length) := MBQCOriginalRosterVertex p clock i → MBQCOriginalKeyCharacter
  unfold mbqcOriginalRosterGeometryCharacters mbqcOriginalRosterGeometryCopies
  apply finitePiCast_trans _ _ (W p) (W q) (W r)
  all_goals intro i; unfold mbqcOriginalRosterGeometryVertex; exact ⟨_,castArrow _⟩

end

end QSampVerif
