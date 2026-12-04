import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawPlaced

set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev W := Fin 1 → ZMod 2
private abbrev Ch := MBQCOriginalKeyCharacter

/-- The other live vertices of the original copy have exactly the same
character value on both sides of a horizontal cut. Coordinates are the
ones on the original successor chart. -/
def mbqcOriginalHorizontalIdleCharacters {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (f : At rows cols k → Ch)
    (key : At rows cols (k+1) → Key) : ℂ :=
  ∏ j : {v : At rows cols (k+1) // v ≠ mbqcOriginalHorizontalRight h},
    mbqcOriginalKeyCharacter (f (mbqcOriginalHorizontalSurvivors h j.val).val) (key j.val)

/-- The active two original horizontal keys and the untouched idle key
product account for every character on the incoming physical chart. -/
theorem mbqcOriginalHorizontalCharacters_before {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode) (f : At rows cols k → Ch)
    (key : At rows cols (k+1) → Key) (δ : ZMod 8) (p : W × W) (d : W) :
    let old := ((mbqcOriginalHorizontalKeyCut h mode).symm (key,δ,p,d)).1
    let j := mbqcOriginalHorizontalRight h
    let l := mbqcOriginalHorizontalLeft h
    let A := mbqcOriginalHorizontalSurvivors h
    let o := mbqcOriginalHorizontalOpening mode δ (key j) p d
    mbqcOriginalLiveCharacters f old = mbqcOriginalHorizontalIdleCharacters h f key *
      (mbqcOriginalKeyCharacter (f l) o.left * mbqcOriginalKeyCharacter (f (A j).val) o.right) := by
  intro old j l A o
  let g (v : At rows cols k) := mbqcOriginalKeyCharacter (f v) (old v)
  let T := A.trans (Equiv.subtypeEquivRight (fun v => not_congr Subtype.val_injective.eq_iff))
  obtain ⟨hL,hR,_,hAway⟩ := mbqcOriginalHorizontalKeyCut_inverse h mode key δ p d
  have hL' : old l = o.left := hL
  have hR' : old (A j).val = o.right := hR
  change (∏ v : At rows cols k, g v) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ l]
  have hChange : (∏ v : {v : At rows cols k // v ≠ l}, g v.val) =
      ∏ v : At rows cols (k+1), g (A v).val := (T.prod_comp (fun v => g v.val)).symm
  rw [hChange,Fintype.prod_eq_mul_prod_subtype_ne _ j]
  have hIdle : (∏ v : {v : At rows cols (k+1) // v ≠ j}, g (A v.val).val) =
      mbqcOriginalHorizontalIdleCharacters h f key := by
    apply Finset.prod_congr rfl
    intro v _
    unfold g
    rw [show old (A v.val).val = key v.val from hAway v]
  have hActive : g l = mbqcOriginalKeyCharacter (f l) o.left := congrArg (mbqcOriginalKeyCharacter (f l)) hL'
  have hRight : g (A j).val = mbqcOriginalKeyCharacter (f (A j).val) o.right :=
    congrArg (mbqcOriginalKeyCharacter (f (A j).val)) hR'
  rw [hIdle,hActive,hRight]
  ring

/-- At the successor chart, only the surviving addressed endpoint's
character changes. The idle factors are exactly the old ones. -/
theorem mbqcOriginalHorizontalCharacters_after {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (f : At rows cols k → Ch)
    (key : At rows cols (k+1) → Key) :
    let j := mbqcOriginalHorizontalRight h
    let l := mbqcOriginalHorizontalLeft h
    let A := mbqcOriginalHorizontalSurvivors h
    mbqcOriginalLiveCharacters (mbqcOriginalHorizontalCharacters h f) key =
      mbqcOriginalHorizontalIdleCharacters h f key *
        mbqcOriginalKeyCharacter (mbqcOriginalCZCharacter (f l) (f (A j).val)).2 (key j) := by
  intro j l A
  let g := mbqcOriginalHorizontalCharacters h f
  have hj : g j = (mbqcOriginalCZCharacter (f l) (f (A j).val)).2 := by
    change Function.update (fun v => f (A v).val) j (mbqcOriginalCZCharacter (f l) (f (A j).val)).2 j = _
    exact Function.update_self _ _ _
  have hOther (v : {v : At rows cols (k+1) // v ≠ j}) : g v.val = f (A v.val).val := by
    change Function.update (fun v => f (A v).val) j (mbqcOriginalCZCharacter (f l) (f (A j).val)).2 v.val = _
    exact Function.update_of_ne v.property _ _
  change (∏ v, mbqcOriginalKeyCharacter (g v) (key v)) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j,hj,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg (fun x => mbqcOriginalKeyCharacter x (key v.val)) (hOther v)

private theorem matrixDyad_scale {A : Type*} (c d : ℂ) (u v : A → ℂ) :
    Matrix.vecMulVec (c • u) (star (d • v)) = (c * star d) • Matrix.vecMulVec u (star v) := by
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  ring

/-- The exact original weighted horizontal read on the physical live
vertex layout of an arbitrary copy. All other amplitudes and pads are
carried jointly, and the two coherent portions share the same original
raw, Pauli and copied decoded words. -/
theorem nativeMBQCOriginalFixedRawHorizontal_characterPlaced {n rows cols k r c : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (s : RoundStep n) (cap : ℕ) (raw : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (key : At rows cols (k+1) → Key) (aux : Matrix S S ℂ)
    (G H : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ψ φ : MBQCOriginalCopyBasis rows cols S k → ℂ) (f g : At rows cols k → Ch) :
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let E := mbqcOriginalHorizontalInputChart h S
    let F := mbqcOriginalHorizontalOutputChart h S
    let msg := List.ofFn (phaseBits δ)
    let read (p : W × W) := nativeMBQCDirectClippedWord cap raw+p.1
    let old (p : W × W) := ((mbqcOriginalHorizontalKeyCut h mode).symm (key,δ,p,read p)).1
    let pass := nativeMBQCOriginalHorizontalPass mode
    let j := mbqcOriginalHorizontalRight h
    let l := mbqcOriginalHorizontalLeft h
    let A := mbqcOriginalHorizontalSurvivors h
    let phys (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
        (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (t : At rows cols k → Ch) (p : W × W) :=
      mbqcOriginalLiveCharacters t (old p) •
        ((answerOperator s msg raw * K * mbqcOriginalPadBank (old p) aux) *ᵥ u)
    let outer (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
        (t : At rows cols k → Ch) (b : Bool) (q : W × W) :=
      (mbqcOriginalHorizontalCharacterOuter s cap δ (K.submatrix id E.symm) raw (t l) (t (A j).val) b q).submatrix id F
    let clear (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (t : At rows cols k → Ch) (b : Bool) (q : W × W) (d : W) :=
      mbqcOriginalHorizontalCharacterClear mode (u ∘ E.symm) (t l) (t (A j).val) b q d ∘ F
    let framed (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
        (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (t : At rows cols k → Ch) (q : W × W) (d : W) :=
      mbqcOriginalLiveCharacters (mbqcOriginalHorizontalCharacters h t) key • ∑ b : Bool,
        outer K t b q *ᵥ (mbqcOriginalPadBank key aux *ᵥ clear u t b q d)
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, if pass (read p) then
      Matrix.vecMulVec (phys G ψ f p) (star (phys H φ g p)) else 0) =
      ∑ q : W × W, ∑ d : W, if pass d then
        Matrix.vecMulVec (framed G ψ f q d) (star (framed H φ g q d)) else 0 := by
  intro R _ E F msg read old pass j l A phys outer clear framed
  let pos := nativeMBQCMeasuredChart R
  let survivor := key j
  let rest : Matrix R R ℂ := mbqcOriginalPadBank (fun v => key v.val) aux
  let nextPad := padXT survivor.1 survivor.2 ⊗ₖ rest
  let openKey (p : W × W) := mbqcOriginalHorizontalOpening mode δ survivor p (read p)
  let prior (p : W × W) :=
    ((padXT (openKey p).left.1 (openKey p).left.2 ⊗ₖ padXT (openKey p).right.1 (openKey p).right.2) ⊗ₖ rest).submatrix pos pos
  let idle := fun t => mbqcOriginalHorizontalIdleCharacters h t key
  have hOld (p : W × W) : (mbqcOriginalPadBank (old p) aux).submatrix E.symm E.symm = prior p := by
    obtain ⟨hL,hR,_,hAway⟩ := mbqcOriginalHorizontalKeyCut_inverse h mode key δ p (read p)
    change old p l = (openKey p).left at hL
    change mbqcOriginalHorizontalRightKey h (old p) = (openKey p).right at hR
    have hRest : (fun v : {v : At rows cols (k+1) // v ≠ j} =>
        mbqcOriginalHorizontalSurvivorKeys h (old p) v.val) = (fun v => key v.val) := funext hAway
    have he := mbqcOriginalPadBank_horizontalPair h (old p) aux
    change mbqcOriginalPadBank (old p) aux = (((padXT (old p l).1 (old p l).2 ⊗ₖ
      padXT (mbqcOriginalHorizontalRightKey h (old p)).1 (mbqcOriginalHorizontalRightKey h (old p)).2) ⊗ₖ
      mbqcOriginalPadBank (fun v => mbqcOriginalHorizontalSurvivorKeys h (old p) v.val) aux).submatrix
      (E.trans pos) (E.trans pos)) at he
    rw [hL,hR,hRest] at he
    rw [he]
    ext x y
    simp only [Matrix.submatrix_apply,Equiv.trans_apply,Equiv.apply_symm_apply,prior,rest]
    rfl
  have hPad : mbqcOriginalPadBank key aux = nextPad.submatrix F F := mbqcOriginalPadBank_focus j key aux
  let nativePhys (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (t : At rows cols k → Ch) (p : W × W) :=
    (mbqcOriginalKeyCharacter (t l) (openKey p).left * mbqcOriginalKeyCharacter (t (A j).val) (openKey p).right) •
      ((answerOperator s msg raw * K.submatrix id E.symm * prior p) *ᵥ (u ∘ E.symm))
  let nativeFrame (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (t : At rows cols k → Ch) (q : W × W) (d : W) :=
    mbqcOriginalHorizontalCharacterFrame s cap raw mode δ survivor rest (K.submatrix id E.symm) (u ∘ E.symm)
      (t l) (t (A j).val) q d
  have hPhys (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (t : At rows cols k → Ch) (p : W × W) :
      phys K u t p = idle t • nativePhys K u t p := by
    have hReindex := (mbqcPad_mulVec_pullback E (answerOperator s msg raw * K) (mbqcOriginalPadBank (old p) aux) u).symm
    rw [hOld p,Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id] at hReindex
    have hCharacter := mbqcOriginalHorizontalCharacters_before h mode t key δ p (read p)
    change mbqcOriginalLiveCharacters t (old p) = idle t * _ at hCharacter
    simp only [phys,nativePhys,hReindex,hCharacter,smul_smul]
    rfl
  have hFrame (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (t : At rows cols k → Ch) (q : W × W) (d : W) :
      framed K u t q d = idle t • nativeFrame K u t q d := by
    have hReindex (b : Bool) : outer K t b q *ᵥ (mbqcOriginalPadBank key aux *ᵥ clear u t b q d) =
        mbqcOriginalHorizontalCharacterOuter s cap δ (K.submatrix id E.symm) raw (t l) (t (A j).val) b q *ᵥ
          (nextPad *ᵥ mbqcOriginalHorizontalCharacterClear mode (u ∘ E.symm) (t l) (t (A j).val) b q d) := by
      rw [hPad]
      simp only [outer,clear,Matrix.mulVec_mulVec]
      exact mbqcPad_mulVec_pullback F.symm _ _ _
    have hCharacter := mbqcOriginalHorizontalCharacters_after h t key
    change mbqcOriginalLiveCharacters (mbqcOriginalHorizontalCharacters h t) key = idle t * _ at hCharacter
    simp only [framed,nativeFrame,mbqcOriginalHorizontalCharacterFrame,hReindex,hCharacter,smul_smul,nextPad]
    rfl
  have hRaw := nativeMBQCOriginalFixedRawHorizontal_characterRows s cap raw mode δ survivor rest
    (G.submatrix id E.symm) (H.submatrix id E.symm) (ψ ∘ E.symm) (φ ∘ E.symm) (f l) (f (A j).val) (g l) (g (A j).val)
  let c := idle f * star (idle g)
  have hIf (b : Bool) (M : Matrix (Qubits n) (Qubits n) ℂ) :
      (if b then c • M else 0) = c • (if b then M else 0) := by cases b <;> simp
  simp only [hPhys,hFrame,matrixDyad_scale]
  change ((Fintype.card (W × W) : ℂ)⁻¹ • ∑ p, if pass (read p) then
    c • Matrix.vecMulVec (nativePhys G ψ f p) (star (nativePhys H φ g p)) else 0) =
    ∑ q, ∑ d, if pass d then c • Matrix.vecMulVec (nativeFrame G ψ f q d) (star (nativeFrame H φ g q d)) else 0
  simp_rw [hIf,← Finset.smul_sum]
  rw [smul_comm (Fintype.card (W × W) : ℂ)⁻¹]
  exact congrArg ((idle f * star (idle g)) • ·) hRaw

end

end QSampVerif
