import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterPlacement
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyStep
import Theorems.Lem_QSampVerif_NativePacketCoherentSuffix

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation
open scoped Matrix Classical

noncomputable section

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev Pad (rows cols k : ℕ) := W rows cols k × W rows cols k
private abbrev Vertex (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- One charged side carries the genuine shared ciphertext operator and
clear copy factor, with one source frequency at each live vertex. -/
structure MBQCOriginalCopyCoherentSide (n rows cols : ℕ) (S : Type*) (k : ℕ) where
  cipher : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ
  clear : MBQCOriginalCopyBasis rows cols S k → ℂ
  charge : Vertex rows cols k → MBQCOriginalKeyCharacter

/-- Evaluate one coherent side with all original retained long pads. -/
def MBQCOriginalCopyCoherentSide.ket {n rows cols k : ℕ} {S : Type*} [Fintype S]
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (key : Vertex rows cols k → Key) (aux : Matrix S S ℂ) : Qubits n → ℂ :=
  mbqcOriginalLiveCharacters u.charge key • (u.cipher *ᵥ (mbqcOriginalPadBank key aux *ᵥ u.clear))

/-- Advance the exact original horizontal copy with one Fourier part. -/
def MBQCOriginalCopyCoherentSide.horizontal {n rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (q : NativeMeasuredWord 1 × NativeMeasuredWord 1)
    (d : NativeMeasuredWord 1) (b : Bool) : MBQCOriginalCopyCoherentSide n rows cols S (k+1) :=
  let R := MBQCOriginalHorizontalRest h S
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalHorizontalInputChart h S
  let F := mbqcOriginalHorizontalOutputChart h S
  let j := mbqcOriginalHorizontalRight h
  let f := u.charge (mbqcOriginalHorizontalLeft h)
  let g := u.charge (mbqcOriginalHorizontalSurvivors h j).val
  { cipher := (mbqcOriginalHorizontalCharacterOuter s cap δ (u.cipher.submatrix id E.symm) raw f g b q).submatrix id F
    clear := mbqcOriginalHorizontalCharacterClear mode (u.clear ∘ E.symm) f g b q d ∘ F
    charge := mbqcOriginalHorizontalCharacters h u.charge }

/-- The vertical original command has one coherent part, with no
measured word. Its changed charge is the transported CZ character. -/
def MBQCOriginalCopyCoherentSide.vertical {n rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (s : RoundStep n) (raw : Qubits s.outW.length)
    (b : Bool) : MBQCOriginalCopyCoherentSide n rows cols S (k+1) :=
  let E := mbqcOriginalCopyVerticalEquiv S h
  let A := mbqcOriginalVerticalPlacedUndo h S
  { cipher := answerOperator s [] raw * (u.cipher * A).submatrix id E
    clear := if b then 0 else (A *ᵥ u.clear) ∘ E
    charge := mbqcOriginalVerticalCharacters h u.charge ∘ mbqcOriginalVerticalRetain h }

/-- Advance on the physical copy clock, using its observed original
measured width and the fixed signed Fourier part on this side. -/
def mbqcOriginalCopyCoherentAdvance {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : Pad rows cols k) (d : W rows cols k) (b : Bool) : MBQCOriginalCopyCoherentSide n rows cols S (k+1) :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    let e := mbqcOriginalCopyHorizontalWord h
    u.horizontal h cap s raw (mode r c) (mbqcOriginalCopyAngleAt rows cols angles k) (e q.1,e q.2) (e d) b
  | some (.vertical _ _) => u.vertical h s raw b
  | none => ⟨0,0,fun _ => 0⟩

theorem mbqcOriginalCopyCoherentAdvance_horizontal {n rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : Pad rows cols k) (d : W rows cols k) (b : Bool) :
    let e := mbqcOriginalCopyHorizontalWord h
    mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b =
      u.horizontal h cap s raw (mode r c) (mbqcOriginalCopyAngleAt rows cols angles k) (e q.1,e q.2) (e d) b := by
  intro e
  unfold mbqcOriginalCopyCoherentAdvance
  split
  · rename_i r₀ c₀ h₀
    have hPos := Option.some.inj (h.symm.trans h₀)
    cases hPos
    rfl
  · rename_i r₀ c₀ h₀
    rw [h] at h₀
    cases h₀
  · rename_i hz
    rw [h] at hz
    cases hz

theorem mbqcOriginalCopyCoherentAdvance_vertical {n rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : Pad rows cols k) (d : W rows cols k) (b : Bool) :
    mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b = u.vertical h s raw b := by
  unfold mbqcOriginalCopyCoherentAdvance
  split
  · rename_i r₀ c₀ h₀
    rw [h] at h₀
    cases h₀
  · rename_i r₀ c₀ h₀
    have hPos := Option.some.inj (h.symm.trans h₀)
    cases hPos
    rfl
  · rename_i hz
    rw [h] at hz
    cases hz

private theorem nativeCopyDyad_smul {A : Type*} (a b : ℂ) (u v : A → ℂ) :
    Matrix.vecMulVec (a • u) (star (b • v)) = (a * star b) • Matrix.vecMulVec u (star v) := by
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  ring

/-- The original native copy step has its exact coherent cross-term
expansion on the incoming and outgoing physical live charts. -/
theorem nativeMBQCOriginalCopyCoherentStep_average {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (hk : k < (brickworkEdges rows cols).length) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j) (s : RoundStep n) (raw : Qubits s.outW.length)
    (next : Vertex rows cols (k+1) → Key) (aux : Matrix S S ℂ) (u v : MBQCOriginalCopyCoherentSide n rows cols S k) :
    let select := mbqcOriginalCopyProjectedRaw rows cols cap k s
    let A := answerOperator s (mbqcOriginalCopyPublicMessage rows cols angles k) raw
    let accept := mbqcOriginalCopyAccept rows cols mode k
    let old (p : Pad rows cols k) :=
      (mbqcOriginalCopyInverseKeyStep rows cols mode k (angles k) p (select raw+p.1) next).1
    let move w := mbqcOriginalCopyCoherentAdvance w cap s raw mode angles
    (Fintype.card (Pad rows cols k) : ℂ)⁻¹ • (∑ p : Pad rows cols k, if select raw+p.1 ∈ accept then
      Matrix.vecMulVec (A *ᵥ u.ket (old p) aux) (star (A *ᵥ v.ket (old p) aux)) else 0) =
    ∑ q : Pad rows cols k, ∑ d ∈ accept, ∑ b : Bool, ∑ e : Bool,
      Matrix.vecMulVec ((move u q d b).ket next aux) (star ((move v q d e).ket next aux)) := by
  intro select A accept old move
  have hEdge := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case horizontal r c =>
    have h := hEdge.trans (congrArg some he)
    let e := mbqcOriginalCopyHorizontalWord h
    let pair := e.prodCongr e
    let δ := mbqcOriginalCopyAngleAt rows cols angles k
    let pass := nativeMBQCOriginalHorizontalPass (mode r c)
    have hAccept : accept = Finset.univ.filter (fun d => pass (e d)) := mbqcOriginalCopyAccept_horizontal h mode
    have hRaw (p : Pad rows cols k) : e (select raw+p.1) = nativeMBQCDirectClippedWord cap raw + (pair p).1 :=
      mbqcOriginalCopyProjectedRaw_add_horizontal h s raw p.1
    have hKey (p : Pad rows cols k) : old p = ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm
        (next,δ,pair p,nativeMBQCDirectClippedWord cap raw+(pair p).1)).1 := by
      unfold old
      rw [mbqcOriginalCopyInverseKeyStep_horizontal h,← hRaw]
      rfl
    have hMsg : A = answerOperator s (List.ofFn (phaseBits δ)) raw := by
      unfold A
      rw [mbqcOriginalCopyPublicMessage_horizontal angles h]
    have hMove (w : MBQCOriginalCopyCoherentSide n rows cols S k) (q : Pad rows cols k) (d : W rows cols k) (b : Bool) :
        move w q d b = w.horizontal h cap s raw (mode r c) δ (pair q) (e d) b :=
      mbqcOriginalCopyCoherentAdvance_horizontal h w cap s raw mode angles q d b
    let left (p : NativeMeasuredWord 1 × NativeMeasuredWord 1) :=
      let d := nativeMBQCDirectClippedWord cap raw+p.1
      let key := ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm (next,δ,p,d)).1
      let response := answerOperator s (List.ofFn (phaseBits δ)) raw
      if pass d then Matrix.vecMulVec (response *ᵥ u.ket key aux) (star (response *ᵥ v.ket key aux)) else 0
    let right (q : NativeMeasuredWord 1 × NativeMeasuredWord 1) (d : NativeMeasuredWord 1) :=
      if pass d then ∑ b : Bool, ∑ e' : Bool,
        Matrix.vecMulVec ((u.horizontal h cap s raw (mode r c) δ q d b).ket next aux)
          (star ((v.horizontal h cap s raw (mode r c) δ q d e').ket next aux)) else 0
    rw [hMsg,hAccept,Fintype.card_congr pair]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_filter,hRaw,hKey,hMove]
    change _ • (∑ p : Pad rows cols k, left (pair p)) = ∑ q : Pad rows cols k, ∑ d : W rows cols k, right (pair q) (e d)
    rw [pair.sum_comp left]
    have hSum (q : Pad rows cols k) : (∑ d : W rows cols k, right (pair q) (e d)) = ∑ d, right (pair q) d :=
      e.sum_comp (right (pair q))
    simp only [hSum]
    rw [pair.sum_comp (fun q => ∑ d, right q d)]
    have hPlace := nativeMBQCOriginalFixedRawHorizontal_characterPlaced h s cap raw (mode r c) δ next aux
      u.cipher v.cipher u.clear v.clear u.charge v.charge
    simpa only [left,right,MBQCOriginalCopyCoherentSide.horizontal,MBQCOriginalCopyCoherentSide.ket,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,Matrix.mul_assoc,Finset.smul_sum,nativeCoherentDyad_sum] using hPlace
  case vertical r c =>
    have h := hEdge.trans (congrArg some he)
    have hWidth : mbqcOriginalCopyMeasuredWidth rows cols k = 0 := by simp only [mbqcOriginalCopyMeasuredWidth,h]
    let e : W rows cols k ≃ NativeMeasuredWord 0 := Equiv.cast (congrArg NativeMeasuredWord hWidth)
    let _ : Subsingleton (W rows cols k) := e.injective.subsingleton
    let _ : Unique (W rows cols k) := uniqueOfSubsingleton 0
    let _ : Unique (Pad rows cols k) := uniqueOfSubsingleton (0,0)
    let key := (mbqcOriginalVerticalKeyCut h).symm next
    have hKey (p : Pad rows cols k) : old p = key := mbqcOriginalCopyInverseKeyStep_vertical h mode (angles k) p _ next
    have hAccept : accept = Finset.univ := mbqcOriginalCopyAccept_vertical h mode
    have hMsg : A = answerOperator s [] raw := by unfold A; rw [mbqcOriginalCopyPublicMessage_vertical angles h]
    have hMove (w : MBQCOriginalCopyCoherentSide n rows cols S k) (q : Pad rows cols k) (d : W rows cols k) (b : Bool) :
        move w q d b = w.vertical h s raw b := mbqcOriginalCopyCoherentAdvance_vertical h w cap s raw mode angles q d b
    have hCharge (w : MBQCOriginalCopyCoherentSide n rows cols S k) : mbqcOriginalLiveCharacters w.charge key =
        mbqcOriginalLiveCharacters (w.vertical h s raw false).charge next := by
      have hC := mbqcOriginalVerticalKeyCut_characters h w.charge key
      rw [Equiv.apply_symm_apply] at hC
      exact hC
    have hStep := nativeMBQCOriginalFixedRawVertical h s raw key aux u.cipher v.cipher u.clear v.clear
    rw [hAccept,hMsg]
    simp only [Finset.mem_univ,if_true,Fintype.sum_unique,Fintype.card_unique,Nat.cast_one,inv_one,one_smul,hKey,hMove]
    simp only [Fintype.sum_bool,MBQCOriginalCopyCoherentSide.ket,Matrix.mulVec_smul,hCharge,
      MBQCOriginalCopyCoherentSide.vertical,Bool.false_eq_true,if_true,if_false,Matrix.mulVec_zero,smul_zero,
      star_zero,Matrix.vecMulVec_zero,Matrix.zero_vecMulVec,zero_add,nativeCopyDyad_smul]
    have hNext : (mbqcOriginalVerticalKeyCut h) key = next := Equiv.apply_symm_apply _ _
    simpa only [MBQCOriginalCopyCoherentSide.vertical,Matrix.mulVec_mulVec,Matrix.mul_assoc,hNext] using
      (congrArg ((mbqcOriginalLiveCharacters (u.vertical h s raw false).charge next *
        star (mbqcOriginalLiveCharacters (v.vertical h s raw false).charge next)) • ·) hStep)

end

end QSampVerif
