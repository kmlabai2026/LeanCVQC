import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameMean
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameSupport

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord RSPMBQCSharedReplay
open Distillation CCZInjection
open scoped Classical Matrix

private theorem frameMean_sum2_smul {A B Y : Type*} [Fintype A] [Fintype B] [AddCommMonoid Y] [Module ℝ Y]
    (weight : ℝ) (term : A → B → Y) :
    (∑ a : A, ∑ b : B, weight • term a b) = weight • (∑ a : A, ∑ b : B, term a b) := by
  simp only [Finset.smul_sum]

private theorem frameMean_coefficient {A B Y : Type*} [Fintype A] [Fintype B] [AddCommMonoid Y] [Module ℝ Y]
    (scale average weight : ℝ) (input output : A → B → Y) (h : ∀ a b, input a b = weight • output a b) :
    scale • (average • ∑ a : A, ∑ b : B, input a b) = ((scale*average)*weight) • ∑ a : A, ∑ b : B, output a b := by
  simp only [h,frameMean_sum2_smul,smul_smul,mul_assoc]

/-- Reindex the original paired Fourier output with the two supported
frame-letter pairs outside the common unused-reply, Bell, source-raw,
angle and correction means. Every physical graph, Pauli and terminal
record is kept in the common inner row. -/
theorem graphRecordedFrameMean_pairRegroup
    {U B I J Edge Terminal L R Angle Pauli Phase F G Y : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype J] [Fintype Edge] [Fintype Terminal]
    [Fintype L] [Fintype R] [Fintype Angle] [Fintype Pauli] [Fintype Phase] [Fintype F] [Fintype G]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) [DecidablePred pass]
    (row : U → B → I → J → Edge → Terminal → L → R → Angle → Pauli → Phase → F → G → Y) :
    scale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U, ∑ a : B, if pass a then
      ∑ i : I, ∑ j : J, ∑ edge : Edge, ∑ terminal : Terminal, ∑ ν : L, ∑ ω : R,
        (Fintype.card Angle : ℝ)⁻¹ • ∑ angle : Angle, ∑ q : Pauli,
          (Fintype.card Phase : ℝ)⁻¹ • ∑ τ : Phase, ∑ f : F, ∑ g : G,
            row u a i j edge terminal ν ω angle q τ f g
      else 0) =
    ∑ l : F × L, ∑ r : G × R, graphRecordedFrameMean scale pass fun u a i angle τ =>
      ∑ edge : Edge, ∑ terminal : Terminal, ∑ q : Pauli, ∑ j : J,
        row u a i j edge terminal l.2 r.2 angle q τ l.1 r.1 := by
  let A := U × B × I × J × Edge × Terminal × L × R × Angle × Pauli × Phase × F × G
  let B' := (F × L) × (G × R) × U × B × I × Angle × Phase × Edge × Terminal × Pauli × J
  let shuffle : A ≃ B' :=
    ⟨fun ⟨u,a,i,j,edge,terminal,ν,ω,angle,q,τ,f,g⟩ => ⟨⟨f,ν⟩,⟨g,ω⟩,u,a,i,angle,τ,edge,terminal,q,j⟩,
      fun ⟨⟨f,ν⟩,⟨g,ω⟩,u,a,i,angle,τ,edge,terminal,q,j⟩ => ⟨u,a,i,j,edge,terminal,ν,ω,angle,q,τ,f,g⟩,
      by rintro ⟨u,a,i,j,edge,terminal,ν,ω,angle,q,τ,f,g⟩; rfl,
      by rintro ⟨⟨f,ν⟩,⟨g,ω⟩,u,a,i,angle,τ,edge,terminal,q,j⟩; rfl⟩
  let α := (Fintype.card Angle : ℝ)⁻¹
  let c := (Fintype.card Phase : ℝ)⁻¹
  let weight := (scale * (Fintype.card U : ℝ)⁻¹) * (α*c)
  let term : B' → Y := fun ⟨l,r,u,a,i,angle,τ,edge,terminal,q,j⟩ =>
    if pass a then row u a i j edge terminal l.2 r.2 angle q τ l.1 r.1 else 0
  have hBefore (value : A → Y) :
      (∑ u : U, ∑ a : B, ∑ i : I, ∑ j : J, ∑ edge : Edge, ∑ terminal : Terminal,
        ∑ ν : L, ∑ ω : R, ∑ angle : Angle, ∑ q : Pauli, ∑ τ : Phase, ∑ f : F, ∑ g : G, value ⟨u, a, i, j, edge, terminal, ν, ω, angle, q, τ, f, g⟩) = ∑ x : A, value x := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun edge _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun terminal _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun angle _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_prod_type]
  have hAfter (value : B' → Y) :
      (∑ l : F × L, ∑ r : G × R, ∑ u : U, ∑ a : B, ∑ i : I, ∑ angle : Angle,
        ∑ τ : Phase, ∑ edge : Edge, ∑ terminal : Terminal, ∑ q : Pauli, ∑ j : J, value ⟨l, r, u, a, i, angle, τ, edge, terminal, q, j⟩) = ∑ x : B', value x := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun angle _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun edge _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun terminal _ => ?_
    rw [Fintype.sum_prod_type]

  have hOriginal (u : U) (a : B) :
      (if pass a then
        ∑ i : I, ∑ j : J, ∑ edge : Edge, ∑ terminal : Terminal, ∑ ν : L, ∑ ω : R,
          α • ∑ angle : Angle, ∑ q : Pauli, c • ∑ τ : Phase, ∑ f : F, ∑ g : G,
            row u a i j edge terminal ν ω angle q τ f g else 0) =
      (α*c) • ∑ i : I, ∑ j : J, ∑ edge : Edge, ∑ terminal : Terminal, ∑ ν : L, ∑ ω : R,
        ∑ angle : Angle, ∑ q : Pauli, ∑ τ : Phase, ∑ f : F, ∑ g : G,
          term (shuffle ⟨u,a,i,j,edge,terminal,ν,ω,angle,q,τ,f,g⟩) := by
    by_cases h : pass a
    · simp only [term,shuffle,Equiv.coe_fn_mk,if_pos h]
      simp only [← Finset.smul_sum,smul_smul]
    · simp only [term,shuffle,Equiv.coe_fn_mk,if_neg h,Finset.sum_const_zero,smul_zero]
  have hProfile (l : F × L) (r : G × R) :
      graphRecordedFrameMean scale pass (fun u a i angle τ =>
        ∑ edge : Edge, ∑ terminal : Terminal, ∑ q : Pauli, ∑ j : J,
          row u a i j edge terminal l.2 r.2 angle q τ l.1 r.1) =
      weight • ∑ u : U, ∑ a : B, ∑ i : I, ∑ angle : Angle, ∑ τ : Phase, ∑ edge : Edge,
        ∑ terminal : Terminal, ∑ q : Pauli, ∑ j : J, term ⟨l,r,u,a,i,angle,τ,edge,terminal,q,j⟩ := by
    have hCell (u : U) (a : B) :
        (@ite Y (pass a) (Classical.propDecidable (pass a)) (∑ i : I, α • ∑ angle : Angle, c • ∑ τ : Phase,
          ∑ edge : Edge, ∑ terminal : Terminal, ∑ q : Pauli, ∑ j : J,
            row u a i j edge terminal l.2 r.2 angle q τ l.1 r.1) 0) =
        (α*c) • ∑ i : I, ∑ angle : Angle, ∑ τ : Phase, ∑ edge : Edge,
          ∑ terminal : Terminal, ∑ q : Pauli, ∑ j : J, term ⟨l,r,u,a,i,angle,τ,edge,terminal,q,j⟩ := by
      by_cases h : pass a
      · simp only [term,if_pos h,← Finset.smul_sum,smul_smul]
      · simp only [term,if_neg h,Finset.sum_const_zero,smul_zero]
    unfold graphRecordedFrameMean
    exact frameMean_coefficient scale (Fintype.card U : ℝ)⁻¹ (α*c) _ _ hCell
  calc
    _ = weight • (∑ v : A, term (shuffle v)) := by
      refine (frameMean_coefficient scale (Fintype.card U : ℝ)⁻¹ (α*c) _ _ hOriginal).trans ?_
      exact congrArg (weight • ·) (hBefore (term ∘ shuffle))
    _ = weight • (∑ v : B', term v) := congrArg (weight • ·) (shuffle.sum_comp term)
    _ = _ := by
      symm
      refine (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => hProfile l r).trans ?_
      refine (frameMean_sum2_smul weight _).trans ?_
      exact congrArg (weight • ·) (hAfter term)

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The literal guarded recorded output is the sum of supported
paired frame means, on the same original readout at every Bell,
edge, Pauli and terminal record. -/
theorem protocolNativeGraphOriginalRecordedOutput_frameMeans {W A O R B I T : Type*}
    [Fintype W] [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {e₁ z₁ e₂ z₂ : ℕ} (front : ClassicalVerifier) (P : Prover) (x : Str)
    (stop cap r : ℕ) [NeZero r] (p : List MBQCCopyPlan) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (priorLog : RSPAttemptLog) (E : MBQCOriginalRosterBasis p R 0 ≃ B × R) (ψ φ : B → ℂ)
    (spectator : W → Matrix R T ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ Inputs p) (comp₁ : Fin z₁ ↪ Inputs p)
    (equator₂ : Fin e₂ ↪ Inputs p) (comp₂ : Fin z₂ ↪ Inputs p)
    (K : Labels e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (L : Labels e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (selected : A ↪ Rows p) (allowL : Labels e₁ z₁ → Prop) (allowR : Labels e₂ z₂ → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds p) →
      Path P (stop+1+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum →
      (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) (scale : ℝ) :
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let n := mbqcPlanEdgeRounds p
    let t := (mbqcOriginalTerminalSizes p).sum
    let clearL (u : W) (j : T) (v : MBQCOriginalRosterBasis p R 0) := ψ (E v).1 * spectator u (E v).2 j
    let clearR (u : W) (j : T) (v : MBQCOriginalRosterBasis p R 0) := φ (E v).1 * spectator u (E v).2 j
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p R (front.msgBound x) mode step
    let width (j : ℕ) := (D j).width
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 n
    let Path₁ := Path P start n
    let Path₂ := Path P (start+n) t
    let Mask := FutureUseMasks width 0 n
    let Corr := Rows p → ZMod 4
    let left (a : Outcome bell) (i : I) ν := if allowL ν then responseKraus bell msg a * K ν i else 0
    let right (a : Outcome bell) (i : I) ν := if allowR ν then responseKraus bell msg a * L ν i else 0
    let G (u : W) (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ (left a i) (clearL u j)
    let H (u : W) (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ (right a i) (clearR u j)
    let F₁ := MBQCOriginalFourierChoice (fun j : Fin n => decide (j.val ∈ mbqcOriginalMarkedFrameClocks equator₁))
    let F₂ := MBQCOriginalFourierChoice (fun j : Fin n => decide (j.val ∈ mbqcOriginalMarkedFrameClocks equator₂))
    let _ : Fintype F₁ := inferInstance
    let _ : Fintype F₂ := inferInstance
    let array := MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 n
    let pass (a : Outcome bell) := rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true
    let row (u : W) (a : Outcome bell) (i : I) (j : T) (edge : Path₁) (terminal : Path₂)
        (ν : Labels e₁ z₁) (ω : Labels e₂ z₂) (angle : Public) (q : Mask) (τ : Corr) (f : F₁) (g : F₂) :=
      let record := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R) (cap := front.msgBound x)
        edge terminal angle τ (fun _ => false) q
      record.selectedPairedOutput hCols (G u a i j ν) (H u a i j ω) (array f.val) (array g.val)
        selected aux (observe a edge terminal)
    (scale • ((Fintype.card W : ℝ)⁻¹ • ∑ u : W,
      protocolNativeGraphOriginalRecordedOutput front P x stop cap r p hCols priorLog E ψ φ (spectator u) aux
        equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe)) =
    ∑ f : F₁ × Labels e₁ z₁, ∑ g : F₂ × Labels e₂ z₂,
      graphRecordedFrameMean scale pass fun u a i angle τ =>
        ∑ edge : Path₁, ∑ terminal : Path₂, ∑ q : Mask, ∑ j : T,
          row u a i j edge terminal f.2 g.2 angle q τ f.1 g.1 := by
  intro bell msg start n t clearL clearR mode step D width Public Path₁ Path₂ Mask Corr left right G H F₁ F₂
    instL instR array pass row
  let _ : Fintype F₁ := instL
  let _ : Fintype F₂ := instR
  let _ : DecidablePred pass := fun a => inferInstanceAs (Decidable (rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true))
  have hRealAction (a : ℝ) (v : O → ℂ) : (a : ℂ) • v = a • v := by
    ext o
    simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  have hCell (u : W) :
      protocolNativeGraphOriginalRecordedOutput front P x stop cap r p hCols priorLog E ψ φ (spectator u) aux
        equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe =
      ∑ a : Outcome bell, if pass a then
        ∑ i : I, ∑ j : T, ∑ edge : Path₁, ∑ terminal : Path₂, ∑ ν : Labels e₁ z₁, ∑ ω : Labels e₂ z₂,
          (Fintype.card Public : ℝ)⁻¹ • ∑ angle : Public, ∑ q : Mask,
            (Fintype.card Corr : ℝ)⁻¹ • ∑ τ : Corr, ∑ f : F₁, ∑ g : F₂,
              row u a i j edge terminal ν ω angle q τ f g else 0 := by
    have h := protocolNativeGraphOriginalRecordedOutput_supportedFrames front P x stop cap r p hCols priorLog E ψ φ
      (spectator u) aux equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe
    simpa only [← Complex.ofReal_natCast,← Complex.ofReal_inv,hRealAction] using h
  simp only [hCell]
  exact graphRecordedFrameMean_pairRegroup scale pass row

end QSampVerif.HNTest.NativeMeasurement
