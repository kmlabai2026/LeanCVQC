import Theorems.Lem_QSampVerif_NativeMBQCOriginalFrameSupport
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFourierTrapRead

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

namespace MBQCOriginalRankedGraphRecord

/-- At a fixed original public graph record, the paired readout keeps
only the independently supported chronological frame tapes on its two
Fourier sides. This equality retains the exact decoded graph replies,
original resource pad average, and any downstream linear readout. -/
theorem selectedFourierFrames_sum {P : Prover} {p : List MBQCCopyPlan}
    {A S Y : Type*} [Fintype A] [Fintype S] [DecidableEq S] [AddCommMonoid Y] [Module ℂ Y]
    {cap start e z e' z' : ℕ} (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (E : Fin e ↪ Inputs p) (C : Fin z ↪ Inputs p) (F : Fin e' ↪ Inputs p) (D : Fin z' ↪ Inputs p)
    (K : Labels e z → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (L : Labels e' z' → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis p S 0 → ℂ) (ν : Labels e z) (ω : Labels e' z')
    (read : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] Y) :
    let Bits := MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count
    let Array := MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 r.count
    let T := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
    let chars := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
    let left := mbqcOriginalRosterSourceFourierSide E C K ψ ν
    let right := mbqcOriginalRosterSourceFourierSide F D L φ ω
    let cut (b : Bits) (d : NativeFramedOutcomes r.width r.accepts 0 r.count)
        (u : MBQCOriginalRosterCoherentSide P.n p S 0) :=
      nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d b u
    let value (b c : Bits) :=
      ∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count,
        (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a : A → ZMod 2 × ZMod 2,
          let u := cut b d left
          let v := cut c d right
          read a (mbqcOriginalTerminalSelectedCoherentAt selected r.correction a aux
            (r.matrix hCols u) (r.matrix hCols v) (u.clear ∘ T.symm) (v.clear ∘ T.symm) (chars u.charge) (chars v.charge))
    let Left := MBQCOriginalFourierChoice (J := Fin r.count) (fun j => decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))
    let Right := MBQCOriginalFourierChoice (J := Fin r.count) (fun j => decide (j.val ∈ mbqcOriginalMarkedFrameClocks F))
    (∑ b : Bits, ∑ c : Bits, value b c) =
      ∑ b : Left, ∑ c : Right, value (Array b.val) (Array c.val) := by
  intro Bits Array T chars left right cut value Left Right
  have hLeft (b : Fin r.count → Bool) (hBad : ∃ j, b j = true ∧ j.val ∉ mbqcOriginalMarkedFrameClocks E)
      (c : Bits) : value (Array b) c = 0 := by
    have hz (d : NativeFramedOutcomes r.width r.accepts 0 r.count) : (cut (Array b) d left).clear = 0 :=
      mbqcOriginalSourceFourierFrame_clear_zero cap (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k))
        r.raw r.angle E C ν K ψ r.masks d b hBad
    have hAt (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (a : A → ZMod 2 × ZMod 2) :
        let u := cut (Array b) d left
        let v := cut c d right
        read a (mbqcOriginalTerminalSelectedCoherentAt selected r.correction a aux
          (r.matrix hCols u) (r.matrix hCols v) (u.clear ∘ T.symm) (v.clear ∘ T.symm) (chars u.charge) (chars v.charge)) = 0 := by
      intro u v
      have hClear : u.clear ∘ T.symm = 0 := by rw [show u.clear = 0 from hz d]; rfl
      exact mbqcOriginalGraphSelectedRead_zero_left selected r.correction a aux (r.matrix hCols u) (r.matrix hCols v)
        _ _ _ _ hClear (read a)
    simp only [value,hAt,Finset.sum_const_zero,smul_zero]
  have hRight (c : Fin r.count → Bool) (hBad : ∃ j, c j = true ∧ j.val ∉ mbqcOriginalMarkedFrameClocks F)
      (b : Bits) : value b (Array c) = 0 := by
    have hz (d : NativeFramedOutcomes r.width r.accepts 0 r.count) : (cut (Array c) d right).clear = 0 :=
      mbqcOriginalSourceFourierFrame_clear_zero cap (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k))
        r.raw r.angle F D ω L φ r.masks d c hBad
    have hAt (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (a : A → ZMod 2 × ZMod 2) :
        let u := cut b d left
        let v := cut (Array c) d right
        read a (mbqcOriginalTerminalSelectedCoherentAt selected r.correction a aux
          (r.matrix hCols u) (r.matrix hCols v) (u.clear ∘ T.symm) (v.clear ∘ T.symm) (chars u.charge) (chars v.charge)) = 0 := by
      intro u v
      have hClear : v.clear ∘ T.symm = 0 := by rw [show v.clear = 0 from hz d]; rfl
      exact mbqcOriginalGraphSelectedRead_zero_right selected r.correction a aux (r.matrix hCols u) (r.matrix hCols v)
        _ _ _ _ hClear (read a)
    simp only [value,hAt,Finset.sum_const_zero,smul_zero]
  calc
    _ = ∑ b : Left, ∑ c : Bits, value (Array b.val) c :=
      mbqcOriginalMarkedFrameChoices_sum E (fun b => ∑ c : Bits, value b c) (fun b h => by
        change (∑ c : Bits, value (Array b) c) = 0
        simp only [hLeft b h,Finset.sum_const_zero])
    _ = _ := Finset.sum_congr rfl fun b _ =>
      mbqcOriginalMarkedFrameChoices_sum F (value (Array b.val)) (fun c h => hRight c h (Array b.val))

end MBQCOriginalRankedGraphRecord

end

end QSampVerif
