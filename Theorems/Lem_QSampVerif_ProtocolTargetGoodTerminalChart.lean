import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalOriginal
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript
import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ RealCompilerLayout NativeEvalProgram
open scoped Matrix Classical
attribute [local irreducible] targetTicketBits targetWorkNumbering

private abbrev FullWidth (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem targetOutputPacketPlace_off {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (i : OutsideSelection (targetOutputSelection lam C h)) (j : Fin (3*7^v)) :
    place (i.val,j) ∉ Set.range (targetOutputPacketPlace lam C h place) := by
  rintro ⟨⟨q,b⟩,hq⟩
  exact i.property ⟨q,congrArg Prod.fst (place.injective hq)⟩

private abbrev TerminalReference {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) :=
  (OutsideSelection (targetOutputSelection lam C h) → Report v) × AmbientPacketReference place

private noncomputable def terminalReferenceAt {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    TerminalReference lam C h place :=
  (fun j => (ambientPacketBasis place x).1 j.val,(ambientPacketBasis place x).2)

private theorem terminalReferenceAt_eq_iff {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) (x y : Qubits ambient) :
    terminalReferenceAt lam C h place x = terminalReferenceAt lam C h place y ↔
      (ambientPacketBasis (targetOutputPacketPlace lam C h place) x).2 =
        (ambientPacketBasis (targetOutputPacketPlace lam C h place) y).2 := by
  let out := targetOutputPacketPlace lam C h place
  have hRead (j : Fin ambient) (hOff : j ∉ Set.range out)
      (hy : (ambientPacketBasis out x).2 = (ambientPacketBasis out y).2) : x j = y j :=
    congrFun hy ⟨j,hOff⟩
  have hBit : Function.Injective packetBit := by decide
  constructor
  · intro hh
    funext j
    change x j.val = y j.val
    by_cases hj : j.val ∈ Set.range place
    · obtain ⟨⟨i,p⟩,hi⟩ := hj
      have hoff : i ∉ Set.range (targetOutputSelection lam C h) := by
        rintro ⟨q,hq⟩
        apply j.property
        refine ⟨(q,p),?_⟩
        change place (targetOutputSelection lam C h q,p) = j.val
        rw [hq,hi]
      have hA := congrFun (congrFun (congrArg Prod.fst hh) ⟨i,hoff⟩) (finProdFinEquiv.symm p)
      change (ambientPacketBasis place x).1 i (finProdFinEquiv.symm p) =
        (ambientPacketBasis place y).1 i (finProdFinEquiv.symm p) at hA
      rw [ambientPacketBasis_used,ambientPacketBasis_used,Equiv.apply_symm_apply,hi] at hA
      exact hBit hA
    · exact congrFun (congrArg Prod.snd hh) ⟨j.val,hj⟩
  · intro hy
    apply Prod.ext
    · funext i p
      change (ambientPacketBasis place x).1 i.val p = (ambientPacketBasis place y).1 i.val p
      rw [ambientPacketBasis_used,ambientPacketBasis_used]
      exact congrArg packetBit (hRead _ (targetOutputPacketPlace_off lam C h place i _) hy)
    · funext j
      change x j.val = y j.val
      apply hRead _ ?_ hy
      rintro ⟨⟨q,p⟩,hq⟩
      exact j.property ⟨(targetOutputSelection lam C h q,p),hq⟩

/-- The physical reference for the output-only measurement chart is exactly
the omitted work packets and the original full-chart reference. -/
noncomputable def targetOutputReference {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) :
    AmbientPacketReference (targetOutputPacketPlace lam C h place) ≃ TerminalReference lam C h place := by
  let out := targetOutputPacketPlace lam C h place
  let chart := ambientPacketBasis out
  let f (r : AmbientPacketReference out) := terminalReferenceAt lam C h place (chart.symm (fun _ _ => 0,r))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro r s hs
    have hEq := (terminalReferenceAt_eq_iff lam C h place _ _).1 hs
    change (chart (chart.symm (fun _ _ => 0,r))).2 = (chart (chart.symm (fun _ _ => 0,s))).2 at hEq
    simpa only [Equiv.apply_symm_apply] using hEq
  · intro r
    let a := (selectedRegister (targetOutputSelection lam C h) (Report v)).symm (fun _ _ => 0,r.1)
    let x := (ambientPacketBasis place).symm (a,r.2)
    have hFull : terminalReferenceAt lam C h place x = r := by
      apply Prod.ext
      · funext j
        change (ambientPacketBasis place x).1 j.val = r.1 j
        simp only [x,Equiv.apply_symm_apply,a,selectedRegister_symm_unused]
      · simp only [terminalReferenceAt,x,Equiv.apply_symm_apply]
    refine ⟨(chart x).2,?_⟩
    change terminalReferenceAt lam C h place (chart.symm (fun _ _ => 0,(chart x).2)) = r
    rw [← hFull]
    apply (terminalReferenceAt_eq_iff lam C h place _ _).2
    change (chart (chart.symm (fun _ _ => 0,(chart x).2))).2 = (chart x).2
    rw [Equiv.apply_symm_apply]

theorem targetOutputReference_at {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    targetOutputReference lam C h place ((ambientPacketBasis (targetOutputPacketPlace lam C h place) x).2) =
      (fun j => (ambientPacketBasis place x).1 j.val,(ambientPacketBasis place x).2) := by
  change terminalReferenceAt lam C h place ((ambientPacketBasis (targetOutputPacketPlace lam C h place)).symm
    (fun _ _ => 0,(ambientPacketBasis (targetOutputPacketPlace lam C h place) x).2)) = terminalReferenceAt lam C h place x
  exact (terminalReferenceAt_eq_iff lam C h place _ _).2 (by simp only [Equiv.apply_symm_apply])

/-- The exact original preterminal encoded core, expressed in the
measurement chart. The compiler's auxiliary packets and original
ciphertext reference remain present for the terminal good-branch law. -/
theorem targetGoodTerminalOriginalAmplitude_placed {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (keys : RegisterKeys v (FullWidth lam C)) (ξ : AmbientPacketReference place → ℂ) :
    let logical := RealInstr.run (compiledTargetWord lam C) (fun _ => false)
    let out := targetOutputPacketPlace lam C h place
    let ref (r : AmbientPacketReference out) := ((targetOutputReference lam C h place r).1 ∘
      (targetWorkNumbering lam C h).symm,(targetOutputReference lam C h place r).2)
    ambientPacketState place (encodeRegister v _ π keys (fun b r => (logical b : ℂ) * ξ r)) =
      ambientPacketState out (encodeRegister v _ π (keys ∘ targetOutputSelection lam C h)
        (fun b r => targetGoodTerminalOriginalAmplitude v lam C h π keys ξ b (ref r))) := by
  intro logical out ref
  funext x
  simp only [ambientPacketState,encodeRegister_select (targetOutputSelection lam C h),
    out,targetOutputPacketPlace_basis,targetGoodTerminalOriginalAmplitude,ref]
  congr 1
  rw [targetOutputReference_at lam C h place x]
  congr 1
  funext j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

/-- Number the actual reference coordinates by compiler work packets and
the untouched external reference. Neither part is projected by the
terminal measurements. -/
noncomputable def targetOutputReferenceNumbered {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) :
    AmbientPacketReference (targetOutputPacketPlace lam C h place) ≃
      RegisterBasis v (targetGoodWorkWidth lam C h) × AmbientPacketReference place :=
  (targetOutputReference lam C h place).trans
    ((Equiv.arrowCongr (targetWorkNumbering lam C h) (Equiv.refl _)).prodCongr (Equiv.refl _))

/-- A physical terminal path in the original compact core. The same
selected live addresses define the native read operations and their
decoder's key ordinals, and the original pad remains one joint record. -/
noncomputable def targetGoodTerminalOriginalPlacedDensity {v ambient gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (errors : RegisterKeys v C.outW.length) (pad : Fin (FullWidth lam C) → Report v × Report v)
    (ξ : AmbientPacketReference place → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    let out := targetOutputPacketPlace lam C h place
    Matrix (AmbientPacketReference out) (AmbientPacketReference out) ℂ :=
  let out := targetOutputPacketPlace lam C h place
  let ref := targetOutputReferenceNumbered lam C h place
  let keys := fun i => padComponents (Positions v) (pad i)
  let selected := keys ∘ targetOutputSelection lam C h
  let φ := fun a r => targetGoodTerminalOriginalAmplitude v lam C h π keys ξ a (ref r)
  let word := literalTerminalPaddedReport (reports := reports) out raw
  let reads := targetTerminalEvalRecords (gates := gates) out (targetTerminalPacketOrder C.outW.length) word
  let input := ambientPacketState out (terminalAttackedRegister π errors selected φ)
  let final := reads.foldl sharedEvalCoreStep input
  if targetTerminalReplyOutput π selected (targetTerminalPacketOrder C.outW.length) word = some (List.ofFn b) then
    ∑ a : RegisterBasis v C.outW.length,
      Matrix.vecMulVec (fun r : AmbientPacketReference out => final ((ambientPacketBasis out).symm (a,r)))
        (star fun r : AmbientPacketReference out => final ((ambientPacketBasis out).symm (a,r)))
  else 0

/-- The operator on the genuine physical path is the original full-key
branch in the public chart for the compiler's unmeasured registers. -/
theorem targetGoodTerminalOriginalPlacedDensity_eq {v ambient gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (errors : RegisterKeys v C.outW.length) (pad : Fin (FullWidth lam C) → Report v × Report v)
    (ξ : AmbientPacketReference place → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length)
    (hWidth : 3*7^v ≤ reports) :
    let e := targetOutputReferenceNumbered lam C h place
    targetGoodTerminalOriginalPlacedDensity (gates := gates) (reports := reports)
      lam C h π place errors pad ξ raw b =
    (targetGoodTerminalOriginalDensity v lam C h π errors pad ξ raw b).submatrix e e := by
  intro e
  unfold targetGoodTerminalOriginalPlacedDensity
  dsimp only
  rw [literalTerminalDecodedDensity_eq (gates := gates) _ _ _ _ _ hWidth]
  let keys := fun i => padComponents (Positions v) (pad i)
  let k := keys ∘ targetOutputSelection lam C h
  let φ := targetGoodTerminalOriginalAmplitude v lam C h π keys ξ
  change terminalAttackedDecodedDensity π errors k (fun a r => φ a (e r)) raw b =
    (terminalAttackedDecodedDensity π errors k φ raw b).submatrix e e
  by_cases he : decodeRegisterZ v C.outW.length π k raw = some b
  · ext r s
    simp only [terminalAttackedDecodedDensity,he,if_true,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.submatrix_apply]
    rfl
  · simp only [terminalAttackedDecodedDensity,he,if_false]
    ext r s
    rfl

/-- Any fixed terminal Pauli whose support hits a checked trap has zero
accepted density on the actual original physical readout path. -/
theorem targetGoodTerminalOriginalPlaced_trapZero {v ambient gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (errors : RegisterKeys v C.outW.length) (pad : Fin (FullWidth lam C) → Report v × Report v)
    (ξ : AmbientPacketReference place → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length)
    (hWidth : 3*7^v ≤ reports) (j : Fin C.outW.length)
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (errors j)).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :
    targetGoodTerminalOriginalPlacedDensity (gates := gates) (reports := reports)
      lam C h π place errors pad ξ raw b = 0 := by
  rw [targetGoodTerminalOriginalPlacedDensity_eq _ _ _ _ _ _ _ _ _ _ hWidth]
  have hZero : targetGoodTerminalOriginalDensity v lam C h π errors pad ξ raw b = 0 :=
    terminalAttackedDecodedDensity_trapZero π errors _ _ raw b j hTrap
  rw [hZero]
  ext a c
  rfl

/-- A terminal ciphertext continuation may inspect the complete raw label
and act on every unmeasured physical wire. Basis numbering alone moves it
to the work/reference coordinates used in the compiled good law. -/
theorem targetGoodTerminalOriginalPlaced_refMass {v ambient gates reports : ℕ}
    {B : Type*} [Fintype B]
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (errors : RegisterKeys v C.outW.length) (pad : Fin (FullWidth lam C) → Report v × Report v)
    (ξ : AmbientPacketReference place → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length)
    (hWidth : 3*7^v ≤ reports)
    (K : Matrix B (AmbientPacketReference (targetOutputPacketPlace lam C h place)) ℂ) :
    refMass (targetGoodTerminalOriginalPlacedDensity (gates := gates) (reports := reports)
      lam C h π place errors pad ξ raw b) K =
    refMass (targetGoodTerminalOriginalDensity v lam C h π errors pad ξ raw b)
      (K.submatrix id (targetOutputReferenceNumbered lam C h place).symm) := by
  rw [targetGoodTerminalOriginalPlacedDensity_eq _ _ _ _ _ _ _ _ _ _ hWidth]
  exact (NativeFixedTranscript.refMass_reindex_columns K _ (targetOutputReferenceNumbered lam C h place).symm).symm

/-- The good contribution of the original physical terminal paths is a
single multiple of the compiled output law, for every ciphertext
continuation chosen by the original report and internal history. -/
theorem targetGoodTerminalOriginalPlaced_good_sum {v ambient gates reports : ℕ} {H B : Type*}
    [Fintype H] [Fintype B]
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (π : H → Equiv.Perm (Positions v)) (errors : H → RegisterKeys v C.outW.length)
    (hLow : ∀ j i, (MeasurementBasis.z.flipSupport (errors j i)).card < 3 ^ v)
    (hWidth : 3*7^v ≤ reports)
    (ξ : H → AmbientPacketReference place → ℂ)
    (K : H → RegisterBasis v C.outW.length → Matrix B (AmbientPacketReference (targetOutputPacketPlace lam C h place)) ℂ) :
    ∃ q : ℝ, ∀ b : Qubits C.outW.length,
      let T := Fin (FullWidth lam C) → Report v × Report v
      (∑ j : H, ∑ raw, (Fintype.card T : ℝ)⁻¹ * ∑ pad : T,
        refMass (targetGoodTerminalOriginalPlacedDensity (gates := gates) (reports := reports)
          lam C h (π j) place (errors j) pad (ξ j) raw b) (K j raw)) =
      q * compiledTargetLaw lam C (some (List.ofFn b)) := by
  let e := targetOutputReferenceNumbered lam C h place
  obtain ⟨q,hq⟩ := targetGoodTerminal_originalKeys_good_sum v lam C h π errors hLow ξ
    (fun j raw => (K j raw).submatrix id e.symm)
  refine ⟨q,?_⟩
  intro b
  dsimp only
  rw [← hq b]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro raw _
  apply congrArg
  apply Finset.sum_congr rfl
  intro pad _
  exact targetGoodTerminalOriginalPlaced_refMass lam C h (π j) place (errors j) pad (ξ j) raw b hWidth (K j raw)

end QSampVerif
