import Theorems.Lem_QSampVerif_NativeFourOriginalRosterFocusedColumns
import Theorems.Lem_QSampVerif_NativeFourOriginalFixedRawPath

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9700
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d

variable {jobs d k ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}

/-- The literal response affects only the active job's word chart.
The outer operator still acts on the entire joint physical state. -/
noncomputable def fourOriginalRosterRawResidual
    (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length)
    {S : Type*} [Fintype S] [DecidableEq S]
    (step : RoundStep ambient) (msg : Str) (raw : Qubits step.outW.length)
    (select : Qubits step.outW.length → Word (3*width (fourOriginalRosterJob h)))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (q : Key (3*width (fourOriginalRosterJob h))) : Matrix (Qubits ambient) (FourOriginalRosterWords d width (k+1) × S) ℂ :=
  let j := fourOriginalRosterJob h
  let E := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusBefore width h)
  let A := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusAfter width h)
  (fourOriginalFixedRawResidual (pattern j) (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select)
    (k%(Order d).length) (G.submatrix id E.symm) (F.active h) q).submatrix id A

/-- The joint ciphertext response depends on the physical fault
support, with no dependence on the private clear reply. -/
theorem fourOriginalRosterRawResidual_eq_of_bad {V' : ∀ j, AddSubgroup (Word (width j))} {s' : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s k) (F' : FourOriginalRosterClear d width pattern V' s' k)
    (h : k < jobs*(Order d).length) {S : Type*} [Fintype S] [DecidableEq S]
    (step : RoundStep ambient) (msg : Str) (raw : Qubits step.outW.length)
    (select : Qubits step.outW.length → Word (3*width (fourOriginalRosterJob h)))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (q : Key (3*width (fourOriginalRosterJob h))) (hBad : ∀ i, (F i).bad = (F' i).bad) :
    fourOriginalRosterRawResidual F h step msg raw select G q = fourOriginalRosterRawResidual F' h step msg raw select G q := by
  let j := fourOriginalRosterJob h
  let E := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusBefore width h)
  let A := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusAfter width h)
  have hClear := FourOriginalRosterClear.bad_cast_eq (d := d) (fourOriginalRosterProgress_current h) (F j) (F' j) (hBad j)
  exact congrArg (fun T => T.submatrix id A) (fourOriginalFixedRawResidual_eq_of_bad (pattern j)
    (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select) (k%(Order d).length)
    (G.submatrix id E.symm) (F.active h) (F'.active h) q hClear)

/-- The global mixed-width cut spends exactly the incoming joint
reference over all native replies and Pauli labels. -/
theorem fourOriginalRosterRawResidual_reference
    (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length)
    {S : Type*} [Fintype S] [DecidableEq S] (Ω : Matrix S S ℂ)
    (step : RoundStep ambient) (msg : Str) (select : Qubits step.outW.length → Word (3*width (fourOriginalRosterJob h)))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : Key (3*width (fourOriginalRosterJob h)),
      refMass (liveReference (FourOriginalRosterWords d width (k+1)) Ω)
        (fourOriginalRosterRawResidual F h step msg raw select G q)) =
    refMass (liveReference (FourOriginalRosterWords d width k) Ω) G := by
  let j := fourOriginalRosterJob h
  let r := k%(Order d).length
  let Ref := FourOriginalRosterOtherWords width h
  let E := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusBefore width h)
  let A := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusAfter width h)
  let K := G.submatrix id E.symm
  let μ := liveReference Ref Ω
  let L (raw : Qubits step.outW.length) (q : Key (3*width j)) :=
    fourOriginalFixedRawResidual (pattern j) (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select) r K (F.active h) q
  have hMass (raw : Qubits step.outW.length) (q : Key (3*width j)) :
    refMass (liveReference (FourOriginalRosterWords d width (k+1)) Ω)
      (fourOriginalRosterRawResidual F h step msg raw select G q) =
        refMass (liveReference (FourOriginalTreeWords d (width j) (r+1)) μ) (L raw q) := by
    let T := L raw q
    have href := liveReference_reindex (fourOriginalRosterFocusAfter width h) Ω (T.submatrix id A)
    change refMass (liveReference (FourOriginalTreeWords d (width j) (r+1)) μ) ((T.submatrix id A).submatrix id A.symm) = _ at href
    have hReindex : (T.submatrix id A).submatrix id A.symm = T := by
      ext u v
      simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
    rw [hReindex] at href
    exact href.symm
  simp only [hMass]
  exact (fourOriginalFixedRawResidual_reference (pattern j) step msg select r (fourOriginalRosterNodeRange h)
    (F.active h) K μ).trans (liveReference_reindex (fourOriginalRosterFocusBefore width h) Ω G)

/-- One measured key can be averaged on the actual mixed-width Four
roster cut. This leaves the other jobs' complete live words and the
shared reference on the same observed raw branch. -/
theorem nativeFourOriginalRosterRawCut_eq
    (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length)
    (hs : s (fourOriginalRosterJob h) ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : RoundStep ambient) (msg : Str) (raw : Qubits step.outW.length)
    (select : Qubits step.outW.length → Word (3*width (fourOriginalRosterJob h)))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (live : FourOriginalRosterKeys d width (k+1)) :
    let j := fourOriginalRosterJob h
    let enter := fourOriginalRosterKeyAtCut width pattern h
    (Fintype.card (Key (3*width j)) : ℂ)⁻¹ • (∑ pad : Key (3*width j),
      if supportedCSSReport (V j) (trapBlock (select raw+pad.1)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ F.padded (enter.symm (live,pad)) aux)) else 0) =
    ∑ q : Key (3*width j), ∑ y : Word (3*width j), if supportedCSSReport (V j) (trapBlock y) then
      amplitudeDensity (fourOriginalRosterRawResidual F h step msg raw select G q *ᵥ (F.advance h q y).padded live aux)
      else 0 := by
  intro j enter
  let r := k%(Order d).length
  let E := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusBefore width h)
  let A := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusAfter width h)
  let book := FourOriginalTreeKeys d (width j)
  let localLive := cast (congrArg book (fourOriginalRosterProgress_next h)) (live j)
  let localCut := fourOriginalKeyAtCut (pattern j) r (fourOriginalRosterNodeRange h)
  let key (pad : Key (3*width j)) := enter.symm (live,pad)
  let localAux := F.spectator h (key 0) aux
  let localG := G.submatrix id E.symm
  have hCut (pad : Key (3*width j)) : enter (key pad) = (live,pad) := enter.apply_symm_apply _
  have hOtherKey (pad : Key (3*width j)) (i : {i : Fin jobs // i ≠ j}) : key pad i.val = key 0 i.val := by
    let he := Equiv.cast (congrArg (FourOriginalTreeKeys d (width i.val))
      (fourOriginalRosterProgress_away h i.val i.property).symm)
    have hAt (b : Key (3*width j)) : live i.val = he (key b i.val) := by
      have h := fourOriginalRosterKeyAtCut_away width pattern h (key b) i.val i.property
      change (enter (key b)).1 i.val = he (key b i.val) at h
      rw [hCut b] at h
      exact h
    exact he.injective ((hAt pad).symm.trans (hAt 0))
  have hAux (pad : Key (3*width j)) : F.spectator h (key pad) aux = localAux := by
    funext x
    unfold localAux FourOriginalRosterClear.spectator
    apply congrArg (· * aux x.2)
    exact Finset.prod_congr rfl fun i _ => congrArg (fun p =>
      (F i.val).padded p (fun _ : Unit => 1) (x.1 i,())) (hOtherKey pad i)
  have hLocalKey (pad : Key (3*width j)) :
      cast (congrArg book (fourOriginalRosterProgress_current h)) (key pad j) = localCut.symm (localLive,pad) := by
    have hEq := fourOriginalRosterKeyAtCut_active width pattern h (key pad)
    change cast (congrArg book (fourOriginalRosterProgress_next h)) ((enter (key pad)).1 j) =
      (localCut (cast (congrArg book (fourOriginalRosterProgress_current h)) (key pad j))).1 ∧
      (enter (key pad)).2 = (localCut (cast (congrArg book (fourOriginalRosterProgress_current h)) (key pad j))).2 at hEq
    rw [hCut pad] at hEq
    exact localCut.eq_symm_apply.mpr (Prod.ext hEq.1.symm hEq.2.symm)
  have hInput (pad : Key (3*width j)) : G *ᵥ F.padded (key pad) aux =
      localG *ᵥ (F.active h).padded (localCut.symm (localLive,pad)) localAux := by
    have hp : F.padded (key pad) aux = ((F.active h).padded (localCut.symm (localLive,pad)) localAux) ∘ E := by
      funext x
      have he := F.padded_focus_before h (key pad) aux x
      change F.padded (key pad) aux x = (F.active h).padded
        (cast (congrArg book (fourOriginalRosterProgress_current h)) (key pad j)) (F.spectator h (key pad) aux) (E x) at he
      rw [hLocalKey pad,hAux pad] at he
      exact he
    rw [hp]
    exact (Matrix.submatrix_mulVec_equiv G ((F.active h).padded (localCut.symm (localLive,pad)) localAux) id E.symm).symm
  have hOutput (q : Key (3*width j)) (y : Word (3*width j)) :
      fourOriginalRosterRawResidual F h step msg raw select G q *ᵥ (F.advance h q y).padded live aux =
      fourOriginalFixedRawResidual (pattern j) (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select) r
        localG (F.active h) q *ᵥ (fourOriginalClearAdvance (pattern j) (V j) (s j) r (F.active h) q y).padded localLive localAux := by
    let Z := fourOriginalClearAdvance (pattern j) (V j) (s j) r (F.active h) q y
    have hp : (F.advance h q y).padded live aux = (Z.padded localLive localAux) ∘ A := by
      funext x
      have he := F.padded_focus_after h q y (key 0) aux x
      change (F.advance h q y).padded (enter (key 0)).1 aux x =
        Z.padded (cast (congrArg book (fourOriginalRosterProgress_next h)) ((enter (key 0)).1 j)) localAux (A x) at he
      rw [hCut 0] at he
      exact he
    rw [hp, fourOriginalRosterRawResidual, Matrix.submatrix_mulVec_equiv,
      Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, Function.comp_id]
  have hInput' (pad : Key (3*width j)) : G *ᵥ F.padded (enter.symm (live,pad)) aux =
      localG *ᵥ (F.active h).padded (localCut.symm (localLive,pad)) localAux := hInput pad
  simp only [hInput', hOutput]
  exact nativeFourOriginalFixedRawCut_eq (pattern j) (V j) (s j) hs localAux (fun _ => step) (fun _ => msg)
    (fun _ => raw) (fun _ => select) r (fourOriginalRosterNodeRange h) (F.active h) localG localLive

end QSampVerif.Distillation
