import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRawTape
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyAverage

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- Extend the original terminal key book to the time-indexed graph pad interface. -/
noncomputable def mbqcOriginalRosterEndKeys {plans : List MBQCCopyPlan}
    (ed : ℕ) (atEnd : MBQCOriginalRosterKeys plans ed) (j : ℕ) : MBQCOriginalRosterKeys plans j :=
  if h : ed = j then h ▸ atEnd else fun _ _ => (0,0)

/-- The complete mixed preparation graph keeps a single common
ciphertext matrix on the full original roster. Averaging the actual
initial pad and fresh-mask ensemble exposes its exact terminal keys
and public angle tape for every complete original raw prover history. -/
theorem nativeMBQCOriginalRosterUniform_average_atEnd {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (default : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (k h ed : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans) (hend : k+h = ed) (aux : Matrix S S ℂ)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) (ψ : MBQCOriginalRosterBasis plans S k → ℂ)
    (read : MBQCOriginalRosterKeys plans ed →
      MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).Angle) k h → Den n →ₗ[ℂ] Y) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let T := MBQCOriginalRosterKeys plans k × MBQCOriginalCopyChoices (fun j => (D j).Mask) k h
    let F := MBQCOriginalRosterKeys plans ed × MBQCOriginalCopyChoices (fun j => (D j).Angle) k h
    let e := mbqcOriginalRosterFixedRawKeyTape D raw ed k h hend
    let select j := (D j).select
    let accept j := (D j).accept
    (Fintype.card T : ℂ)⁻¹ • (∑ t : T,
      let y := e t
      let angle := mbqcOriginalRosterAngles D default k h y.2.1
      let msg j := (D j).message (angle j)
      read y.1 y.2.1 (nativePacketPhysicalSuffix m step msg raw select accept k h y.2.2
        (amplitudeDensity (G *ᵥ (mbqcOriginalRosterPadBank t.1 aux *ᵥ ψ))))) =
    (Fintype.card F : ℂ)⁻¹ • (∑ f : F,
      let angle := mbqcOriginalRosterAngles D default k h f.2
      let cipher j (K : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S j) ℂ)
          (_ : MBQCOriginalRosterBasis plans S j → ℂ) := (D j).cipher (raw j) (angle j) K
      let finish := mbqcOriginalRosterEndKeys ed f.1
      let seed j (u : MBQCOriginalRosterBasis plans S j → ℂ) := mbqcOriginalRosterPadBank (finish j) aux *ᵥ u
      read f.1 f.2 (nativeFourFramedSuffix m accept cipher (fun j => (D j).clear) seed k h G ψ)) := by
  intro D m T F e select accept
  let B := FutureUseMasks m k h
  let E : T ≃ F × B := e.trans (Equiv.prodAssoc _ _ _).symm
  let run (angles : MBQCOriginalCopyChoices (fun j => (D j).Angle) k h) (b : B) :=
    let angle := mbqcOriginalRosterAngles D default k h angles
    let msg j := (D j).message (angle j)
    nativePacketPhysicalSuffix m step msg raw select accept k h b
  let f (x : T) := let y := e x
    read y.1 y.2.1 (run y.2.1 y.2.2 (amplitudeDensity (G *ᵥ (mbqcOriginalRosterPadBank x.1 aux *ᵥ ψ))))
  let g (a : F) (b : B) :=
    let angle := mbqcOriginalRosterAngles D default k h a.2
    let keys := mbqcOriginalRosterDeferredKeys D raw angle (mbqcOriginalRosterEndKeys ed a.1) k h b
    read a.1 a.2 (run a.2 b (amplitudeDensity (G *ᵥ (mbqcOriginalRosterPadBank keys aux *ᵥ ψ))))
  have hTerm (a : F) (b : B) : f (E.symm (a,b)) = g a b := by
    have ht : e (E.symm (a,b)) = (a.1,a.2,b) := by
      change e (e.symm (a.1,a.2,b)) = (a.1,a.2,b)
      exact e.apply_symm_apply _
    have he : (E.symm (a,b)).1 = mbqcOriginalRosterDeferredKeys D raw
        (mbqcOriginalRosterAngles D default k h a.2) (mbqcOriginalRosterEndKeys ed a.1) k h b := by
      have hInv := mbqcOriginalRosterFixedRawKeyTape_inverse D raw ed k h hend default (mbqcOriginalRosterEndKeys ed a.1) a.2 b
      change (e.symm (mbqcOriginalRosterEndKeys ed a.1 ed,a.2,b)).1 = _ at hInv
      rw [show mbqcOriginalRosterEndKeys ed a.1 ed = a.1 by simp [mbqcOriginalRosterEndKeys]] at hInv
      exact hInv
    simp only [f,g,ht,he]
  change (Fintype.card T : ℂ)⁻¹ • (∑ x : T, f x) = _
  rw [nativeMBQCUniform_reindex_split E f g hTerm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let angle := mbqcOriginalRosterAngles D default k h a.2
  have hSuffix := nativeMBQCOriginalRosterSuffix_density plans cap mode step raw angle (mbqcOriginalRosterEndKeys ed a.1) aux k h hk G ψ
  simp only [g,← map_sum,← map_smul]
  exact congrArg (read a.1 a.2) hSuffix

/-- The same uniform preparation average at the endpoint of its given graph interval. -/
theorem nativeMBQCOriginalRosterUniform_average {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (default : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans) (aux : Matrix S S ℂ)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) (ψ : MBQCOriginalRosterBasis plans S k → ℂ)
    (read : MBQCOriginalRosterKeys plans (k+h) →
      MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).Angle) k h → Den n →ₗ[ℂ] Y) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let T := MBQCOriginalRosterKeys plans k × MBQCOriginalCopyChoices (fun j => (D j).Mask) k h
    let F := MBQCOriginalRosterKeys plans (k+h) × MBQCOriginalCopyChoices (fun j => (D j).Angle) k h
    let e := mbqcOriginalRosterFixedRawKeyTape D raw (k+h) k h rfl
    let select j := (D j).select
    let accept j := (D j).accept
    (Fintype.card T : ℂ)⁻¹ • (∑ t : T,
      let y := e t
      let angle := mbqcOriginalRosterAngles D default k h y.2.1
      let msg j := (D j).message (angle j)
      read y.1 y.2.1 (nativePacketPhysicalSuffix m step msg raw select accept k h y.2.2
        (amplitudeDensity (G *ᵥ (mbqcOriginalRosterPadBank t.1 aux *ᵥ ψ))))) =
    (Fintype.card F : ℂ)⁻¹ • (∑ f : F,
      let angle := mbqcOriginalRosterAngles D default k h f.2
      let cipher j (K : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S j) ℂ)
          (_ : MBQCOriginalRosterBasis plans S j → ℂ) := (D j).cipher (raw j) (angle j) K
      let finish := mbqcOriginalRosterEndKeys (k+h) f.1
      let seed j (u : MBQCOriginalRosterBasis plans S j → ℂ) := mbqcOriginalRosterPadBank (finish j) aux *ᵥ u
      read f.1 f.2 (nativeFourFramedSuffix m accept cipher (fun j => (D j).clear) seed k h G ψ)) :=
  nativeMBQCOriginalRosterUniform_average_atEnd plans cap mode step raw default k h (k+h) hk rfl aux G ψ read

end QSampVerif
