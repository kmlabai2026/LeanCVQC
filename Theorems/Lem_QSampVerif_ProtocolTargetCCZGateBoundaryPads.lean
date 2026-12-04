import Theorems.Lem_QSampVerif_ProtocolTargetCCZGateRegisterChart
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLocalPadTransport
import Theorems.Lem_QSampVerif_CCZPacketBankLayout

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical Matrix Kronecker

private theorem unit_identity_entry (x y : Unit) : (1 : Matrix Unit Unit ℂ) x y = 1 := by
  cases x; cases y
  rw [Matrix.one_apply,if_pos rfl]

/-- The split of a full live register uses the same pad on each original
chosen and untouched packet. -/
theorem targetPacketBankPadMatrix_focus {v m n : ℕ} (operand : Fin m ↪ Fin n) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v n) :
    let focus := selectedRegister operand (Report v)
    (packetBankPadMatrix π keys).submatrix focus.symm focus.symm =
      packetBankPadMatrix π (keys ∘ operand) ⊗ₖ packetBankPadMatrix π (fun j : OutsideSelection operand => keys j.val) := by
  intro focus
  let e := selectedBankSplit operand
  let sum := (Equiv.sumArrowEquivProdArrow (Fin m) (OutsideSelection operand) (Report v)).symm
  have h := packetBankPadMatrix_relabel e π keys
  have ht := packetBankPadMatrix_tensor π (keys ∘ e)
  rw [← h] at ht
  change ((packetBankPadMatrix π keys).submatrix (fun a : (Fin m ⊕ OutsideSelection operand) → Report v => a ∘ e.symm)
    (fun a : (Fin m ⊕ OutsideSelection operand) → Report v => a ∘ e.symm)).submatrix sum sum = _ at ht
  rw [Matrix.submatrix_submatrix] at ht
  exact ht

/-- At the last original CCZ read, join the selected survivors with all
unchanged data pads, retaining the lower and unopened resource pads. -/
theorem targetCCZSelectedRegisterOutput_pad {v n : ℕ} {R : Type*} (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (live : Fin 3 → Report v × Report v) (retired : UseDiscardedPads (Report v × Report v))
    (inactive : TargetCCZInactivePads v) (outside : OutsideSelection operand → Pad (Positions v))
    (T : Matrix R R ℂ) :
    let chart := targetCCZSelectedRegisterOutput v operand split tracks R
    let keys := (selectedRegister operand (Pad (Positions v))).symm (padComponents _ ∘ live,outside)
    let low := packetBankPadMatrix π (fun j : Fin 6 => let i := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm j
      padComponents _ (retired i.1 i.2))
    let inactiveMatrix : Matrix (Fin 3 → GadgetMemberEndpoint 2 → Report v) (Fin 3 → GadgetMemberEndpoint 2 → Report v) ℂ :=
      (packetBankPadMatrix π (fun u : Fin 3 × GadgetMemberEndpoint 2 => padComponents _ (inactive u.1 u.2))).submatrix
        (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
    let external := inactiveMatrix ⊗ₖ (packetBankPadMatrix π outside ⊗ₖ T)
    (targetCCZLocalFinalPad split tracks π live retired external).submatrix chart.symm chart.symm =
      packetBankPadMatrix π keys ⊗ₖ ((low ⊗ₖ inactiveMatrix) ⊗ₖ T) := by
  intro chart keys low inactiveMatrix external
  let focus := selectedRegister operand (Report v)
  have hLive (a b : RegisterBasis v n) :
      packetBankPadMatrix π keys a b = packetBankPadMatrix π (padComponents _ ∘ live) (focus a).1 (focus b).1 *
        packetBankPadMatrix π outside (focus a).2 (focus b).2 := by
    have h := congrArg (fun M => M (focus a) (focus b)) (targetPacketBankPadMatrix_focus operand π keys)
    have hs : keys ∘ operand = padComponents _ ∘ live := funext fun j => selectedRegister_symm_used _ _ _ j
    have hq : (fun j : OutsideSelection operand => keys j.val) = outside := funext fun j => selectedRegister_symm_unused _ _ _ j
    rw [hs,hq] at h
    simpa only [Matrix.submatrix_apply,focus,Equiv.symm_apply_apply,Matrix.kroneckerMap_apply] using h
  ext a b
  have ha := targetCCZSelectedRegisterOutput_at v operand split tracks (chart.symm a)
  have hb := targetCCZSelectedRegisterOutput_at v operand split tracks (chart.symm b)
  change focus (chart (chart.symm a)).1 = _ ∧ _ at ha
  change focus (chart (chart.symm b)).1 = _ ∧ _ at hb
  rw [chart.apply_symm_apply] at ha hb
  rcases ha with ⟨ha,ha'⟩
  rcases hb with ⟨hb,hb'⟩
  let sa := chart.symm a
  let sb := chart.symm b
  change packetBankPadMatrix π (padComponents _ ∘ live) sa.1 sb.1 *
    ((1 : Matrix Unit Unit ℂ) sa.2.1 sb.2.1 * (low sa.2.2.1 sb.2.2.1 *
      (inactiveMatrix sa.2.2.2.1 sb.2.2.2.1 * (packetBankPadMatrix π outside sa.2.2.2.2.1 sb.2.2.2.2.1 *
        T sa.2.2.2.2.2 sb.2.2.2.2.2)))) =
    packetBankPadMatrix π keys a.1 b.1 * ((low a.2.1.1 b.2.1.1 * inactiveMatrix a.2.1.2 b.2.1.2) * T a.2.2 b.2.2)
  have hUnit : (1 : Matrix Unit Unit ℂ) sa.2.1 sb.2.1 = 1 := unit_identity_entry _ _
  rw [hUnit,one_mul,hLive]
  rw [show sa.1 = (focus a.1).1 from (congrArg Prod.fst ha).symm,
    show sb.1 = (focus b.1).1 from (congrArg Prod.fst hb).symm]
  have hLowA : sa.2.2.1 = a.2.1.1 := (congrArg (fun p => p.1.1) ha').symm
  have hLowB : sb.2.2.1 = b.2.1.1 := (congrArg (fun p => p.1.1) hb').symm
  have hInactiveA : sa.2.2.2.1 = a.2.1.2 := (congrArg (fun p => p.1.2) ha').symm
  have hInactiveB : sb.2.2.2.1 = b.2.1.2 := (congrArg (fun p => p.1.2) hb').symm
  have hRefA : sa.2.2.2.2.2 = a.2.2 := (congrArg Prod.snd ha').symm
  have hRefB : sb.2.2.2.2.2 = b.2.2 := (congrArg Prod.snd hb').symm
  have hOutsideA : sa.2.2.2.2.1 = (focus a.1).2 := (congrArg Prod.snd ha).symm
  have hOutsideB : sb.2.2.2.2.1 = (focus b.1).2 := (congrArg Prod.snd hb).symm
  rw [hLowA,hLowB,hInactiveA,hInactiveB,hRefA,hRefB,hOutsideA,hOutsideB]
  ring

end QSampVerif
