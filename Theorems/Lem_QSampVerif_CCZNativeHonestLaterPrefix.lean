import Theorems.Lem_QSampVerif_CCZNativeHonestLaterH
import Theorems.Lem_QSampVerif_CCZNativeHonestDirectZ
import Theorems.Lem_QSampVerif_CCZNativeProtectedReports

set_option autoImplicit false
set_option maxRecDepth 4750
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

private def laterHRoles (g : Fin 3) : Fin 2 ≃ Fin (cczUseReadWord (nativeUseLaterHCut g)).length :=
  finCongr (by fin_cases g <;> rfl)

private def directZRole (z : Fin 2) : Fin (cczUseReadWord (nativeUseZCut z)).length :=
  ⟨0,by fin_cases z <;> decide⟩

/-- The two physical reports from each later mandatory Hadamard. -/
def nativeUseLaterHRaw (g : Fin 3) (raw : UseBankReports v) : BellRecord v :=
  (raw (nativeUseLaterHCut g) (laterHRoles g 0),raw (nativeUseLaterHCut g) (laterHRoles g 1))

/-- The original computational-basis packet reported at a direct Z cut. -/
def nativeUseDirectZRaw (z : Fin 2) (raw : UseBankReports v) : Report v :=
  raw (nativeUseZCut z) (directZRole z)

/-- The honest H command obeys its accepted raw branch equality. -/
theorem honestLaterHCommand_guarded {Ref : Type*} (g : Fin 3) (raw : UseBankReports v)
    (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) → Ref → ℂ)
    (hMemory : ∀ y, memory ((P.laterUseHPlacement node member i g).untouchedBase
      (ambientPacketBasis (P.laterUseHPlacement node member i g).bell y).2) = memory y)
    (label : BellLabel) :
    let s := nativeUseLaterHCut g
    let H := P.laterUseHPlacement node member i g
    let b : BellRecord v := (raw s (laterHRoles g 0),raw s (laterHRoles g 1))
    let priorState : QState ambient := fun y => encodeRegister v _ π keys ψ (ambientPacketBasis H.working y).1 (memory y) *
      encryptedHadamardResource v π first second ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    let nextState : QState ambient := fun y =>
      encodeRegister v _ π (Function.update keys H.site (absorbLogicalFrame π second label.1 label.2))
        (logicalHadamardAt H.site ψ)
        ((ambientPacketBasis (P.useWorkingPlace node member i s.succ) y).1 ∘ nativeUseLaterHNext g) (memory y)
    let coeff := authenticatedHadamardCoeff v π (keys H.site) first second b label
    decodeBell v π (keys H.site) first b = some label →
    ∀ x, P.useActualReports node member split tracks i s x = raw s →
      P.runUseGroup node member split tracks i s priorState x = coeff * nextState x := by
  intro s H b priorState nextState coeff hDecode x hx
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let w := HonestSourceEval.evalReport E (2*(3*7^v)) x
  let r : BellRecord v := (nativeRawPacket w (0 : Fin 2),nativeRawPacket w (1 : Fin 2))
  have hRecord (j : Fin 2) : nativeRawPacket w j = raw s (laterHRoles g j) := by
    have hr := P.useActualReports_eval node member split tracks i s x (laterHRoles g j)
    have hh := congrFun hx (laterHRoles g j)
    have hParsed : nativeRawPacket w j = P.useActualReports node member split tracks i s x (laterHRoles g j) := by
      fin_cases g <;> exact hr
    exact hParsed.trans hh
  have hRaw : r = b := Prod.ext (hRecord 0) (hRecord 1)
  have h := P.laterUseHCommand_honestFactor node member i g split tracks memory π first second keys ψ hMemory x
  dsimp only at h
  change P.runUseGroup node member split tracks i s priorState x =
    (match decodeBell v π (keys H.site) first r with
    | none => 0
    | some label => authenticatedHadamardCoeff v π (keys H.site) first second r label *
        encodeRegister v _ π (Function.update keys H.site (absorbLogicalFrame π second label.1 label.2))
          (logicalHadamardAt H.site ψ)
          ((ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ∘ nativeUseLaterHNext g) (memory x)) at h
  rw [hRaw,hDecode] at h
  exact h

/-- Carry any prior raw prefix through a later honest Hadamard. The fresh
pair is supplied on its original Bell addresses and the retained state
uses the actual next working placement and exact updated pad. -/
theorem honestLaterHPrefix_factor {Ref : Type*} (g : Fin 3) (raw : UseBankReports v)
    (input : QState ambient) (previous : ℂ) (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) → Ref → ℂ)
    (hMemory : ∀ y, memory ((P.laterUseHPlacement node member i g).untouchedBase
      (ambientPacketBasis (P.laterUseHPlacement node member i g).bell y).2) = memory y)
    (label : BellLabel) :
    let s := nativeUseLaterHCut g
    let H := P.laterUseHPlacement node member i g
    let b : BellRecord v := (raw s (laterHRoles g 0),raw s (laterHRoles g 1))
    let priorState : QState ambient := fun y => encodeRegister v _ π keys ψ (ambientPacketBasis H.working y).1 (memory y) *
      encryptedHadamardResource v π first second ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    let nextState : QState ambient := fun y =>
      encodeRegister v _ π (Function.update keys H.site (absorbLogicalFrame π second label.1 label.2))
        (logicalHadamardAt H.site ψ)
        ((ambientPacketBasis (P.useWorkingPlace node member i s.succ) y).1 ∘ nativeUseLaterHNext g) (memory y)
    let coeff := authenticatedHadamardCoeff v π (keys H.site) first second b label
    decodeBell v π (keys H.site) first b = some label →
    P.useProjectedPrefix node member split tracks i raw input s.castSucc =
      P.useHistoryPrefix node member split tracks i raw s.castSucc (previous • priorState) →
    P.useProjectedPrefix node member split tracks i raw input s.succ =
      P.useHistoryPrefix node member split tracks i raw s.succ ((previous*coeff) • nextState) := by
  intro s H b priorState nextState coeff hDecode hPrefix
  exact P.useProjectedPrefix_factor_next node member split tracks i raw s input priorState nextState previous coeff hPrefix
    (P.honestLaterHCommand_guarded node member split tracks i g raw memory π first second keys ψ hMemory label hDecode)

/-- The honest direct Z command obeys its strict raw branch equality. -/
theorem honestDirectZCommand_guarded {Ref : Type*} (z : Fin 2) (raw : UseBankReports v)
    (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseZCut z).succ+1))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseZCut z).succ+1) → Ref → ℂ) (label : Bool) :
    let s := nativeUseZCut z
    let b := raw s (directZRole z)
    let priorState : QState ambient := fun y => encodeRegister v _ π keys ψ
      ((ambientPacketBasis (P.useWorkingPlace node member i s.castSucc) y).1 ∘ finCongr (nativeUseZ_count z)) (memory y)
    let nextState : QState ambient := fun y => encodeRegister v _ π (fun j => keys j.castSucc)
      (logicalReadLast .z label ψ) (ambientPacketBasis (P.useWorkingPlace node member i s.succ) y).1 (memory y)
    let coeff := zBranchScale v (keys (Fin.last _)) b
    decodeRawZ (strictDecZ (Steane.checks v)) π (keys (Fin.last _)) b = some label →
    ∀ x, P.useActualReports node member split tracks i s x = raw s →
      P.runUseGroup node member split tracks i s priorState x = coeff * nextState x := by
  intro s b priorState nextState coeff hDecode x hx
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let r := nativeRawPacket (HonestSourceEval.evalReport E (1*(3*7^v)) x) (0 : Fin 1)
  have hRaw : r = b := by
    have hr := P.useActualReports_eval node member split tracks i s x (directZRole z)
    have hh := congrFun hx (directZRole z)
    have hParsed : r = P.useActualReports node member split tracks i s x (directZRole z) := by
      fin_cases z <;> exact hr
    exact hParsed.trans hh
  have h := P.useDirectZCommand_honestFactor node member split tracks i z memory π keys ψ x
  dsimp only at h
  change P.runUseGroup node member split tracks i s priorState x =
    (match decodeRawZ (strictDecZ (Steane.checks v)) π (keys (Fin.last _)) r with
    | none => 0
    | some label => zBranchScale v (keys (Fin.last _)) r * encodeRegister v _ π (fun j => keys j.castSucc)
        (logicalReadLast .z label ψ) (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 (memory x)) at h
  rw [hRaw,hDecode] at h
  exact h

/-- Carry a fixed prefix through the original computational-basis read
and its exact strict decoding factor. -/
theorem honestDirectZPrefix_factor {Ref : Type*} (z : Fin 2) (raw : UseBankReports v)
    (input : QState ambient) (previous : ℂ) (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseZCut z).succ+1))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseZCut z).succ+1) → Ref → ℂ) (label : Bool) :
    let s := nativeUseZCut z
    let b := raw s (directZRole z)
    let priorState : QState ambient := fun y => encodeRegister v _ π keys ψ
      ((ambientPacketBasis (P.useWorkingPlace node member i s.castSucc) y).1 ∘ finCongr (nativeUseZ_count z)) (memory y)
    let nextState : QState ambient := fun y => encodeRegister v _ π (fun j => keys j.castSucc)
      (logicalReadLast .z label ψ) (ambientPacketBasis (P.useWorkingPlace node member i s.succ) y).1 (memory y)
    let coeff := zBranchScale v (keys (Fin.last _)) b
    decodeRawZ (strictDecZ (Steane.checks v)) π (keys (Fin.last _)) b = some label →
    P.useProjectedPrefix node member split tracks i raw input s.castSucc =
      P.useHistoryPrefix node member split tracks i raw s.castSucc (previous • priorState) →
    P.useProjectedPrefix node member split tracks i raw input s.succ =
      P.useHistoryPrefix node member split tracks i raw s.succ ((previous*coeff) • nextState) := by
  intro s b priorState nextState coeff hDecode hPrefix
  exact P.useProjectedPrefix_factor_next node member split tracks i raw s input priorState nextState previous coeff hPrefix
    (P.honestDirectZCommand_guarded node member split tracks i z raw memory π keys ψ label hDecode)

/-- The verifier's single-axis frame update changes the logical working
description without changing the current physical branch. The exact
physical phase multiplies the accumulated branch coefficient. -/
theorem honestUsePrefix_virtualFrame {Ref : Type*} (s : Fin 11) (raw : UseBankReports v)
    (input : QState ambient) (previous : ℂ) (memory : Qubits ambient → Ref) (extra : QState ambient)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (nativeUseWorkingCount s))
    (ψ : Qubits (nativeUseWorkingCount s) → Ref → ℂ) (site : Fin (nativeUseWorkingCount s))
    (x z : Bool) (hAxis : (x && z) = false) :
    let K := Function.update keys site (absorbLogicalFrame π (keys site) x z)
    let phase := PauliBinary.sign ((keys site).z ⬝ᵥ logicalPhysicalMask π x)
    let work (y : Qubits ambient) := (ambientPacketBasis (P.useWorkingPlace node member i s) y).1
    let priorState : QState ambient := fun y => encodeRegister v _ π keys ψ (work y) (memory y) * extra y
    let nextState : QState ambient := fun y => encodeRegister v _ π K (logicalFrameAt site x z ψ) (work y) (memory y) * extra y
    P.useProjectedPrefix node member split tracks i raw input s =
      P.useHistoryPrefix node member split tracks i raw s (previous • priorState) →
    P.useProjectedPrefix node member split tracks i raw input s =
      P.useHistoryPrefix node member split tracks i raw s ((previous*phase) • nextState) := by
  intro K phase work priorState nextState hPrefix
  rw [hPrefix]
  apply congrArg (P.useHistoryPrefix node member split tracks i raw s)
  funext y
  change previous * (encodeRegister v _ π keys ψ (work y) (memory y) * extra y) =
    (previous*phase) * (encodeRegister v _ π K (logicalFrameAt site x z ψ) (work y) (memory y) * extra y)
  rw [encodeRegister_frameUpdate π keys site x z hAxis ψ]
  change previous * (phase * encodeRegister v _ π K (logicalFrameAt site x z ψ) (work y) (memory y) * extra y) = _
  simp only [mul_assoc]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
