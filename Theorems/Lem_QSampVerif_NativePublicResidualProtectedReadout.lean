import Theorems.Lem_QSampVerif_NativePublicResidualBlockJoin
import Theorems.Lem_QSampVerif_NativeProtectedHistory
import Theorems.Lem_QSampVerif_NativeMarkedFamilySecondReport

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket HonestSourceEval
open scoped Matrix Classical

/-- A native readout with an immutable classical history has exactly the
same probability when the history is projected at the input to the
readout. The circuit can use those bits as controls. -/
theorem nativeWordReadout_historyFiber_sum {m : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (body : Layered m) (answer : Fin m) (read : Qubits m → H)
    (hRead : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x) (ψ : QState m) :
    nativeWordReadout body answer (Matrix.vecMulVec ψ (star ψ)) =
      ∑ h : H, nativeWordReadout body answer
        (Matrix.vecMulVec (markedHistoryFiber read h ψ) (star (markedHistoryFiber read h ψ))) := by
  simp only [nativeWordReadout_dyad]
  simp_rw [← runLayered_historyFiber read _ body hRead ψ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (read x)]
  · simp only [markedHistoryFiber,if_true]
  · intro h _ hn
    simp only [markedHistoryFiber,if_neg (Ne.symm hn),norm_zero,zero_pow (by decide : 2 ≠ 0),ite_self]
  · simp

private noncomputable def sourceReadoutRestoreLabel {n : ℕ} (v : Qubits 9) :
    QState (regularTagWidth n) →ₗ[ℂ] QState (regularTagWidth n) where
  toFun ψ x := if x ∘ (retainedLabelLayout n).report = v then
    ψ (Steane.replaceBits (retainedLabelLayout n).report x (fun _ => false)) else 0
  map_add' f g := by
    funext x
    by_cases hx : x ∘ (retainedLabelLayout n).report = v <;> simp only [hx,if_true,if_false,Pi.add_apply,add_zero]
  map_smul' c f := by
    funext x
    by_cases hx : x ∘ (retainedLabelLayout n).report = v <;>
      simp only [hx,if_true,if_false,Pi.smul_apply,smul_zero,RingHom.id_apply]

private theorem sourceReadoutRestoreLabel_reset {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    sourceReadoutRestoreLabel v (resetMarkedReport v ψ) =
      markedHistoryFiber (fun x => x ∘ (retainedLabelLayout n).report) v ψ := by
  funext x
  let e := (retainedLabelLayout n).report
  let y := Steane.replaceBits e x (fun _ => false)
  change (if x ∘ e = v then resetMarkedReport v ψ y else 0) = if x ∘ e = v then ψ x else 0
  by_cases hx : x ∘ e = v
  · rw [if_pos hx,if_pos hx]
    have hZero : y ∘ e = (fun _ => false) := funext (fun i => Steane.replaceBits_inside e x (fun _ : Fin 9 => false) i)
    rw [show resetMarkedReport v ψ y = reportSlice (retainedLabelLayout n) v ψ y from if_pos hZero]
    have hSet : Steane.replaceBits e y v = x := by
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        exact (Steane.replaceBits_inside e y v j).trans (congrFun hx j).symm
      · exact (Steane.replaceBits_outside e y v i hi).trans (Steane.replaceBits_outside e x _ i hi)
    simp only [reportSlice,e,hSet]
  · rw [if_neg hx,if_neg hx]


private noncomputable def fixedPacketKetLinear {n p : ℕ} (tape : Qubits p) : QState n →ₗ[ℂ] QState (n+p) where
  toFun ψ := withPacket ψ tape
  map_add' f g := by
    funext x
    by_cases hx : x ∘ packetWire n p = tape <;> simp only [withPacket,hx,if_true,if_false,Pi.add_apply,add_zero]
  map_smul' c f := by
    funext x
    by_cases hx : x ∘ packetWire n p = tape <;>
      simp only [withPacket,hx,if_true,if_false,Pi.smul_apply,smul_zero,RingHom.id_apply]

private noncomputable def publicRecordKetLinear {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (raw : Qubits first.outW.length) :
    QState (regularTagWidth n) →ₗ[ℂ] QState ((nativePublicRetainedBase first prep).dataSize K C) :=
  let T := nativePublicRetainedBase first prep
  let tape := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  (fixedPacketKetLinear tape).comp (fixedPacketKetLinear (placedFirstReplyEquiv first.outW (regularTagInputWire n) raw))

/-- A retained chart wire in the complete two-round public CPA test. -/
def protectedSourceChartWire {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (j : Fin (regularTagWidth n)) : Fin ((nativePublicRetainedBase first prep).dataSize K C) :=
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  coreWire (m+r) p (coreWire m r j)

private theorem fixedPacket_historyFiber {m p : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (ψ : QState m) (tape : Qubits p) :
    markedHistoryFiber (fun x : Qubits (m+p) => read (x ∘ coreWire m p)) h (withPacket ψ tape) =
      withPacket (markedHistoryFiber read h ψ) tape := by
  funext x
  by_cases hTape : x ∘ packetWire m p = tape <;>
    simp only [markedHistoryFiber,withPacket,hTape,if_true,if_false,ite_self]

theorem publicRecordKet_labelFiber {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (a : Qubits first.outW.length) (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    let localRead (x : Qubits (regularTagWidth n)) := x ∘ (retainedLabelLayout n).report
    let read (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) :=
      localRead (x ∘ protectedSourceChartWire first prep K C)
    markedHistoryFiber read v (publicResidualRecordKet first prep K C ek ct a ψ) =
      publicResidualRecordKet first prep K C ek ct a (markedHistoryFiber localRead v ψ) := by
  intro localRead read
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  let raw : Qubits r := placedFirstReplyEquiv first.outW (regularTagInputWire n) a
  let T := nativePublicRetainedBase first prep
  let tape : Qubits p := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  let intermediate (x : Qubits (m+r)) := localRead (x ∘ coreWire m r)
  have hOuter := fixedPacket_historyFiber intermediate v (withPacket ψ raw) tape
  have hInner := fixedPacket_historyFiber localRead v ψ raw
  exact hOuter.trans (congrArg (fun (φ : QState (m+r)) => withPacket φ tape) hInner)

private noncomputable def protectedSourceAttach {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (r : NativeSourcePublicRecord) : (RetainedBasis n → ℂ) →ₗ[ℂ]
      QState ((nativePublicRetainedBase first prep).dataSize K C) :=
  let chart : (RetainedBasis n → ℂ) →ₗ[ℂ] QState (regularTagWidth n) :=
    ⟨⟨fun v => v ∘ retainedLayoutBasis n, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let a : Qubits first.outW.length := fun i => r.2.1.getD i.val false
  (publicRecordKetLinear first prep K C (packetEvaluationKey r.1) (packetCiphertext r.1) a).comp
    ((sourceReadoutRestoreLabel r.2.2).comp chart)

/-- The record-conditioned effect of a native suffix. To replay a selected
branch, its measured label is restored and its original public packet
and raw reply are installed in the same input registers. -/
noncomputable def publicResidualProtectedFinish {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (r : NativeSourcePublicRecord) :
    Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ :=
  let M := (protectedSourceAttach first prep K C r).toMatrix'
  let extend : Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ]
      Matrix (Qubits ((nativePublicRetainedBase first prep).dataSize K C))
        (Qubits ((nativePublicRetainedBase first prep).dataSize K C)) ℂ :=
    { toFun := fun ρ => M * ρ * Mᴴ
      map_add' := by intro ρ σ; simp only [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intro c ρ; simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul] }
  (nativeWordReadout body answer).comp extend

theorem publicResidualProtectedFinish_branch {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (ek ct : Str) (a : Qubits first.outW.length) (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    let localRead := fun x : Qubits (regularTagWidth n) => x ∘ (retainedLabelLayout n).report
    let projected := publicResidualRecordKet first prep K C ek ct a (markedHistoryFiber localRead v ψ)
    publicResidualProtectedFinish first prep K C body answer (tup [ek,ct],List.ofFn a,v)
      (markedAnswerRead v (Matrix.vecMulVec ψ (star ψ))) =
    nativeWordReadout body answer (Matrix.vecMulVec projected (star projected)) := by
  intro localRead projected
  let e := retainedLayoutBasis n
  let reset : RetainedBasis n → ℂ := resetMarkedReport v ψ ∘ e.symm
  have hBlock : markedAnswerRead v (Matrix.vecMulVec ψ (star ψ)) = Matrix.vecMulVec reset (star reset) := by
    have hReset := markedReportReset_dyad v ψ ψ
    dsimp only at hReset
    ext x y
    have hxy := congrFun (congrFun hReset (e.symm x)) (e.symm y)
    simpa only [e,reset,Function.comp_apply,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,Equiv.apply_symm_apply] using hxy
  have hA : protectedSourceAttach first prep K C (tup [ek,ct],List.ofFn a,v) reset = projected := by
    have ha : (fun i : Fin first.outW.length => (List.ofFn a).getD i.val false) = a := by
      funext i
      rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt]
      rfl
    have hPre : reset ∘ e = resetMarkedReport v ψ := by
      funext y
      simp only [reset,Function.comp_apply,Equiv.symm_apply_apply]
    change publicRecordKetLinear first prep K C (packetEvaluationKey (tup [ek,ct])) (packetCiphertext (tup [ek,ct]))
      (fun i => (List.ofFn a).getD i.val false) (sourceReadoutRestoreLabel v (reset ∘ e)) = projected
    rw [packetEvaluationKey_tup,packetCiphertext_tup,ha,hPre,sourceReadoutRestoreLabel_reset]
    rfl
  let M := (protectedSourceAttach first prep K C (tup [ek,ct],List.ofFn a,v)).toMatrix'
  have hApply : M *ᵥ reset = projected := (LinearMap.toMatrix'_mulVec _ _).trans hA
  change nativeWordReadout body answer (M * markedAnswerRead v (Matrix.vecMulVec ψ (star ψ)) * Mᴴ) = _
  rw [hBlock,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,hApply]

/-- The source readout criterion is automatic for any physical suffix
whose gate targets leave its reconstructed answer wires intact. Such a
suffix can use the entire measured answer and the opaque public packet. -/
theorem publicResidualSuffixMatches_of_protected {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (hOff : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ i, protectedSourceChartWire first prep K C ((retainedLabelLayout n).report i) ≠ j)
    (w : PublicSourceResidualWord) (q : Question 9) :
    PublicResidualSuffixMatches S κ L K C first B prep anchor axes body answer w q
      (publicResidualProtectedFinish first prep K C body answer) := by
  intro r keys ct ψ state packed
  let wire (i : Fin 9) := protectedSourceChartWire first prep K C ((retainedLabelLayout n).report i)
  let read (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) := x ∘ wire
  have hRead (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C))) (hl : l ∈ body)
      (g : Instr ((nativePublicRetainedBase first prep).dataSize K C)) (hg : g ∈ l)
      (j : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hj : historyMixingWire g = some j)
      (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) (b : Bool) :
      read (Function.update x j b) = read x := by
    funext i
    exact Function.update_of_ne (hOff l hl g hg j hj i) b x
  rw [nativeWordReadout_historyFiber_sum body answer read hRead]
  apply Finset.sum_congr rfl
  intro v _
  have hFiber : markedHistoryFiber read v packed = publicResidualRecordKet first prep K C keys.2 ct r.2.2
      (markedHistoryFiber (fun x => x ∘ (retainedLabelLayout n).report) v state) :=
    publicRecordKet_labelFiber first prep K C keys.2 ct r.2.2 v state
  rw [hFiber]
  exact (publicResidualProtectedFinish_branch first prep K C body answer keys.2 ct r.2.2 v state).symm

/-- The concrete source residual is bounded by the twenty original
public-packet distinguishing errors when the acceptance continuation
preserves its classical raw and reconstructed records. -/
theorem nativePublicSourceResidual_filteredSum_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ (word : PublicSourceResidualWord) (q p : Question 9), q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      ((nativePublicResidualAdversary first B prep anchor axes K C body answer word q p).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtectedRaw : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u)
    (hProtectedLabel : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ i, protectedSourceChartWire first prep K C ((retainedLabelLayout n).report i) ≠ j) :
    let ψ := runLayered prep (zeroState n)
    let finish := publicResidualProtectedFinish first prep K C body answer
    |∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9, finish (packet.1,packet.2,v)
      (nativeSourceFilteredResidualMap S κ L first B anchor axes reference (nativeSourcePublicSelection S κ L first packet)
        (Matrix.vecMulVec ψ (star ψ)) v)| ≤ 20 * η := by
  intro ψ finish
  rw [← nativePublicSourceResidual_eq_filteredSum S κ L K C first B prep anchor axes body answer reference finish
    (fun word q _ => publicResidualSuffixMatches_of_protected S κ L K C first B prep anchor axes body answer hProtectedLabel word q)]
  exact nativePublicSourceResidual_abs_le S κ L K C first B prep anchor axes reference hRef body answer σ η hCap hSize hSecure hProtectedRaw

end QSampVerif.HNTest.NativeLabel
