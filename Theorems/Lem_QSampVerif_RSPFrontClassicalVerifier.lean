import Theorems.Lem_QSampVerif_RSPMBQCViewProgram
import Theorems.Lem_QSampVerif_RSPMBQCFrontNext
import Theorems.Lem_QSampVerif_RSPMBQCFrontAccept
import Theorems.Lem_QSampVerif_RSPFrontPublicBounds

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- Build a concrete PPT verifier for the original source and MBQC front.
Its common input supplies public resources, and only its private tape can
influence the normalized preparation settings. The verdict is an acknowledgment
of source and trap acceptance, for use before authenticated evaluation. -/
theorem uniformSourceMBQCVerifier {S : QFHEScheme} (hS : S.Efficient)
    {parameters config extraCoins : Str → Str} (hParameters : PolyTimeComputable parameters)
    (hConfig : PolyTimeComputable config) (hExtra : PolyTimeComputable extraCoins) :
    ∃ (V : ClassicalVerifier) (setup : Str → Str), V.IsPPT ∧ PolyTimeComputable setup ∧
      ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code x tape : Str),
        let ds := plans.map MBQCCopyPlan.dimensions
        let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceRounds := 2*N+1
        let sourceBits := N * rspAttemptCoinWidth S p.security p.depth p.bits
        let m := mbqcPlanVertices plans
        let keyTape := mbqcKeyTape tape sourceBits m
        let maskTape := mbqcMaskTape tape sourceBits m
        ∀ [NeZero p.side],
          parameters x = tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code] →
          config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
          1 ≤ C₀ → 0 < d → (∀ q ∈ plans, q.Valid) →
          V.rounds x = sourceRounds+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum ∧
          V.coinLen x = sourceBits+4*m+m+(extraCoins x).length ∧ V.msgBound x = cap ∧
          ∀ (tr : List (Str × Str)),
            setup (V.view x tape tr) = p.encode ∧
            RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans (V.next (V.view x tape tr)) ∧
            (sourceRounds+mbqcPlanEdgeRounds plans ≤ tr.length →
              let raw := (tr.take sourceRounds).map fun row => row.2.take cap
              let src := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
                (sourceFirstDecoder p.evalCode) tape raw
              let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
                (sourceFirstDecoder p.evalCode) tape raw
              let keys := rspMBQCKeyList log m keyTape
              let checks := (mbqcVerifierCopies 0 0 sourceRounds plans).map
                (fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns)
              V.output (V.view x tape tr) = if src && checks.all id then some [] else none) := by
  obtain ⟨dims,hDims,hd⟩ := tupField_polytime (6 : Fin 8)
  obtain ⟨setup,hSetup,hs⟩ := rspPrivateSetupView_polytime hConfig
  obtain ⟨prepare,hPrepare,hp⟩ := rspMBQCViewInput_polytime hS hConfig (hDims.comp hParameters)
  obtain ⟨next,hNext,hn⟩ := rspMBQCFrontNext_polytime hS hSetup
  obtain ⟨accept,hAccept,ha⟩ := rspMBQCFrontAccept_polytime hS hSetup
  obtain ⟨bounds,hBounds,hb⟩ := rspFrontPublicBounds_polytime hS
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let size (i : Fin 3) := field i ∘ bounds ∘ parameters
  have hSize (i : Fin 3) : PolyTimeComputable (size i) := (hField i).comp (hBounds.comp hParameters)
  let coins (w : Str) := size 1 w ++ extraCoins w
  have hCoins : PolyTimeComputable coins := (hSize 1).append hExtra
  let verdict (w : Str) := (accept (prepare w)).getD 0 false
  have hbAll : PolyTimeComputable (fun w : Str => [w.getD 0 false]) := by
    let first (state : Option Bool) (b : Bool) := state.or (some b)
    have hFirst (s : Option Bool) (w : Str) : w.foldl first s = s.or w.head? := by
      induction w generalizing s with
      | nil => cases s <;> rfl
      | cons a rest ih => rw [List.foldl_cons,ih]; cases s <;> rfl
    have h : (fun w : Str => [(w.foldl first none).getD false]) = fun w => [w.getD 0 false] := by
      funext w
      rw [hFirst]
      cases w <;> rfl
    exact h ▸ FiniteStateReadout.polytime first (fun s => [s.getD false]) none
  let V : ClassicalVerifier :=
    { rounds := fun x => (size 0 x).length
      coinLen := fun x => (coins x).length
      msgBound := fun x => (size 2 x).length
      next := next ∘ prepare
      output := fun w => if verdict w then some [] else none }
  refine ⟨V,setup,?_,hSetup,?_⟩
  · have hOut : (fun w => encOpt (V.output w)) = fun w => [verdict w] := by
      funext w
      change encOpt (if verdict w then some [] else none) = _
      cases verdict w <;> rfl
    refine ⟨hNext.comp hPrepare,hOut ▸ (hbAll.comp (hAccept.comp hPrepare)),unaryLength_polytime.comp (hSize 0),
      unaryLength_polytime.comp hCoins,unaryLength_polytime.comp (hSize 2),?_⟩
    obtain ⟨r,hr⟩ := (hSize 0).output_length_polynomial
    obtain ⟨c,hc⟩ := hCoins.output_length_polynomial
    obtain ⟨m,hm⟩ := (hSize 2).output_length_polynomial
    refine ⟨r+c+m,fun w => ?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_add]
    exact Nat.add_le_add (Nat.add_le_add (hr w) (hc w)) (hm w)
  · intro C₀ d κ depth bits cap plans code x tape ds p N sourceRounds sourceBits m keyTape maskTape hSide
      hParametersEq hConfigEq hC hdPos hPlan
    let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]
    have hGeo : (dims ∘ parameters) x = tup (ds.map MBQCDimensions.code) := by
      change dims (parameters x) = _
      rw [hParametersEq]
      exact hd a
    let out : Fin 3 → Str := ![unary (sourceRounds+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum),
      unary (sourceBits+4*m+m),unary cap]
    have hSizeEq (i : Fin 3) : size i x = out i := by
      change field i (bounds (parameters x)) = _
      rw [hParametersEq,hb C₀ d κ depth bits cap plans code]
      exact hF i out
    have hRounds' : V.rounds x = sourceRounds+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum := by
      change (size 0 x).length = _
      rw [show size 0 x = unary _ from hSizeEq 0]
      simp [unary]
    have hCoins' : V.coinLen x = sourceBits+4*m+m+(extraCoins x).length := by
      change (size 1 x ++ extraCoins x).length = _
      rw [show size 1 x = unary _ from hSizeEq 1,List.length_append]
      simp [unary]
    have hBound' : V.msgBound x = cap := by
      change (size 2 x).length = _
      rw [show size 2 x = unary cap from hSizeEq 2]
      simp [unary]
    have hValid : p.Valid := rspSetupFromModes_valid C₀ d κ depth bits cap _ code hC hdPos
    refine ⟨hRounds',hCoins',hBound',?_⟩
    intro tr
    have hP (past : List (Str × Str)) : setup (V.view x tape past) = p.encode := hs V x tape past p plans hConfigEq
    refine ⟨hP tr,?_,?_⟩
    · change RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans (next (prepare (V.view x tape tr)))
      rw [hp V x tape tr p plans hConfigEq hGeo]
      exact hn V x tape keyTape maskTape tr sourceRounds p plans
    · intro hEnough raw src log keys checks
      have h := ha V x tape keyTape maskTape tr p plans (hP _) hValid rfl hPlan hEnough
      change (if (accept (prepare (V.view x tape tr))).getD 0 false then some [] else none) = _
      rw [hp V x tape tr p plans hConfigEq hGeo,h]
      rw [hBound']
      rfl

end QSampVerif.HNTest
