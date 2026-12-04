import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCharacterStep

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Word {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The charged key relation for an original preparation instrument.
Its forward table and local coefficients use the same full original
raw report as the physically deferred private key reconstruction. -/
structure MBQCOriginalRosterCut.CharacterLaw {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) (raw : Qubits s.outW.length) where
  advance : D.Angle → Word D × Word D → MBQCOriginalRosterCharacters plans k →
    MBQCOriginalRosterCharacters plans (k+1) × (Bool → ℂ)
  value : ∀ a p f next,
    mbqcOriginalRosterCharactersValue f ((D.keys raw).symm (next,a,p)).1 =
      mbqcOriginalRosterCharactersValue (advance a p f).1 next * ∑ b : Bool, (advance a p f).2 b

/-- Every actual original graph clock has its certified character law
on the exact chronological type of the original retained cut. -/
def mbqcOriginalRosterCuts_characterLaw {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : Qubits (step k).outW.length) : (mbqcOriginalRosterCuts plans S cap mode step k).CharacterLaw raw := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]
  exact ⟨mbqcOriginalRosterCutAt_characterStep (S := S) plans hk cap mode (step k) raw,
    mbqcOriginalRosterCutAt_characterStep_value (S := S) plans hk cap mode (step k) raw⟩

/-- Transport original live key characters through a chronological raw,
public-angle and consumed-pad suffix. The charge table is shared by
all coherent branch choices; scalar products retain every choice. -/
def mbqcOriginalRosterCharacterSuffix {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j))
    (raw : ∀ j, Qubits (step j).outW.length) (angle : ∀ j, (D j).Angle)
    (bound finish : ℕ) (hBound : finish ≤ bound) (law : ∀ j, j < bound → (D j).CharacterLaw (raw j)) :
    (k h : ℕ) → k+h = finish → FutureUseMasks (fun j => (D j).width) k h → MBQCOriginalRosterCharacters plans k →
      MBQCOriginalRosterCharacters plans finish × (MBQCOriginalCopyChoices (fun _ => Bool) k h → ℂ)
  | k,0,hk,_,f => (Equiv.cast (congrArg (MBQCOriginalRosterCharacters plans) hk) f, fun _ => 1)
  | k,h+1,hk,(p,t),f =>
    let cur := (law k (by omega)).advance (angle k) p f
    let later := mbqcOriginalRosterCharacterSuffix D raw angle bound finish hBound law (k+1) h (by omega) t cur.1
    (later.1,fun b => cur.2 b.1 * later.2 b.2)

/-- Reconstructing the entire original private pad history first and
then applying its charge gives the same coherent sum as carrying the
charges forward on each original graph cut. -/
theorem mbqcOriginalRosterCharacterSuffix_value {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j))
    (raw : ∀ j, Qubits (step j).outW.length) (angle : ∀ j, (D j).Angle)
    (bound finish : ℕ) (hBound : finish ≤ bound) (law : ∀ j, j < bound → (D j).CharacterLaw (raw j))
    (key : ∀ j, MBQCOriginalRosterKeys plans j)
    (k h : ℕ) (hk : k+h = finish) (tape : FutureUseMasks (fun j => (D j).width) k h)
    (f : MBQCOriginalRosterCharacters plans k) :
    let result := mbqcOriginalRosterCharacterSuffix D raw angle bound finish hBound law k h hk tape f
    mbqcOriginalRosterCharactersValue f (mbqcOriginalRosterDeferredKeys D raw angle key k h tape) =
      mbqcOriginalRosterCharactersValue result.1 (key finish) *
        ∑ b : MBQCOriginalCopyChoices (fun _ => Bool) k h, result.2 b := by
  induction h generalizing k with
  | zero =>
    have hf : k = finish := hk
    subst k
    intro result
    change mbqcOriginalRosterCharactersValue f (key finish) =
      mbqcOriginalRosterCharactersValue f (key finish) * ∑ _ : Unit, (1 : ℂ)
    simp
  | succ h ih =>
    obtain ⟨p,t⟩ := tape
    let cur := (law k (by omega)).advance (angle k) p f
    let later := mbqcOriginalRosterCharacterSuffix D raw angle bound finish hBound law (k+1) h (by omega) t cur.1
    intro result
    let next := mbqcOriginalRosterDeferredKeys D raw angle key (k+1) h t
    have hLocal := (law k (by omega)).value (angle k) p f next
    have hLater := ih (k+1) (by omega) t cur.1
    change mbqcOriginalRosterCharactersValue cur.1 next =
      mbqcOriginalRosterCharactersValue later.1 (key finish) *
        ∑ b : MBQCOriginalCopyChoices (fun _ => Bool) (k+1) h, later.2 b at hLater
    change mbqcOriginalRosterCharactersValue f (((D k).keys (raw k)).symm (next,angle k,p)).1 =
      mbqcOriginalRosterCharactersValue later.1 (key finish) *
        ∑ b : Bool × MBQCOriginalCopyChoices (fun _ => Bool) (k+1) h, cur.2 b.1 * later.2 b.2
    rw [hLocal,hLater,Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    ring

end

end QSampVerif
