import Theorems.Lem_QSampVerif_NativeSourceScheduledPrefixBudget

set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 2650000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout SourceMarkNativeTicket

/-- One polynomial counts every wire and gate of the compiled counter
certificate once the underlying sizes and bounded-stack resources share
a common bound. The counter event is included even for the empty prefix. -/
theorem scheduledCertificateBudget_polynomial :
    ∃ p : Polynomial ℕ, ∀ (R n size original rounds K bits w₀ w₁ w₂ w cap g formatted wCount capCount gCount : ℕ),
    (∀ z ∈ [n,size,original,rounds,K,bits,w₀,w₁,w₂,w,cap,g,wCount,capCount,gCount], z ≤ R) →
    formatted ≤ 94+15*R →
    arenaWidth n rounds (baseWidth original rounds K bits w₀ w₁ w₂ + (2*rounds)*(w+size+4)) + 3*size + 3 +
        (protectedWidth original rounds bits+K*(bits+bits)+K*(122*(1050*(8*(bits+1)+3)))) +
        (2*rounds)*(4*cap+g)+rounds*scheduledAttemptBudget size formatted +
      (wCount + (3+(2*capCount+2))) + (4*capCount+gCount+(2+35*(126*(2*capCount+1)+92))) ≤ p.eval R := by
  obtain ⟨attempt,hAttempt⟩ := scheduledAttemptBudget_polynomial
  let X := (Polynomial.X : Polynomial ℕ)
  let slot := (3*(X+1)+5)+(X+1)+121*(2*(X+1)+3)+2
  let width := X+326*X+(X+X*(X+39)+X*slot+1+X*(X+X+X)+(2*X)*(X+X+4))
  let prepass := X+X*(X+39)+X*(X+X)+X*(122*(1050*(8*(X+1)+3)))
  let counter := X+(3+(2*X+2))+(4*X+X+(2+35*(126*(2*X+1)+92)))
  refine ⟨width+3*X+3+prepass+(2*X)*(4*X+X)+X*attempt+counter,?_⟩
  intro R n size original rounds K bits w₀ w₁ w₂ w cap g formatted wCount capCount gCount hAll hFmt
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hAll
  obtain ⟨hn,hSize,hOriginal,hRounds,hK,hBits,hw₀,hw₁,hw₂,hw,hCap,hG,hwCount,hCapCount,hGCount⟩ := hAll
  simp only [width,prepass,counter,slot,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_ofNat,hAttempt]
  have hAt := scheduledAttemptBudget_mono hSize hFmt
  have hSlot : MarkFamilySlot.width bits ≤ (3*(R+1)+5)+(R+1)+121*(2*(R+1)+3)+2 := by
    unfold MarkFamilySlot.width FamilyBank.width
    have h : (3*(bits+1)+5)+((bits+1)+121*(2*(bits+1)+3)+2) ≤
      (3*(R+1)+5)+((R+1)+121*(2*(R+1)+3)+2) := by omega
    exact h.trans_eq (by omega)
  have hProtect : protectedWidth original rounds bits ≤ R+R*(R+39) := by
    unfold protectedWidth
    exact Nat.add_le_add hOriginal (Nat.mul_le_mul hRounds (by change bits+19+(19+1) ≤ R+39; omega))
  have hW : arenaWidth n rounds (baseWidth original rounds K bits w₀ w₁ w₂+(2*rounds)*(w+size+4)) ≤
      R+326*R+(R+R*(R+39)+R*((3*(R+1)+5)+(R+1)+121*(2*(R+1)+3)+2)+1+R*(R+R+R)+(2*R)*(R+R+4)) := by
    change n+326*rounds+(protectedWidth original rounds bits+K*MarkFamilySlot.width bits+1+
      rounds*(w₀+w₁+w₂)+(2*rounds)*(w+size+4)) ≤ _
    gcongr
  have hTicket : protectedWidth original rounds bits+K*(bits+bits)+K*(122*(1050*(8*(bits+1)+3))) ≤
      R+R*(R+39)+R*(R+R)+R*(122*(1050*(8*(R+1)+3))) := by
    gcongr
  have hPre : (2*rounds)*(4*cap+g) ≤ (2*R)*(4*R+R) := by gcongr
  have hLoop : rounds*scheduledAttemptBudget size formatted ≤ R*scheduledAttemptBudget R (94+15*R) :=
    Nat.mul_le_mul hRounds hAt
  have hCounter₀ : wCount+(3+(2*capCount+2)) ≤ R+(3+(2*R+2)) := by omega
  have hCounter₁ : 4*capCount+gCount+(2+35*(126*(2*capCount+1)+92)) ≤
      4*R+R+(2+35*(126*(2*R+1)+92)) := by omega
  have hBase := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add hW (Nat.mul_le_mul_left 3 hSize)) 3) hTicket) hPre) hLoop
  exact (Nat.add_le_add (Nat.add_le_add hBase hCounter₀) hCounter₁).trans_eq (Nat.add_assoc _ _ _)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
