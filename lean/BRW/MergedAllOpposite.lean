module

public import BRW.MergedMatchingPolynomial

@[expose] public section

/-! Section 4.2. With conductance 4 N on every opposite pair, the worst
projected mass grows as N cubed. A balanced bond attains this bound. -/

noncomputable section
open Finset
namespace BRW.Merged.Star

def allMass (α β : Type) [Fintype α] [Fintype β] : ℕ :=
  ∑ _e : α × β, 4 * (Fintype.card α + Fintype.card β)

theorem all_bound (α β : Type) [Fintype α] [Fintype β] :
    allMass α β ≤ (Fintype.card α + Fintype.card β)^3 := by
  simp only [allMass,sum_const,card_univ,Fintype.card_prod,smul_eq_mul]
  have h := Nat.mul_le_mul_right (Fintype.card α + Fintype.card β)
    (pair_count (Fintype.card α) (Fintype.card β))
  convert h using 1 <;> ring

def diagonal (k : ℕ) : Shearer.Outcome (Fin k) (Fin k) :=
  ⟨univ.diag, by
    constructor
    · intro a ha b hb he
      have h := mem_diag.mp ha
      have l := mem_diag.mp hb
      exact Prod.ext he (h.2.symm.trans (he.trans l.2))
    · intro a ha b hb he
      have h := mem_diag.mp ha
      have l := mem_diag.mp hb
      exact Prod.ext (h.2.trans (he.trans l.2.symm)) he⟩

theorem balanced (k : ℕ) :
    allMass (Fin k) (Fin k) = (2*k)^3 ∧
    allMass (Fin k) (Fin k) = k * ∑ _e ∈ (diagonal k).val, 4 * (2*k) := by
  simp only [allMass,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    smul_eq_mul,diagonal,diag_card]
  constructor <;> ring

end BRW.Merged.Star
