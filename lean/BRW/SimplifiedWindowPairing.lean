module

public import BRW.SimplifiedRayFlux

@[expose] public section

/-! Finite sums on the actual observation-dependent edge and cut lists.
The retained cut-edge code need not determine the intervening fixed steps. -/

noncomputable section
open Finset
open scoped Classical

namespace BRW.Simplified.Segment
variable {V E : Type*}

/-- The observed finite lists of possible root sides and their incident edges.
An edge label retains its own conductance and reference orientation. -/
structure CodeWindow (V E : Type*) where
  sides : Finset (Finset V)
  edges : Finset E
  ends : E → V × V
  c : E → ℝ
  positive : ∀ e ∈ edges, 0 < c e

namespace CodeWindow
variable (W : CodeWindow V E)

/-- Every possible cut-edge record in this particular observed window. -/
def table := (W.sides ×ˢ W.edges).powerset

/-- Conductance of the boundary of a potential root side. -/
def capacity (A : Finset V) : ℝ :=
  ∑ e ∈ W.edges, if cutSign W.ends A e = 0 then 0 else W.c e

/-- Number of retained joins in the code with this root side. -/
def multiplicity (c : Finset (Finset V × E)) (A : Finset V) : ℝ :=
  ∑ e ∈ W.edges, if (A,e) ∈ c then 1 else 0

/-- Conditional expected mass at one cut and one joining edge. -/
def pairMass (q : Finset (Finset V × E) → ℝ) (A : Finset V) (e : E) : ℝ :=
  ∑ c ∈ W.table, q c * (if (A,e) ∈ c then 1 else 0)

/-- Expected multiplicity of this root side, divided by its boundary conductance. -/
def cutWeight (q : Finset (Finset V × E) → ℝ) (A : Finset V) : ℝ :=
  (∑ e ∈ W.edges, W.pairMass q A e) / W.capacity A

/-- Conditional expected signed traversal on a reference-oriented edge. -/
def signedCurrent (q : Finset (Finset V × E) → ℝ) (e : E) : ℝ :=
  ∑ A ∈ W.sides, W.pairMass q A e * cutSign W.ends A e

/-- Outward flux on the listed edges. The window includes every boundary edge of a retained cut. -/
def signedFlux (A : Finset V) (K : E → ℝ) : ℝ := ∑ e ∈ W.edges, K e * cutSign W.ends A e

/-- The energy on the finite incident edge list in the observation. -/
def localEnergy (K : E → ℝ) : ℝ := ∑ e ∈ W.edges, K e^2 / W.c e

/-- Pairing with any current on the observed edges given the conductance exchange identities. -/
theorem current_pairing (q : Finset (Finset V × E) → ℝ)
    (hex : ∀ A ∈ W.sides, ∀ e ∈ W.edges, W.pairMass q A e =
      if cutSign W.ends A e = 0 then 0 else W.cutWeight q A * W.c e) (K : E → ℝ) :
    (∑ e ∈ W.edges, W.signedCurrent q e * (K e / W.c e)) = ∑ A ∈ W.sides, W.cutWeight q A * W.signedFlux A K := by
  simp only [signedCurrent,sum_mul,signedFlux,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro A hA
  apply sum_congr rfl; intro e he
  rw [hex A hA e he]
  split_ifs with hz
  · simp [hz]
  · field_simp [(W.positive _ he).ne']

/-- Summing over the observed Cartesian product recovers any signed test of a code in its table. -/
theorem sum_code_test (c : Finset (Finset V × E)) (hc : c ∈ W.table) (f : Finset V → E → ℝ) :
    (∑ A ∈ W.sides, ∑ e ∈ W.edges, (if (A,e) ∈ c then (1:ℝ) else 0) * f A e) =
      ∑ p ∈ c, f p.1 p.2 := by
  rw [← sum_product' W.sides W.edges (fun A e ↦ (if (A,e) ∈ c then (1:ℝ) else 0) * f A e)]
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hc)]

/-- The flux of the conditional current is the mean of the sample flux, directly on the code table. -/
theorem signedFlux_eq_average (q : Finset (Finset V × E) → ℝ) (A : Finset V) :
    W.signedFlux A (W.signedCurrent q) = ∑ c ∈ W.table, q c * codeFlux W.ends c A := by
  simp only [signedFlux,signedCurrent,pairMass,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [sum_comm (s := W.edges) (t := W.table)]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  simp_rw [← mul_sum]
  congr 1
  unfold codeFlux
  rw [← W.sum_code_test c hc (fun B e ↦ cutSign W.ends B e * cutSign W.ends A e)]

/-- For the actual finite table the two segment inequalities hold simultaneously
for every competitor of unit flux on the eligible root sides. -/
theorem sandwich (q : Finset (Finset V × E) → ℝ) (hq : ∀ c ∈ W.table, 0 ≤ q c)
    (hprob : ∑ c ∈ W.table, q c = 1)
    (hex : ∀ A ∈ W.sides, ∀ e ∈ W.edges, W.pairMass q A e =
      if cutSign W.ends A e = 0 then 0 else W.cutWeight q A * W.c e)
    (hflux : ∀ c ∈ W.table, 0 < q c → ∀ A ∈ W.sides, codeFlux W.ends c A ≤ 1)
    (K : E → ℝ) (hK : ∀ A ∈ W.sides, W.signedFlux A K = 1) :
    W.localEnergy (W.signedCurrent q) ≤ ∑ A ∈ W.sides, W.cutWeight q A ∧
      (∑ A ∈ W.sides, W.cutWeight q A) ≤ W.localEnergy K := by
  let J := W.signedCurrent q
  have hw (A : Finset V) : 0 ≤ W.cutWeight q A :=
    div_nonneg (sum_nonneg fun e _ ↦ sum_nonneg fun c hc ↦ mul_nonneg (hq c hc) (by split_ifs <;> norm_num))
      (sum_nonneg fun e he ↦ by split_ifs <;> first | rfl | exact (W.positive _ he).le)
  have hj A (hA : A ∈ W.sides) : W.signedFlux A J ≤ 1 := by
    rw [signedFlux_eq_average,← hprob]
    apply sum_le_sum
    intro c hc
    rcases (hq c hc).eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_of_le_one_right h.le (hflux c hc h A hA)
  have hE : W.localEnergy J ≤ ∑ A ∈ W.sides, W.cutWeight q A := by
    unfold localEnergy
    simp only [pow_two,mul_div_assoc]
    rw [W.current_pairing q hex J]
    exact sum_le_sum fun A hA ↦ mul_le_of_le_one_right (hw A) (hj A hA)
  refine ⟨hE,?_⟩
  have hp := W.current_pairing q hex K
  have hp' : (∑ A ∈ W.sides, W.cutWeight q A * W.signedFlux A K) = ∑ A ∈ W.sides, W.cutWeight q A :=
    sum_congr rfl fun A hA ↦ by rw [hK A hA,mul_one]
  rw [hp'] at hp
  have hs : 2*(∑ e ∈ W.edges, J e*(K e/W.c e)) ≤ W.localEnergy J + W.localEnergy K := by
    rw [mul_sum,localEnergy,localEnergy,← sum_add_distrib]
    apply sum_le_sum; intro e he
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (J e-K e)]) (W.positive _ he).le
  change (∑ e ∈ W.edges, J e*(K e/W.c e)) = _ at hp
  linarith

end CodeWindow
end BRW.Simplified.Segment
