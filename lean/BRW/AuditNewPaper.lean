module

public import BRW.OrdinaryPoint

@[expose] public section

/-! Round 17. Check the new public declarations, their specializations and
two finite computations with rational probabilities. -/

open BRW BRW.Ord LatticeProb MeasureTheory
open scoped ENNReal

#print axioms BRW.Ord.green_square_le
#print axioms BRW.Ord.visits_moment
#print axioms BRW.Ord.visits_moment_of_le_two
#print axioms BRW.Ord.cube_hit_mass

namespace AuditNewPaper

section Interfaces

variable {d : ℕ} [NeZero d]

example (hd : 4 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      (∑' z : Site d, srwGreen x z * srwGreen z y ^ 2) ≤
        ENNReal.ofReal C * srwGreen x y :=
  green_square_le hd

example (p : CriticalOffspring) (hd : 4 < d) (k : ℕ) (hk : 1 ≤ k)
    (hf : (∑' m : ℕ, (m : ℝ≥0∞)^k * p.μ m) < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      (∫⁻ t, visits x y t ^ k ∂law p d) ≤ ENNReal.ofReal C * srwGreen x y :=
  visits_moment p hd k hk hf

-- Substitute the exact Round 03 identities into the bounds at k = 1, 2.
example (p : CriticalOffspring) (hd : 4 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d, srwGreen x y ≤ ENNReal.ofReal C * srwGreen x y := by
  obtain ⟨C, hC, h⟩ := visits_moment_of_le_two p hd 1 le_rfl (by decide)
  exact ⟨C, hC, fun x y ↦ by simpa only [pow_one, visits_mean] using h x y⟩

example (p : CriticalOffspring) (hd : 4 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      srwGreen x y * (2 * srwGreen y y - 1) +
        p.variance * (∑' z : Site d, srwGreen x z * (pg z y)^2) ≤
        ENNReal.ofReal C * srwGreen x y := by
  obtain ⟨C, hC, h⟩ := visits_moment_of_le_two p hd 2 (by decide) le_rfl
  exact ⟨C, hC, fun x y ↦ (visits_second p hd x y).symm.le.trans (h x y)⟩

example (p : CriticalOffspring) (hf : (∑' m : ℕ, (m : ℝ≥0∞)^3 * p.μ m) < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site 5,
      (∫⁻ t, visits x y t ^ 3 ∂law p 5) ≤ ENNReal.ofReal C * srwGreen x y :=
  visits_moment p (by decide : 4 < 5) 3 (by decide) hf

example (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → ∀ z : Site 5, 4 * (1+r) ≤ dist z 0 →
      law p 5 {t | ∃ v ∈ ordinaryTree t.1, dist (position z t.2 v) 0 ≤ r} ≤
        ENNReal.ofReal (C * (1+r)) * srwGreen 0 z :=
  cube_hit_mass p

-- In particular r = 0 gives the one-site event without changing the constant.
example (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Site 5, 4 ≤ dist z 0 →
      law p 5 {t | 0 < visits z 0 t} ≤ ENNReal.ofReal C * srwGreen 0 z := by
  obtain ⟨C, hC, h⟩ := cube_hit_mass p
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have he : {t : Sample 5 | 0 < visits z 0 t} =
      {t : Sample 5 | ∃ v ∈ ordinaryTree t.1, dist (position z t.2 v) 0 ≤ 0} := by
    ext t
    simp [visits, localTime_pos_iff]
    rfl
  rw [he]
  simpa using h 0 le_rfl z (by simpa using hz)

end Interfaces

/- G₁ = I + P on the five-dimensional lattice. For an adjacent pair
the comparison constant is A = 1, since at most one factor is diagonal.
K is the diagonal of G₁ G₁. Compute with all ten directions. -/
private def avg (f : Site 5 → ℚ) (x : Site 5) : ℚ :=
  (∑ a : Dir 5, f (x + dirVec a)) / 10

private def delta (x y : Site 5) : ℚ := if x = y then 1 else 0

private def potential1 (f : Site 5 → ℚ) (x : Site 5) : ℚ := f x + avg f x

private def g1 (x y : Site 5) : ℚ := potential1 (fun v ↦ delta v y) x

private def e : Site 5 := dirVec (0, true)

private def K : ℚ := potential1 (fun v ↦ g1 v e) e
private def D : ℚ := 1 + 1 * (K + K)
private def left (x : Site 5) : ℚ := potential1 (fun v ↦ g1 v e ^ 2) x

#eval s!"G1 = I + P, d=5, A=1, K={K}, D=1+A*(K+K)={D}"
#eval s!"x=0, y=e1, g={g1 0 e}, G1(g^2)={left 0}, D*g={D * g1 0 e}, ok={decide (left 0 ≤ D * g1 0 e)}"
#eval s!"x=y=e1, g={g1 e e}, G1(g^2)={left e}, D*g={D * g1 e e}, ok={decide (left e ≤ D * g1 e e)}"
#guard K = 11/10 ∧ D = 16/5
#guard left 0 = 11/100 ∧ left 0 ≤ D * g1 0 e
#guard left e = 101/100 ∧ left e ≤ D * g1 e e

/- A second test keeps every time but kills the walk on leaving the two
adjacent sites. Solve G = I + P G with P flipping sites with mass 1/10.
Translation by a flip reduces all pairs to the diagonal and off-diagonal. -/
private def q : ℚ := 1 / 10
private def u : ℚ := 1 / (1 - q^2)
private def v : ℚ := q * u
private def Kpair : ℚ := u^2 + v^2
private def Dpair : ℚ := 1 + 1 * (Kpair + Kpair)
private def same : ℚ := u * u^2 + v * v^2
private def other : ℚ := v * u^2 + u * v^2

#guard u = 1 + q*v ∧ v = q*u ∧ 0 < v ∧ v ≤ u ∧ 2*u*v ≤ Kpair
#guard same ≤ Dpair*u ∧ other ≤ Dpair*v
#eval s!"two-site killed G, diag={u}, off={v}, A=1, K={Kpair}, D={Dpair}"
#eval s!"diag G(g^2)={same}, D*g={Dpair*u}, ok={decide (same ≤ Dpair*u)}"
#eval s!"off G(g^2)={other}, D*g={Dpair*v}, ok={decide (other ≤ Dpair*v)}"

/- For ξ=0 or 2 with equal probability, M₀ counts just the root. At x=0
and y=e1 the two-child case uses 100 ordered step pairs. The bound
M₀,₂ ≤ 1*g allows A=1+1 and g≥G₁(0,e1). -/
private def binaryThird : ℚ :=
  (delta 0 e ^ 3 +
    avg (fun u ↦ avg (fun v ↦ (delta 0 e + delta u e + delta v e)^3) 0) 0) / 2

private def diagThird : ℚ := avg (fun u ↦ delta u e ^ 3) 0
private def familyThird : ℚ := ((0+1 : ℚ)^3 + (2+1 : ℚ)^3) / 2
private def B : ℚ := 1 + familyThird * (3 * (1+1))
private def rhs : ℚ := diagThird + B * (g1 0 e)^2

#eval s!"k=3, p0=p2=1/2, E[(1+xi)^3]={familyThird}, A=2, B=1+3*A*E[(1+xi)^3]={B}"
#eval s!"M1,3={binaryThird}, P M0,3={diagThird}, mixed={binaryThird - diagThird}, P M0,3+B*g1^2={rhs}, ok={decide (binaryThird ≤ rhs)}"
#guard binaryThird = 13/100 ∧ diagThird = 1/10 ∧ binaryThird - diagThird = 3/100
#guard familyThird = 14 ∧ B = 85 ∧ rhs = 19/20 ∧ binaryThird ≤ rhs

end AuditNewPaper
