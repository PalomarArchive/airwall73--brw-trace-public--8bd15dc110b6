module

public import BRW.MergedVoltage

@[expose] public section

/-! Finite-support summation by parts and the Dirichlet bound at a point
for arbitrary positive conductances. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology Classical

namespace BRW.Merged.Network
open Simplified.Segment
variable {V E : Type*} (G : Network V E)

def grad (v : V → ℝ) (e : E) : ℝ := v (G.ends e).1 - v (G.ends e).2

def current (v : V → ℝ) (e : E) : ℝ := G.c e * G.grad v e

theorem grad_zero (v : V → ℝ) {A : Finset V} (hv : ∀ x ∉ A, v x = 0)
    {e : E} (he : e ∉ G.edgesAt A) : G.grad v e = 0 := by
  rw [G.mem_edgesAt, not_or] at he
  exact sub_eq_zero.mpr ((hv _ he.1).trans (hv _ he.2).symm)

theorem sum_by_parts (v : V → ℝ) (A : Finset V) (hv : ∀ x ∉ A, v x = 0) (K : E → ℝ) :
    (∑ e ∈ G.edgesAt A, G.grad v e * K e) = ∑ x ∈ A, v x * G.div K x := by
  have hv' (x : V) (t : ℝ) : (if x ∈ A then v x * t else 0) = v x * t := by
    split
    · rfl
    · rw [hv x ‹_›, zero_mul]
  have hs (x : V) (hx : x ∈ A) : G.div K x =
      ∑ e ∈ G.edgesAt A, K e * cutSign G.ends {x} e := by
    apply sum_subset
    · exact fun e he ↦ mem_biUnion.mpr ⟨x,hx,he⟩
    · intro e _ he
      rw [G.mem_inc, not_or] at he
      simp [cutSign, he]
  rw [sum_congr rfl (fun x hx ↦ congrArg (v x * ·) (hs x hx))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [grad, cutSign, mul_sub, sum_sub_distrib, hv', mul_ite, sub_mul]

theorem div_current (h : G.Active) (v : V → ℝ) (x : V) :
    G.div (G.current v) x = G.volume x * (v x - G.average v x) := by
  have hs (e : E) (he : e ∈ G.inc x) :
      G.current v e * cutSign G.ends {x} e = G.c e * (v x - v (G.other x e)) := by
    obtain h | h := (G.mem_inc x e).mp he
    · by_cases h' : (G.ends e).2 = x <;> simp [current, grad, cutSign, other, h, h']
    · by_cases h' : (G.ends e).1 = x <;> simp [current, grad, cutSign, other, h, h']
      ring
  rw [div, vertexDivergence, sum_congr rfl hs, average, mul_sub, mul_div_cancel₀ _ (G.volume_pos h x).ne']
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, volume]

def source (o : V) (n : ℕ) : ℝ := G.div (G.current (G.voltage o n)) o

theorem source_eq (h : G.Active) (o : V) (n : ℕ) :
    G.source o n = G.volume o * (1 - G.average (G.voltage o n) o) := by
  rw [source, G.div_current h, G.voltage_source]

theorem source_limit (h : G.Active) (o : V) :
    Tendsto (G.source o) atTop (𝓝 (G.volume o * (1 - G.average (G.potential o) o))) := by
  simp_rw [funext (G.source_eq h o)]
  exact (tendsto_const_nhds.sub (G.average_limit (G.voltage_limit h o) o)).const_mul _

/-- The finite approximants have subharmonic values at every nonsource. -/
theorem sinks (h : G.Active) {o x : V} (hx : x ≠ o) (n : ℕ) :
    G.div (G.current (G.voltage o n)) x ≤ 0 := by
  rw [G.div_current h]
  refine mul_nonpos_of_nonneg_of_nonpos (G.volume_pos h x).le (sub_nonpos.mpr ?_)
  simpa only [voltage, ite_eq_right hx] using G.voltage_mono h o (Nat.le_succ n) x

theorem local_dirichlet_le (h : G.Active) (o : V) (n : ℕ) (S : Finset E) :
    (∑ e ∈ S, G.c e * G.grad (G.voltage o n) e ^ 2) ≤ G.source o n := by
  obtain ⟨A,ho,hA⟩ := G.finite_voltage o n
  let v := G.voltage o n
  have hb := G.sum_by_parts v A hA (G.current v)
  calc
    _ ≤ ∑ e ∈ S ∪ G.edgesAt A, G.c e * G.grad v e ^ 2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_left
        (fun e _ _ ↦ mul_nonneg (G.pos e).le (sq_nonneg _))
    _ = ∑ e ∈ G.edgesAt A, G.c e * G.grad v e ^ 2 := by
      symm
      exact sum_subset subset_union_right (fun e _ he ↦ by simp [G.grad_zero v hA he])
    _ = ∑ e ∈ G.edgesAt A, G.grad v e * G.current v e := by
      apply sum_congr rfl
      intro e _
      unfold current
      ring
    _ = _ := hb
    _ ≤ ∑ x ∈ A, if x = o then G.source o n else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x = o
      · simp [hx, v, source]
      · rw [ite_eq_right hx]
        exact mul_nonpos_of_nonneg_of_nonpos (G.voltage_bounds h o n x).1 (G.sinks h hx n)
    _ = _ := by simp [ho]

theorem limiting_dirichlet_le (h : G.Active) (o : V) (S : Finset E) :
    (∑ e ∈ S, G.c e * G.grad (G.potential o) e ^ 2) ≤
      G.volume o * (1 - G.average (G.potential o) o) := by
  refine le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ (fun e _ ↦ (((G.voltage_limit h o (G.ends e).1).sub
      (G.voltage_limit h o (G.ends e).2)).pow 2).const_mul (G.c e)))
    (G.source_limit h o) (fun n ↦ G.local_dirichlet_le h o n S)

/-- The weighted Cauchy–Schwarz estimate with every parallel edge counted. -/
theorem weighted_cs (S : Finset E) (g K : E → ℝ) :
    (∑ e ∈ S, g e * K e) ^ 2 ≤
      (∑ e ∈ S, G.c e * g e ^ 2) * (∑ e ∈ S, K e ^ 2 / G.c e) := by
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun e ↦ Real.sqrt (G.c e) * g e)
    (fun e ↦ K e / Real.sqrt (G.c e))
  have hmul (e : E) : Real.sqrt (G.c e) * g e * (K e / Real.sqrt (G.c e)) = g e * K e := by
    have hp := Real.sqrt_pos.mpr (G.pos e)
    field_simp
  simpa only [hmul, mul_pow, div_pow, fun e ↦ Real.sq_sqrt (G.pos e).le] using hcs

end BRW.Merged.Network
