module

public import BRW.MergedCapacityGreen
import all BRW.OrdinaryPoint

@[expose] public section

/-! For every fixed site x, G(z,x)/G(z,0) tends to one as |z| → ∞.
The ratio is bounded uniformly in z, with the bound allowed to depend on x. -/

noncomputable section
open LatticeProb Filter Finset
open scoped Classical ENNReal Topology

namespace BRW.Merged.Capacity
open private step_toward_zero from BRW.OrdinaryPoint
variable {d : ℕ} [NeZero d]

theorem gradient (hd : 5 ≤ d) (x : Site d) (a : Dir d) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Site d,
      |g z x - g z (x+dirVec a)| ≤ C/(1+dist z 0)^(d-1) := by
  obtain ⟨K,hK,h⟩ := exists_srwGreenInf_gradient d (by omega)
  refine ⟨K*(1+dist x 0)^(d-1),by positivity,fun z ↦ ?_⟩
  have hn : (x+dirVec a-z) ∈ nbrFinset (x-z) := by
    apply mem_biUnion.mpr
    refine ⟨a.1,mem_univ _,?_⟩
    rcases a with ⟨i,b⟩
    cases b <;> simp [dirVec_eq_unit,dirVec_eq_neg_unit,sub_eq_add_neg,
      add_comm,add_left_comm,add_assoc]
  rw [g_symm z x,g_symm z (x+dirVec a),g_real hd,g_real hd]
  refine (h _ _ hn).trans ?_
  rw [show (1-(d:ℝ)) = -((d-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  have hh : 1 + dist z 0 ≤ (1+dist x 0) * (1+(graphNorm (x-z):ℝ)) := by
    have := dist_le_graphNorm x z
    nlinarith [dist_triangle z x 0,dist_comm z x,
      mul_nonneg (dist_nonneg (x := x) (y := (0 : Site d)))
        (Nat.cast_nonneg (α := ℝ) (graphNorm (x-z)))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hK.le

theorem difference (hd : 5 ≤ d) (x : Site d) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Site d,
      |g z x - g z 0| ≤ C/(1+dist z 0)^(d-1) := by
  induction x using (measure (graphNorm (d := d))).wf.induction with
  | h x ih =>
    by_cases hx : x = 0
    · refine ⟨1,zero_lt_one,fun z ↦ ?_⟩
      rw [hx,sub_self,abs_zero]
      positivity
    obtain ⟨a,ha⟩ := step_toward_zero hx
    obtain ⟨K,hK,h⟩ := gradient hd x a
    obtain ⟨C,hC,h'⟩ := ih (x+dirVec a) (show graphNorm (x+dirVec a) < graphNorm x by omega)
    refine ⟨K+C,by positivity,fun z ↦ ?_⟩
    rw [add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add (h z) (h' z))

theorem ratio_error (hd : 5 ≤ d) (x : Site d) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Site d,
      |g z x / g z 0 - 1| ≤ K/(1+dist z 0) := by
  obtain ⟨c,C,hc,hC,h⟩ := g_compare (d := d) hd
  obtain ⟨A,hA,ha⟩ := difference hd x
  refine ⟨A/c,by positivity,fun z ↦ ?_⟩
  have hg := g_pos hd z 0
  rw [div_sub_one hg.ne',abs_div,abs_of_pos hg]
  refine (div_le_div₀ (by positivity) (ha z) (by positivity) (h z 0).1).trans_eq ?_
  rw [show d-1 = d-2+1 by omega,pow_succ]
  field_simp

theorem ratio (hd : 5 ≤ d) (x : Site d) :
    Tendsto (fun z ↦ g z x / g z 0) (far d) (𝓝 1) := by
  obtain ⟨K,hK,h⟩ := ratio_error hd x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [beyond (d := d) (K/ε)] with z hz
  rw [Real.dist_eq]
  refine (h z).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
  linarith [(div_lt_iff₀ hε).mp hz]

theorem fixed_bound (hd : 5 ≤ d) (x : Site d) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Site d, g z x ≤ K * g z 0 := by
  obtain ⟨K,hK,h⟩ := ratio_error hd x
  refine ⟨K+1,by positivity,fun z ↦ (div_le_iff₀ (g_pos hd z 0)).mp ?_⟩
  have he := (abs_le.mp (h z)).2.trans (div_le_self hK.le (le_add_of_nonneg_right dist_nonneg))
  linarith

end BRW.Merged.Capacity
