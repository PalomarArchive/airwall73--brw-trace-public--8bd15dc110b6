module

public import BRW.MergedCapacityBall
public import BRW.MergedLowHit
import all BRW.MergedCapacityCount

@[expose] public section

/-! Uniform control of the nonlinear defect off a bounding cube.
The constants depend only on the dimension and the offspring law. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
open BRW.Ord
open BRW.Merged.Capacity (count)
open private count_mean count_sq child_measurable from BRW.MergedCapacityCount
variable {d : ℕ} [NeZero d]

theorem mean_le_hit (Q : Finset (Site d)) (p : CriticalOffspring) (x : Site d) :
    avg Q p x ≤ (1 + p.variance.toReal) * hit Q p x := by
  have hm : Measurable (count Q x) := child_measurable _ (measurable_enters Q x) p
  have hs : (one (hitE Q p) x)^2 ≤ hitE Q p x *
      (one (hitE Q p) x + p.variance * (one (hitE Q p) x)^2) := by
    rw [← count_sq Q p x,← count_mean Q p x]
    apply Low.supported_cs _ hm (measurable_visitsSet Q x)
    intro t ht
    exact sum_eq_zero fun j hj ↦ ite_eq_right fun ha ↦
      ht ((children Q x t).mpr (Or.inr ⟨j,hj,ha⟩))
  have hf := one_finite Q p x
  have hq := ENNReal.mul_ne_top p.variance_lt_top.ne (ENNReal.pow_ne_top hf (n := 2))
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (hit_finite Q p x)
    (ENNReal.add_ne_top.mpr ⟨hf,hq⟩)) hs
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_add hf hq,ENNReal.toReal_mul,
    ENNReal.toReal_pow] at he
  let m := avg Q p x
  let t := hit Q p x
  have ht : 0 ≤ t := hit_nonneg Q p x
  have h₀ : 0 ≤ m := ENNReal.toReal_nonneg
  have h₁ : m ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top
    (one_le_one Q p x)).trans_eq ENNReal.toReal_one
  change m^2 ≤ t * (m + p.variance.toReal * m^2) at he
  rcases h₀.eq_or_lt with h|h
  · change m ≤ _ * t
    rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  change m * m ≤ _ * t * m
  nlinarith only [he,mul_le_mul_of_nonneg_left
    (show m ^ 2 ≤ m by nlinarith only [h₀,h₁])
    (mul_nonneg ht (ENNReal.toReal_nonneg (a := p.variance)))]

omit [NeZero d] in
theorem outside {r : ℝ} {Q : Finset (Site d)} (hQ : Q ⊆ latticeCube 0 r)
    (hr : 1 ≤ r) {x : Site d} (hx : 2*r < dist x 0) : x ∉ Q := by
  intro hm
  have h := (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ r)).mp (hQ hm)
  linarith [dist_comm x 0]

theorem abs_defect (hd : 5 ≤ d) (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r → ∀ Q : Finset (Site d), Q ⊆ latticeCube 0 r →
      ∀ x : Site d, 2*r < dist x 0 →
        |charge Q p x| ≤ C * r^(d-4) * g x 0 * hit Q p x := by
  obtain ⟨_,K,_,hK,h⟩ := Region.distant_cube (d := d) p hd
  let B := 1 + p.variance.toReal
  have hb : 0 < B := by unfold B; positivity
  refine ⟨(1+p.variance.toReal)*B^2*K,by positivity,fun r hr Q hQ x hx ↦ ?_⟩
  have hp := hit_nonneg Q p x
  have hcap : hit Q p x ≤ K*r^(d-4)*g x 0 := by
    have h₁ : hitE Q p x ≤ ENNReal.ofReal (K*r^(d-4))*srwGreen 0 x := by
      refine le_trans ?_ (h r hr x hx).2
      apply measure_mono
      rintro t ⟨w,hw,he⟩
      have ha := (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ r)).mp (hQ he)
      exact ⟨w,hw,by rwa [dist_comm]⟩
    have hf := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (g_finite hd 0 x)) h₁
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hK.le
      (pow_nonneg (zero_le_one.trans hr) _))] at hf
    rw [g_symm x 0]
    exact hf
  refine (quadratic Q p (outside hQ hr hx)).trans ?_
  have hu : 0 ≤ avg Q p x := ENNReal.toReal_nonneg
  calc
    _ ≤ (1+p.variance.toReal)*(B * hit Q p x)^2 := by
      gcongr
      · linarith
      · exact mean_le_hit Q p x
    _ = (1+p.variance.toReal)*B^2 * hit Q p x * hit Q p x := by ring
    _ ≤ (1+p.variance.toReal)*B^2 * (K*r^(d-4)*g x 0) * hit Q p x := by gcongr
    _ = _ := by ring

end BRW.Merged.Capacity.Exterior
