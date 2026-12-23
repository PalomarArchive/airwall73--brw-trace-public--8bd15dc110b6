module

public import BRW.MergedSurvival
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! Dec23 §1.1. At the right endpoint we use the derivative within
[0,1]. The summable dominating sequence is k p_k. -/

noncomputable section
open Filter Finset Set
open scoped ENNReal Topology

namespace BRW.Merged.Tree

variable (p : CriticalOffspring)

def gf (s : ℝ) : ℝ := ∑' k : ℕ, (p.μ k).toReal * s^k

theorem gf_pgf (s : Icc (0 : ℝ) 1) : gf p s = p.pgf s := rfl

private theorem probs : HasSum (fun k ↦ (p.μ k).toReal) 1 := by
  have h := p.μ.tsum_coe
  have hs := ENNReal.summable_toReal (f := p.μ) (by rw [h]; simp)
  exact hs.hasSum_iff.mpr (by rw [← ENNReal.tsum_toReal_eq p.μ.apply_ne_top,h,ENNReal.toReal_one])

private theorem means : HasSum (fun k : ℕ ↦ (p.μ k).toReal * k) 1 := by
  have hs := ENNReal.summable_toReal (f := fun k : ℕ ↦ (k : ℝ≥0∞) * p.μ k)
    (by rw [p.critical]; simp)
  have hh := ENNReal.tsum_toReal_eq (f := fun k : ℕ ↦ (k : ℝ≥0∞) * p.μ k)
    (fun k ↦ ENNReal.mul_ne_top (by finiteness) (p.μ.apply_ne_top k))
  rw [p.critical,ENNReal.toReal_one] at hh
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm] using hs.hasSum_iff.mpr hh.symm

@[simp] theorem gf_one : gf p 1 = 1 := by simpa [gf] using (probs p).tsum_eq

private theorem series {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ (p.μ k).toReal * s^k) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1 _))
    (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1 hs.2))
    (probs p).summable

theorem gf_strict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (gf p) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := (convex_Icc (0 : ℝ) 1) hx hy ha.le hb.le hab
  obtain ⟨l,hl,hp⟩ := Colonies.exists_bud_offspring_count p
  have h₁ := ((series p hx).mul_left a)
  have h₂ := ((series p hy).mul_left b)
  simp only [smul_eq_mul] at hz ⊢
  unfold gf
  rw [← tsum_mul_left,← tsum_mul_left,← h₁.tsum_add h₂]
  refine Summable.tsum_lt_tsum (fun k ↦ ?_) (i := l) ?_ (series p hz) (h₁.add h₂)
  · have h := (convexOn_pow (𝕜 := ℝ) k).2 (show x ∈ Set.Ici (0 : ℝ) from hx.1)
      (show y ∈ Set.Ici (0 : ℝ) from hy.1) ha.le hb.le hab
    simp only [smul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left h (ENNReal.toReal_nonneg (a := p.μ k))).trans_eq (by ring)
  · have h := (strictConvexOn_pow hl).2 (show x ∈ Set.Ici (0 : ℝ) from hx.1)
      (show y ∈ Set.Ici (0 : ℝ) from hy.1) hxy ha hb hab
    simp only [smul_eq_mul] at h
    exact (mul_lt_mul_of_pos_left h (ENNReal.toReal_pos hp.ne' (p.μ.apply_ne_top _))).trans_eq (by ring)

def geom (s : ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, s^i

private theorem geom_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ geom s k ∧ geom s k ≤ k := by
  refine ⟨sum_nonneg (fun _ _ ↦ pow_nonneg hs.1 _),?_⟩
  calc
    _ ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) := sum_le_sum fun _ _ ↦ pow_le_one₀ hs.1 hs.2
    _ = _ := by simp

theorem geom_limit {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (h : Tendsto s l (𝓝 1)) (k : ℕ) : Tendsto (fun i ↦ geom (s i) k) l (𝓝 (k : ℝ)) := by
  simpa [geom] using tendsto_finsetSum (Finset.range k) (fun i _ ↦ h.pow i)

def meanGeom (s : ℝ) := ∑' k : ℕ, (p.μ k).toReal * geom s k

private theorem term_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ‖(p.μ k).toReal * geom s k‖ ≤ (p.μ k).toReal * k := by
  rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (geom_bounds hs k).1)]
  exact mul_le_mul_of_nonneg_left (geom_bounds hs k).2 ENNReal.toReal_nonneg

theorem meanGeom_limit {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (h : Tendsto s l (𝓝 1)) (hs : ∀ᶠ i in l, s i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i ↦ meanGeom p (s i)) l (𝓝 1) := by
  have ht := tendsto_tsum_of_dominated_convergence (means p).summable
    (fun k ↦ (geom_limit h k).const_mul (p.μ k).toReal) (hs.mono fun _ hi ↦ term_bound p hi)
  rw [(means p).tsum_eq] at ht
  exact ht

theorem gf_identity {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    meanGeom p s * (1 - s) = 1 - gf p s := by
  have hh := ((probs p).sub (series p hs).hasSum).tsum_eq
  rw [meanGeom,← tsum_mul_right, gf, ← hh]
  refine tsum_congr fun k ↦ ?_
  rw [mul_assoc,geom,geom_sum_mul_neg,mul_sub,mul_one]

theorem gf_deriv : HasDerivWithinAt (gf p) 1 (Icc (0 : ℝ) 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let S := Icc (0 : ℝ) 1 \ {1}
  have ht : Tendsto (fun s : ℝ ↦ s) (𝓝[S] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hs : ∀ᶠ s in 𝓝[S] 1, s ∈ S := self_mem_nhdsWithin
  apply (meanGeom_limit p ht (hs.mono fun _ h ↦ h.1)).congr'
  filter_upwards [hs] with s h
  have hne : s ≠ 1 := h.2
  rw [slope_def_field, gf_one, eq_div_iff (sub_ne_zero.mpr hne)]
  linarith [gf_identity p h.1]

theorem pgf_above (s : Icc (0 : ℝ) 1) (hs : s.val < 1) : s.val < p.pgf s := by
  obtain ⟨k,hk,hp⟩ := Colonies.exists_bud_offspring_count p
  have hsmall : geom s k < k := by
    calc
      _ < ∑ _i ∈ Finset.range k, (1 : ℝ) := sum_lt_sum
        (fun _ _ ↦ pow_le_one₀ s.property.1 s.property.2)
        ⟨1,mem_range.mpr (by omega),by simpa using hs⟩
      _ = _ := by simp
  have h : meanGeom p s < 1 := by
    refine lt_of_lt_of_eq ?_ (means p).tsum_eq
    exact Summable.tsum_lt_tsum (fun i ↦ mul_le_mul_of_nonneg_left
        (geom_bounds s.property i).2 ENNReal.toReal_nonneg)
      (mul_lt_mul_of_pos_left hsmall (ENNReal.toReal_pos hp.ne' (p.μ.apply_ne_top _)))
      (Summable.of_norm_bounded (means p).summable (term_bound p s.property)) (means p).summable
  rw [← gf_pgf]
  linarith [mul_lt_mul_of_pos_right h (sub_pos.mpr hs), gf_identity p s.property]

end BRW.Merged.Tree
