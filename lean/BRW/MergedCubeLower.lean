module

public import BRW.MergedSetMoment
public import BRW.MergedSetPotential
public import BRW.MergedOuterCube
public import BRW.SimplifiedRealRadius
import all BRW.OrdinaryPoint

@[expose] public section

/-! The additional lower bound mentioned on lines 1057–1059.
No branching-capacity theorem is used. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Region
open BRW.Ord
open private green_real from BRW.OrdinaryPoint
variable {d : ℕ} [NeZero d]

theorem cube_mass_lower (hd : 5 ≤ d) :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : Site d, r ≤ dist z 0 →
      ENNReal.ofReal (a*r^d) * srwGreen 0 z ≤ g (latticeCube 0 r) z := by
  obtain ⟨c,C,hc,hC,hg⟩ := green_two_sided (d := d) hd
  let a := c / (2^(d-2) * C)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,fun r hr z hz ↦ ?_⟩
  let Q := latticeCube (0 : Site d) r
  have hcard : r^d ≤ (Q.card : ℝ) := by
    unfold Q
    rw [Simplified.Local.cube_floor (by linarith : 0 ≤ r),Simplified.Local.cube_card]
    have hnr : 0 ≤ (⌊r⌋₊ : ℝ) := by positivity
    exact pow_le_pow_left₀ (by linarith) (by linarith [Nat.lt_floor_add_one r]) _
  have hpoint (y : Site d) (hy : y ∈ Q) :
      ENNReal.ofReal a * srwGreen 0 z ≤ srwGreen z y := by
    refine (mul_le_mul_right (hg 0 z).2 _).trans (le_trans ?_ (hg z y).1)
    rw [← ENNReal.ofReal_mul ha.le]
    apply ENNReal.ofReal_le_ofReal
    have hy' := (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ r)).mp hy
    have ht : 1 + dist z y ≤ 2 * (1+dist 0 z) := by
      rw [dist_comm 0 z]
      linarith [dist_triangle z 0 y]
    calc
      _ = c / (2*(1+dist 0 z))^(d-2) := by
        unfold a
        rw [mul_pow]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_left₀ (by positivity) ht _)
  change _ ≤ ∑ y ∈ Q, srwGreen z y
  refine le_trans ?_ (sum_le_sum hpoint)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hcard ha.le).trans_eq
    (mul_comm ..))) _

omit [NeZero d] in
theorem count_hit {r : ℝ} (hr : 1 ≤ r) (z : Site d) :
    {t | 0 < count (latticeCube 0 r) z t} ⊆ Walk.reachesCube z r := by
  intro t ht
  by_contra hn
  have hz (y : Site d) (hy : y ∈ latticeCube 0 r) : visits z y t = 0 := by
    apply nonpos_iff_eq_zero.mp
    by_contra! he
    obtain ⟨v,hv,h⟩ := (localTime_pos_iff ..).mp he
    apply hn
    refine ⟨v,hv,?_⟩
    rw [h,dist_comm]
    exact (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ r)).mp hy
  exact (show 0 < count (latticeCube 0 r) z t from ht).ne' (sum_eq_zero hz)

theorem mean_le_hit (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ (r : ℝ), 1 ≤ r → ∀ z : Site d,
      g (latticeCube 0 r) z ≤ C * ENNReal.ofReal (r^4) * law p d (Walk.reachesCube z r) := by
  obtain ⟨B,hB,hf,h⟩ := quadratic_bound (d := d) hd
  let C := (1+p.variance)*B
  have hc : 0 < C := ENNReal.mul_pos_iff.mpr ⟨zero_lt_one.trans_le le_self_add,hB⟩
  have hf' : C < ∞ := ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,p.variance_lt_top⟩) hf
  refine ⟨C,hc,hf',fun r hr z ↦ ?_⟩
  let Q := latticeCube (0 : Site d) r
  have hfin : g Q z ≠ ∞ := (ENNReal.sum_lt_top.mpr (fun y _ ↦ by
    rw [green_real (by omega : 3 ≤ d) z y]; exact ENNReal.ofReal_lt_top) :
    (∑ y ∈ Q, srwGreen z y) < ∞).ne
  by_cases hzero : g Q z = 0
  · exact hzero.le.trans bot_le
  apply (ENNReal.mul_le_mul_iff_left hzero hfin).mp
  rw [← pow_two]
  refine (set_cs Q p z).trans ?_
  have hs := (set_second Q p z).trans (mul_le_mul_right (h 0 z r hr) _)
  refine (mul_le_mul' (measure_mono (count_hit hr z)) hs).trans_eq ?_
  dsimp [C,Q]
  ac_rfl

theorem cube_hit_lower (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : Site d, r ≤ dist z 0 →
      ENNReal.ofReal (c*r^(d-4)) * srwGreen 0 z ≤ law p d (Walk.reachesCube z r) := by
  obtain ⟨a,ha,hm⟩ := cube_mass_lower (d := d) hd
  obtain ⟨C,hC,hC',hs⟩ := mean_le_hit p (d := d) hd
  have hc := ENNReal.toReal_pos hC.ne' hC'.ne
  refine ⟨a/C.toReal,by positivity,fun r hr z hz ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have he := (hm r hr z hz).trans (hs r hr z)
  have hp : 0 < C * ENNReal.ofReal (r^4) := ENNReal.mul_pos_iff.mpr
    ⟨hC,ENNReal.ofReal_pos.mpr (by positivity)⟩
  have hf : C * ENNReal.ofReal (r^4) < ∞ := ENNReal.mul_lt_top hC' ENNReal.ofReal_lt_top
  apply (ENNReal.mul_le_mul_iff_right hp.ne' hf.ne).mp
  refine le_trans ?_ he
  rw [← mul_assoc]
  have hid : C * ENNReal.ofReal (r^4) * ENNReal.ofReal (a / C.toReal * r^(d-4)) =
      ENNReal.ofReal (a*r^d) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hC'.ne]
    rw [← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      _ = a * (r^4 * r^(d-4)) := by field_simp
      _ = _ := by rw [← pow_add,show 4+(d-4) = d by omega]
  rw [hid]

end BRW.Merged.Region
