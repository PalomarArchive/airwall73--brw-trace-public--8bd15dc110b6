module

public import BRW.MergedCubeLower
import all BRW.OrdinaryPoint

@[expose] public section

/-! Two-sided bounds for a distant cube, including the comparison
quoted at the end of §5.2. Uniform in the scale and starting point. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Merged.Region
open Ord Walk
open private green_symm from BRW.OrdinaryPoint
variable {d : ℕ} [NeZero d]

private theorem outer_lower (hd : 5 ≤ d) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ y ∈ Metric.closedBall (0 : Site d) (2*r),
      ENNReal.ofReal (b/r^(d-2)) ≤ srwGreen y 0 := by
  obtain ⟨c,C,hc,_,h⟩ := green_two_sided hd
  refine ⟨c / 3^(d-2),by positivity,fun r hr y hy ↦ ?_⟩
  refine le_trans ?_ (h y 0).1
  apply ENNReal.ofReal_le_ofReal
  rw [div_div,← mul_pow]
  have hh : dist y 0 ≤ 2*r := hy
  exact div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_left₀
    (by positivity) (by linarith) _)

theorem distant_integer_upper (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Site d) (r : ℕ), 0 < r → 2*(r : ℝ) < dist z 0 →
      Ord.law p d (reachesCube z r) ≤ ENNReal.ofReal (C*(r:ℝ)^(d-4)) * srwGreen 0 z := by
  obtain ⟨a,ha,_,ht⟩ := survival_radius (d := d) p
  obtain ⟨b,hb,hg⟩ := outer_lower (d := d) hd
  refine ⟨a/b,by positivity,fun z r hr hz ↦ ?_⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hB : MeasurableSet {t : Sample d | ENNReal.ofReal r ≤ radius t} :=
    measurableSet_le measurable_const measurable_radius
  let Q := Metric.closedBall (0 : Site d) (2*(r : ℝ))
  have h := descendant_bound p z Q hB (measurable_cube z r) (fun t h ↦ by
    obtain ⟨k,w,hw,_,h'⟩ := cube_first z r hz t h
    exact ⟨k,w,hw,h'⟩)
  have hscale : a / (r : ℝ)^2 = b / (r : ℝ)^(d-2) * (a/b*(r:ℝ)^(d-4)) := by
    rw [show d-2 = d-4+2 by omega,pow_add]
    field_simp
  refine h.trans ((mul_le_mul_right (ht _ hr') _).trans ?_)
  rw [hscale,ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ (ENNReal.ofReal _),
    green_symm 0 z]
  have hq : (0 : Site d) ∈ Q := Metric.mem_closedBall_self (by positivity)
  exact mul_le_mul_right (hit_bound (by omega) z 0 Q hq _ (hg r hr')) _

theorem distant_cube (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ z : Site d, 2*r < dist z 0 →
        ENNReal.ofReal (c*r^(d-4)) * srwGreen 0 z ≤ Ord.law p d (reachesCube z r) ∧
        Ord.law p d (reachesCube z r) ≤ ENNReal.ofReal (C*r^(d-4)) * srwGreen 0 z := by
  obtain ⟨c,hc,hl⟩ := cube_hit_lower p (d := d) hd
  obtain ⟨C,hC,hu⟩ := distant_integer_upper p (d := d) hd
  refine ⟨c,C,hc,hC,fun r hr z hz ↦ ⟨hl _ hr _ (by linarith),?_⟩⟩
  have hf := Nat.floor_le (show 0 ≤ r by linarith)
  refine (measure_mono (integer_radius z r)).trans
    ((hu z _ (Nat.floor_pos.mpr hr) (by linarith)).trans ?_)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hf _) hC.le)) _

theorem two_sided_five (p : CriticalOffspring) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ z : Site 5, 4*(1+r) ≤ dist z 0 →
        ENNReal.ofReal (c*r) * srwGreen 0 z ≤ Ord.law p 5 (reachesCube z r) ∧
        Ord.law p 5 (reachesCube z r) ≤ ENNReal.ofReal (C*r) * srwGreen 0 z := by
  obtain ⟨c,C,hc,hC,h⟩ := distant_cube (d := 5) p le_rfl
  exact ⟨c,C,hc,hC,fun r hr z hz ↦ by simpa using h r hr z (by linarith)⟩

end BRW.Merged.Region
