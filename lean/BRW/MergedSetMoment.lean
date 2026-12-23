module

public import BRW.MergedSetVisits
import all BRW.OrdinaryPoint

@[expose] public section

/-! The last common ancestor estimate with all visits to a finite set
counted together. Only the second offspring moment enters. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Region
open BRW.Ord
open BRW.Ord (truncVisits branches Branches childSample step potential)
open private branches_law lintegral_childSum lintegral_childSum_sq step_mono potential_eq
  from BRW.OrdinaryPoint

variable {d : ℕ} [NeZero d] (Q : Finset (Site d)) (p : CriticalOffspring)

private theorem square_step (n : ℕ) (x : Site d) :
    square Q p (n+1) x ≤ (1 + p.variance) * g Q x ^ 2 + step (square Q p n) x := by
  let H := beginAt Q n x
  let F (k : ℕ) (t : ℕ → Sample d) := ∑ j ∈ range k, H (t j)
  let S := (fun q : Branches d ↦ F q.1 q.2) ∘ branches
  let b := initial Q x
  let a := ∫⁻ t, H t ∂law p d
  have hH : Measurable H := measurable_beginAt Q n x
  have hS : Measurable S := by
    have hf : Measurable (fun q : Branches d ↦ F q.1 q.2) :=
      measurable_from_prod_countable_right fun k ↦
        (range k).measurable_sum (fun j _ ↦ hH.comp (measurable_pi_apply j))
    exact hf.comp (branches_law p).measurable
  have he (t) : early Q (n+1) x t = b + S t := early_split Q n x t
  have h₁ : (∫⁻ t, S t ∂law p d) = a := lintegral_childSum p H hH
  have h₂ : (∫⁻ t, S t ^ 2 ∂law p d) =
      step (square Q p n) x + p.variance * a^2 :=
    (lintegral_childSum_sq p H hH).trans (congrArg (· + p.variance * a^2)
      (shifted_square Q p n x))
  have hle : b + a ≤ g Q x := by
    rw [← count_mean Q p,← h₁]
    have hb : (∫⁻ _ : Sample d, b ∂law p d) = b := by simp
    conv_lhs => lhs; rw [← hb]
    rw [← lintegral_add_left measurable_const]
    refine lintegral_mono fun t ↦ ?_
    rw [← he,← early_limit]
    exact le_iSup (fun m ↦ early Q m x t) (n+1)
  calc
    _ = b^2 + 2*b*a + (step (square Q p n) x + p.variance * a^2) := by
      conv_lhs => unfold square
      simp_rw [he,add_sq]
      rw [lintegral_add_left (f := fun t : Sample d ↦ b^2 + 2*b*S t)
          (measurable_const.add (measurable_const.mul hS)) (fun t ↦ S t ^ 2),
        lintegral_add_left (f := fun _ : Sample d ↦ b^2) measurable_const (fun t ↦ 2*b*S t),
        lintegral_const,measure_univ,mul_one,lintegral_const_mul (f := S) _ hS,h₁,h₂]
    _ = b^2 + 2*b*a + p.variance * a^2 + step (square Q p n) x := by ac_rfl
    _ ≤ (b+a)^2 + p.variance * a^2 + step (square Q p n) x := by
      rw [add_sq b a]
      exact add_le_add (add_le_add le_self_add le_rfl) le_rfl
    _ ≤ _ := by
      rw [add_mul,one_mul]
      exact add_le_add (add_le_add (pow_le_pow_left' hle _)
        (mul_le_mul_right (pow_le_pow_left' (le_add_self.trans hle) _) _)) le_rfl

theorem set_second (x : Site d) :
    (∫⁻ t, count Q x t ^ 2 ∂law p d) ≤
      (1+p.variance) * ∑' u, srwGreen x u * (g Q u)^2 := by
  let f := fun u ↦ (1+p.variance) * g Q u ^ 2
  have hi (n : ℕ) (v : Site d) : square Q p n v ≤ potential f v := by
    induction n generalizing v with
    | zero => simp [square,early,truncVisits,localTime]
    | succ n ih =>
      rw [potential_eq]
      exact (square_step Q p n v).trans (add_le_add le_rfl (step_mono ih v))
  have hm : Monotone (fun n t ↦ early Q n x t ^ 2) :=
    fun _ _ h t ↦ pow_le_pow_left' (early_mono Q x h t) 2
  have he (t) : count Q x t ^ 2 = ⨆ n, early Q n x t ^ 2 := by
    rw [← early_limit, ENNReal.iSup_pow]
  simp_rw [he]
  rw [lintegral_iSup (fun n ↦ (measurable_early Q n x).pow_const 2) hm]
  refine le_trans (iSup_le (fun n ↦ hi n x)) ?_
  rw [potential,← ENNReal.tsum_mul_left]
  exact le_of_eq (tsum_congr fun u ↦ mul_left_comm ..)

theorem set_cs (x : Site d) :
    g Q x ^ 2 ≤ law p d {t | 0 < count Q x t} * (∫⁻ t, count Q x t ^ 2 ∂law p d) := by
  let μ := law p d
  let E := {t | 0 < count Q x t}
  let f := E.indicator (fun _ : Sample d ↦ (1 : ℝ≥0∞))
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_count Q x)
  have hm : Measurable f := measurable_const.indicator hE
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (f := count Q x) (g := f)
    (measurable_count Q x).aemeasurable hm.aemeasurable
  have hfg (t : Sample d) : (count Q x * f) t = count Q x t := by
    by_cases ht : t ∈ E
    · simp [f,ht]
    · have hz : count Q x t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
      simp [hz]
  have hf (t : Sample d) : f t ^ (2 : ℕ) = f t := by
    by_cases ht : t ∈ E <;> simp [f,ht]
  have hmass : (∫⁻ t, f t ∂μ) = μ E := lintegral_indicator_one hE
  have hpow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := ENNReal.rpow_natCast a 2
  simp only [hpow] at h
  simp_rw [hfg,hf,hmass] at h
  have hs := pow_le_pow_left' h 2
  have hsqrt (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul]
    norm_num
  simp only [mul_pow,hsqrt] at hs
  rw [← count_mean Q p,mul_comm]
  exact hs

end BRW.Merged.Region
