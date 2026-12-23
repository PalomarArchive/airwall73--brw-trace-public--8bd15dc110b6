module

public import BRW.MergedExteriorMean

@[expose] public section

/-! A summable discrete Green identity. Every admissible test is bounded
by one Green kernel, so translation and cancellation are justified even for
noncompactly supported tests. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

theorem translate (hd : 5 ≤ d) (Q : Finset (Site d)) (p : CriticalOffspring) (z a : Site d)
    (v : Site d → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ g z x) :
    HasSum (fun x ↦ v (x+a)*hit Q p x - v x*hit Q p (x-a)) 0 := by
  have hs : Summable (fun x ↦ v (x+a)*hit Q p x) := by
    have h := (to_real hd (hit_finite Q p) (potential_finite Q p hd (z-a))).1
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hv _).1 (hit_nonneg Q p x))
      (fun x ↦ ?_) h
    have he : g z (x+a) = g (z-a) x := by
      rw [g_real hd,g_real hd]
      congr 1
      abel
    exact mul_le_mul_of_nonneg_right ((hv _).2.trans_eq he) (hit_nonneg Q p x)
  have hh := (Equiv.addRight (-a)).hasSum_iff.mpr hs.hasSum
  have he (x : Site d) : Equiv.addRight (-a) x = x-a := (sub_eq_add_neg x a).symm
  simpa only [Function.comp_apply,he,sub_add_cancel,sub_self] using
    hs.hasSum.sub hh

/-- Sum of the discrete skew pairing. -/
theorem duality (hd : 5 ≤ d) (Q : Finset (Site d)) (p : CriticalOffspring) (z : Site d)
    (v : Site d → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ g z x) :
    HasSum (fun x ↦ v x * charge Q p x - (v x - P v x)*hit Q p x) 0 := by
  let f (i : Fin d) (x : Site d) :=
    (v (x+unit i)*hit Q p x - v x*hit Q p (x-unit i)) +
    (v (x-unit i)*hit Q p x - v x*hit Q p (x+unit i))
  have h (i : Fin d) : HasSum (f i) 0 := by
    simpa only [f,← sub_eq_add_neg,sub_neg_eq_add,add_zero] using
      (translate hd Q p z (unit i) v hv).add (translate hd Q p z (-unit i) v hv)
  have ht : HasSum (fun x ↦ (∑ i, f i x)/(2*d)) 0 := by
    simpa only [sum_const_zero,zero_div] using
      (hasSum_sum (s := univ) (fun i _ ↦ h i)).div_const (2*(d:ℝ))
  refine ht.congr_fun fun x ↦ ?_
  rw [charge,← P_hit]
  simp only [P,f,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum]
  ring

end BRW.Merged.Capacity.Exterior
