module

public import BRW.MergedGenerating
public import BRW.MergedSpineCylinder

@[expose] public section

/-! Dec23 §1.1. Conditioning on a distant nonempty generation gives
the ordered Kesten genealogy on every fixed finite prefix. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace BRW.Merged.Tree
variable (p : CriticalOffspring)

theorem died_limit : Tendsto (fun n ↦ 1 - survival p n) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (survival_limit p)

theorem survival_ratio :
    Tendsto (fun n ↦ survival p (n+1) / survival p n) atTop (𝓝 1) := by
  refine (meanGeom_limit p (died_limit p) (Eventually.of_forall fun n ↦ (died p n).property)).congr
    (fun n ↦ ?_)
  rw [eq_div_iff (survival_pos p n).ne',survival_succ,← gf_pgf]
  simpa [died] using gf_identity p (died p n).property

theorem survival_shift (j : ℕ) :
    Tendsto (fun n ↦ survival p (n+j) / survival p n) atTop (𝓝 1) := by
  induction j with
  | zero =>
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ ?_
    exact (div_self (survival_pos p n).ne').symm
  | succ j ih =>
    have h := ((survival_ratio p).comp (tendsto_add_atTop_nat j)).mul ih
    rw [one_mul] at h
    apply h.congr
    intro n
    simp only [Function.comp_apply, Nat.add_succ]
    exact div_mul_div_cancel₀ (survival_pos p (n+j)).ne'

def factor (j k n : ℕ) := (1 - (1 - survival p (n-j))^k) / survival p n

theorem factor_limit (j k : ℕ) :
    Tendsto (factor p j k) atTop (𝓝 (k : ℝ)) := by
  have ht : Tendsto (fun n ↦ n - j) atTop atTop := tendsto_atTop.2 fun b ↦
    (eventually_ge_atTop (b+j)).mono fun n hn ↦ by omega
  have h := ((geom_limit (died_limit p) k).div (survival_shift p j) one_ne_zero).comp ht
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop j] with n hn
  change geom (1 - survival p (n-j)) k / (survival p (n-j+j) / survival p (n-j)) = factor p j k n
  rw [Nat.sub_add_cancel hn,factor,div_div_eq_mul_div, geom,show (∑ i ∈ Finset.range k, (1 - survival p (n - j)) ^ i) * survival p (n-j) =
      1 - (1 - survival p (n - j)) ^ k by
    simpa using geom_sum_mul_neg (1 - survival p (n-j)) k]

def conditioned (n : ℕ) := ProbabilityTheory.cond (ordinaryLaw p) (ordinaryReachesHeight n)

theorem conditioned_prefix (a : OffspringField) {j n : ℕ} (h : j ≤ n) :
    (conditioned p n).real (config a j) =
      (ordinaryLaw p).real (config a j) * factor p j (tips a j).card n := by
  have h' := survive_mass p a j (n-j)
  rw [Nat.add_sub_of_le h] at h'
  rw [conditioned,Measure.real,cond_apply (measurable_reach n),
    ENNReal.toReal_mul,ENNReal.toReal_inv,Set.inter_comm,← measureReal_def,← measureReal_def,h']
  unfold factor survival
  ring

theorem conditioned_limit (a : OffspringField) (j : ℕ) :
    Tendsto (fun n ↦ (conditioned p n).real (config a j)) atTop
      (𝓝 ((kestenLaw p).real (kestenDegree ⁻¹' config a j))) := by
  have he : (kestenLaw p).real (kestenDegree ⁻¹' config a j) =
      (ordinaryLaw p).real (config a j) * (tips a j).card := by
    rw [Measure.real,kesten_mass,ENNReal.toReal_mul,ENNReal.toReal_natCast,mul_comm]
    rfl
  rw [he]
  exact ((factor_limit p j (tips a j).card).const_mul _).congr'
    ((eventually_ge_atTop j).mono fun _ h ↦ (conditioned_prefix p a h).symm)

end BRW.Merged.Tree
