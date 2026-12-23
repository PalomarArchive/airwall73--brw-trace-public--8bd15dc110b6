module

public import BRW.MergedLocalLimit

@[expose] public section

/-! A uniform estimate over all events determined by the ordered tree
through generation j. Earlier extinction is allowed, also at j = 0. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

namespace BRW.Merged.Tree
variable (p : CriticalOffspring)

instance conditioned_probability (n : ℕ) : IsProbabilityMeasure (conditioned p n) := by
  have hh := survival_pos p n
  apply cond_isProbabilityMeasure
  intro hz
  exact hh.ne' (by rw [survival,Measure.real,hz,ENNReal.toReal_zero])

def record (j : ℕ) (a : OffspringField) := parents a (j+1)

theorem record_eq (j : ℕ) (a : OffspringField) :
    record j ⁻¹' {record j a} = config a j := by
  ext b
  rw [Set.mem_preimage,Set.mem_singleton_iff,config_iff]
  constructor
  · intro h w hw
    have he : w ∈ parents b (j+1) ↔ w ∈ parents a (j+1) := Finset.ext_iff.mp h _
    simpa [hw] using he
  · intro h
    ext w
    rw [record,record,mem_parents,mem_parents]
    exact and_congr_right fun hw ↦ h w (Nat.lt_succ_iff.mp hw)

theorem record_atom (j : ℕ) (v : Finset Word) :
    MeasurableSet (record j ⁻¹' {v}) := by
  by_cases hv : v ∈ Set.range (record j)
  · obtain ⟨a,rfl⟩ := hv
    rw [record_eq]
    exact measurable_config _ _
  · have h : record j ⁻¹' {v} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ hv ⟨a,ha⟩
    rw [h]
    exact MeasurableSet.empty

theorem record_event (j : ℕ) (s : Set (Finset Word)) : MeasurableSet (record j ⁻¹' s) := by
  rw [show record j ⁻¹' s = ⋃ v : s, record j ⁻¹' {v.val} by ext; simp]
  exact .iUnion fun _ ↦ record_atom _ _

def ratio (j n : ℕ) := survival p (n-j) / survival p n

theorem ratio_pos (j n : ℕ) : 0 < ratio p j n := div_pos (survival_pos ..) (survival_pos ..)

theorem ratio_limit (j : ℕ) : Tendsto (ratio p j) atTop (𝓝 1) := by
  have hh := factor_limit p j 1
  have he : factor p j 1 = ratio p j := by funext n; simp [factor,ratio]
  simpa only [he,Nat.cast_one] using hh

theorem config_le (a : OffspringField) {j n : ℕ} (h : j ≤ n) :
    (conditioned p n).real (config a j) ≤
      ratio p j n * (kestenLaw p).real (kestenDegree ⁻¹' config a j) := by
  have h₁ : factor p j (tips a j).card n ≤ (tips a j).card * ratio p j n := by
    have hb := one_add_mul_le_pow
      (show -2 ≤ -survival p (n-j) by linarith [survival_le p (n-j)]) (tips a j).card
    simp only [← sub_eq_add_neg,mul_neg] at hb
    rw [factor,ratio,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (survival_pos p n).le
  rw [conditioned_prefix p a h,Measure.real,Measure.real,kesten_mass,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,← measureReal_def]
  exact (mul_le_mul_of_nonneg_left h₁ measureReal_nonneg).trans_eq (by ring)

end BRW.Merged.Tree
