module

public import BRW.MergedGenealogyEvents

@[expose] public section

/-! Total variation at any fixed level. The uniform error is bounded
by the explicit ratio q_(n-j) / q_n minus one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

namespace BRW.Merged.Tree
variable (p : CriticalOffspring) {j n : ℕ}

theorem event_le (h : j ≤ n) (s : Set (Finset Word)) :
    (conditioned p n).real (record j ⁻¹' s) ≤
      ratio p j n * (kestenLaw p).real (kestenDegree ⁻¹' (record j ⁻¹' s)) := by
  let f (v : s) := record j ⁻¹' {v.val}
  have hm v : MeasurableSet (f v) := record_atom _ _
  have he : record j ⁻¹' s = ⋃ v : s, f v := by ext; simp [f]
  have hd : Pairwise fun v w ↦ Disjoint (f v) (f w) :=
    fun v w hn ↦ Set.disjoint_left.mpr fun a hv hw ↦ hn
      (Subtype.ext ((show record j a = v.val from hv).symm.trans hw))
  have hk : Measurable kestenDegree := Measurable.of_eval measurable_kestenDegree
  have h₁ (v : s) : conditioned p n (f v) ≤
      ENNReal.ofReal (ratio p j n) * kestenLaw p (kestenDegree ⁻¹' f v) := by
    by_cases hv : v.val ∈ Set.range (record j)
    · obtain ⟨a,ha⟩ := hv
      rw [show f v = config a j by unfold f; rw [← ha,record_eq]]
      have hf := ENNReal.ofReal_le_ofReal (config_le p a h)
      rwa [ENNReal.ofReal_mul (ratio_pos ..).le,ofReal_measureReal (measure_ne_top _ _),
        ofReal_measureReal (measure_ne_top _ _)] at hf
    · have hz : f v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ hv ⟨a,ha⟩
      simp [hz]
  have hb : conditioned p n (record j ⁻¹' s) ≤
      ENNReal.ofReal (ratio p j n) * kestenLaw p (kestenDegree ⁻¹' (record j ⁻¹' s)) := by
    rw [he,Set.preimage_iUnion,measure_iUnion hd hm,
      measure_iUnion (fun i l hil ↦ Disjoint.preimage _ (hd hil)) (fun i ↦ hk (hm i)),
      ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum h₁
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (ratio_pos ..).le] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hb

theorem uniform_error (h : j ≤ n) (s : Set (Finset Word)) :
    |(conditioned p n).real (record j ⁻¹' s) -
       (kestenLaw p).real (kestenDegree ⁻¹' (record j ⁻¹' s))| ≤ ratio p j n - 1 := by
  have hu : 1 ≤ ratio p j n :=
    (one_le_div (survival_pos p n)).mpr (survival_antitone p (Nat.sub_le ..))
  have hp := event_le p h s
  have hn := event_le p h sᶜ
  have hk : Measurable kestenDegree := Measurable.of_eval measurable_kestenDegree
  rw [Set.preimage_compl,Set.preimage_compl,probReal_compl_eq_one_sub (record_event j s),
    probReal_compl_eq_one_sub (hk (record_event j s))] at hn
  have hr : 0 ≤ (kestenLaw p).real (kestenDegree ⁻¹' (record j ⁻¹' s)) := measureReal_nonneg
  have hr' : (kestenLaw p).real (kestenDegree ⁻¹' (record j ⁻¹' s)) ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem survival_totalVariation (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Set (Finset Word),
      |(conditioned p n).real (record j ⁻¹' s) -
        (kestenLaw p).real (kestenDegree ⁻¹' (record j ⁻¹' s))| < ε := by
  filter_upwards [eventually_ge_atTop j,
    (ratio_limit p j).eventually_lt_const (show 1 < 1 + ε by linarith)] with n hn hu s
  exact (uniform_error p hn s).trans_lt (by linarith)

end BRW.Merged.Tree
