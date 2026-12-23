module

public import BRW.MergedAnnularLimit
public import BRW.MergedAnnularOscillation

@[expose] public section

/-! The limit theorem for a stabilizing family of early tests, dominated
by a square integrable variable on the original infinite sample.
In particular the successive tests may use different randomizations. -/

noncomputable section
open MeasureTheory Filter LatticeProb
open scoped ENNReal Classical Topology

namespace BRW.Merged.Annular

theorem compare_limit {a e : ℕ → ℝ≥0∞} {b : ℕ → ℕ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    {u : ℝ≥0∞} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (c i)))
    (hc : Tendsto c atTop (𝓝 u)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, ∀ᶠ R in atTop, a R ≤ b i R + e i ∧ b i R ≤ a R + e i) :
    Tendsto a atTop (𝓝 u) := by
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · obtain ⟨y,hxy,hy⟩ := exists_between hx
    have ht : Tendsto (fun i ↦ x + e i) atTop (𝓝 x) := by
      simpa only [add_zero] using he.const_add x
    obtain ⟨i,h₁,h₂⟩ := ((ht.eventually_lt_const hxy).and (hc.eventually_const_lt hy)).exists
    filter_upwards [h i,(hb i).eventually_const_lt h₂] with R hR h'
    exact lt_of_not_ge fun hn ↦ (h₁.trans h').not_ge (hR.2.trans (add_le_add_left hn _))
  · have ht : Tendsto (fun i ↦ c i + e i) atTop (𝓝 u) := by
      simpa only [add_zero] using hc.add he
    obtain ⟨i,hi⟩ := (ht.eventually_lt_const hx).exists
    filter_upwards [h i,((hb i).add_const (e i)).eventually_lt_const hi] with R hR h'
    exact hR.1.trans_lt h'

variable {d : ℕ} [NeZero d] {p : CriticalOffspring}
  {F : Sequence d} {V f : SpatialSample d → ℝ≥0∞}

theorem Stable.limit (h : Stable p F V f) (hd : 5 ≤ d) :
    Tendsto (fun R ↦ average p R F) atTop (𝓝 (∫⁻ ω, f ω ∂spatialLaw p d)) := by
  obtain ⟨e,he,hb⟩ := h.error_bound hd
  apply compare_limit (fun i ↦ (h.early i).limit p hd) h.integrals he
  intro i
  filter_upwards [eventually_gt_atTop i] with R hR
  have hr := (Nat.zero_le i).trans_lt hR
  have hh : ∀ᵐ ω ∂spatialLaw p d, ∀ n > R,
      F n ω ≤ F i ω + error F V i ω ∧ F i ω ≤ F n ω + error F V i ω := by
    filter_upwards [h.bound] with ω hω n hn
    by_cases heq : F n ω = F i ω
    · rw [heq]
      exact ⟨le_self_add,le_self_add⟩
    · rw [error,Set.indicator_of_mem (show ω ∈ {ω | ∃ n ≥ i, F n ω ≠ F i ω} from
        ⟨n,(hR.trans hn).le,heq⟩)]
      exact ⟨(hω n).trans le_add_self,(hω i).trans le_add_self⟩
  rw [← average_const p _ hr]
  exact ⟨(average_compare p (h.error_measurable i) hr
      (hh.mono fun _ ha n hn ↦ (ha n hn).1)).trans (add_le_add_right (hb i R hr) _),
    (average_compare p (h.error_measurable i) hr
      (hh.mono fun _ ha n hn ↦ (ha n hn).2)).trans (add_le_add_right (hb i R hr) _)⟩

end BRW.Merged.Annular
