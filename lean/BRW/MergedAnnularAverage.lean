module

public import BRW.MergedAnnularPrefix

@[expose] public section

/-! Write the normalized endpoint average as an integral on a single
spatial sample. A comparison uniform in all sufficiently long prefixes
then costs just one factor of the annular weight. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal

namespace BRW.Merged.Annular
open Simplified

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)
abbrev Sequence (d : ℕ) := ℕ → SpatialSample d → ℝ≥0∞

def sample (R : ℕ) (F : Sequence d) (ω : SpatialSample d) :=
  (annulusGreen R (0 : Site d))⁻¹ * ∑ z ∈ spineAnnulus d R,
    ∑' k, (atTime (1+k) z).indicator (F (1+k)) ω

def average (R : ℕ) (F : Sequence d) := ∫⁻ ω, sample R F ω ∂spatialLaw p d

theorem measurable_sample {F : Sequence d} (h : ∀ n, Measurable (F n)) (R : ℕ) :
    Measurable (sample R F) := measurable_const.mul (Finset.measurable_sum _ fun z _ ↦
      Measurable.tsum fun k ↦ (h (1+k)).indicator (measurable_time _ _))

theorem average_eq {F : Sequence d} (h : ∀ n, Measurable (F n)) (R : ℕ) :
    average p R F = (annulusGreen R (0 : Site d))⁻¹ * ∑ z ∈ spineAnnulus d R,
      ∑' n : ℕ, ∫⁻ ω in atTime (n+1) z, F (n+1) ω ∂spatialLaw p d := by
  have hm z k : Measurable ((atTime (1+k) z).indicator (F (1+k))) :=
    (h (1+k)).indicator (measurable_time _ _)
  unfold average sample
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun z _ ↦ Measurable.tsum (hm z)),
    lintegral_finsetSum _ fun z _ ↦ Measurable.tsum (hm z)]
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  rw [lintegral_tsum (f := fun k ↦ (atTime (1+k) z).indicator (F (1+k)))
    (fun k ↦ (hm z k).aemeasurable)]
  exact tsum_congr fun k ↦ by rw [lintegral_indicator (measurable_time _ _),Nat.add_comm 1]

theorem sample_const (g : SpatialSample d → ℝ≥0∞) {R : ℕ} (hr : 1 ≤ R) (ω : SpatialSample d) :
    sample R (fun _ ↦ g) ω = weight R ω * g ω := by
  rw [sample,weight,shift_visits 1 hr,mul_assoc,sum_mul]
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun k ↦ by simp [Set.indicator_apply,ite_mul]

theorem average_const (g : SpatialSample d → ℝ≥0∞) {R : ℕ} (hr : 1 ≤ R) :
    average p R (fun _ ↦ g) = ∫⁻ ω, weight R ω * g ω ∂spatialLaw p d :=
  lintegral_congr (sample_const g hr)

theorem sample_compare {F G : Sequence d} {R : ℕ} {ω : SpatialSample d}
    {e : SpatialSample d → ℝ≥0∞} (hr : 1 ≤ R)
    (h : ∀ n > R, F n ω ≤ G n ω + e ω) :
    sample R F ω ≤ sample R G ω + weight R ω * e ω := by
  rw [← sample_const e hr]
  unfold sample
  rw [← mul_add,← sum_add_distrib]
  apply mul_le_mul_right
  refine sum_le_sum fun z hz ↦ ?_
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases ha : ω ∈ atTime (1+k) z
  · have hl : R < 1+k := lt_of_not_ge fun hn ↦
      outside_early hn ω ((show spatialSpine 0 ω (1+k) = z from ha).symm ▸ hz)
    simpa only [Set.indicator_of_mem ha] using h (1+k) hl
  · simp [Set.indicator_of_notMem ha]

theorem average_compare {F G : Sequence d} {R : ℕ} {e : SpatialSample d → ℝ≥0∞}
    (he : Measurable e) (hr : 1 ≤ R)
    (h : ∀ᵐ ω ∂spatialLaw p d, ∀ n > R, F n ω ≤ G n ω + e ω) :
    average p R F ≤ average p R G + ∫⁻ ω, weight R ω * e ω ∂spatialLaw p d := by
  rw [average,average,← lintegral_add_right _ (show Measurable (fun ω ↦ weight R ω * e ω) from
    (measurable_weight R).mul he)]
  exact lintegral_mono_ae (h.mono fun _ hω ↦ sample_compare hr hω)

end BRW.Merged.Annular
