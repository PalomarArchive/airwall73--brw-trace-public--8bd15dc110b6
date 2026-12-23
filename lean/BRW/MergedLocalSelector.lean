module

public import BRW.MergedBoxUniqueness
public import BRW.MergedWindowLocalized

@[expose] public section

/-! The selectors in (4.6) are themselves local. Conditional equality
for their truncated joint tests follows by finite-measure uniqueness
for observations, with mass bounded by the one possible occurrence. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Cut Five BRW.Merged.Star
open BRW.Cut (terminalSites)
variable [ambientStar : StarDimension]

def region (i : SideCode) (j : EdgeCode) : Region := i.1 ∪ {j.1.1,j.1.2}

theorem reads_joint (i : SideCode) (j : EdgeCode) : Reads (region i j) (jointTest i j) := by
  intro D E A e h
  have hs : side D i = side E i := by
    ext u
    refine and_congr Iff.rfl (exists_congr fun x ↦ ?_)
    exact and_congr_right fun hx ↦ h.stars (u,x) (Finset.mem_union_left _ hx)
  have he : e ∈ selected D j ↔ e ∈ selected E j := by
    by_cases hu : terminalSites e.1 = j.1
    · exact and_congr ((h.restrict Finset.subset_union_right).edge e hu) Iff.rfl
    · simp [selected,hu]
  have hh := and_congr (congrArg (A = ·) hs).to_iff he
  by_cases ha : A = side D i ∧ e ∈ selected D j
  · exact (if_pos ha).trans (if_pos (hh.mp ha)).symm
  · exact (if_neg ha).trans (if_neg (hh.not.mp ha)).symm

theorem joint_le (i : SideCode) (j : EdgeCode) (u : TestInput) : jointTest i j u ≤ 1 := by
  unfold jointTest
  split <;> simp

theorem joint_bounded (p : CriticalOffspring) (i : SideCode) (j : EdgeCode) (t : ℝ) :
    (∫⁻ D, conditionalCutMean (intensity p) (cap t (jointTest i j)) D ∂observationLaw p) < ⊤ := by
  let _ := observation_probability_of_rootNormalized (represents p) (normalized p)
  refine lt_of_le_of_lt (b := ∫⁻ _D, (1 : ℝ≥0∞) ∂observationLaw p) ?_ (by simp)
  apply lintegral_mono_ae
  filter_upwards [occurrence_le_one (represents p) (normalized p) i] with D h
  refine le_trans ?_ h
  apply lintegral_mono
  intro m
  simp only [cap,jointTest,occursTest]
  split_ifs <;> first | exact zero_le | exact le_rfl | tauto

theorem joint_capped (p : CriticalOffspring) (i : SideCode) (j : EdgeCode)
    {t : ℝ} (ht : 0 ≤ t) :
    conditionalCutMean (intensity p) (cap t (jointTest i j)) =ᵐ[observationLaw p]
      conditionalCutMean (intensity p) (paperAverage (cap t (jointTest i j))) := by
  have hm := measurable_jointTest i j
  have h : measurableTest (cap t (jointTest i j)) :=
    Measurable.ite (measurable_out t) measurable_const hm
  exact determined ((represents p).measurable_mean _ h)
    ((represents p).measurable_mean _ (measurableTest_paperAverage h))
    (joint_bounded p i j t)
    (exchange_cylinder p ht hm (joint_le i j) ENNReal.one_ne_top (reads_joint i j))

end BRW.Merged.Ports
