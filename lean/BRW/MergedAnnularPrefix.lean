module

public import BRW.MergedAnnularWeight
public import BRW.MergedDensityLimit
import all BRW.SimplifiedFiniteSpine
import all BRW.SimplifiedAnnulus

@[expose] public section

/-! The prefix law also when the genealogy is already known. The
section at a fixed genealogy need only depend on the truncated spatial
record. This permits summation over a countable chart decomposition. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal

namespace BRW.Merged.Annular
open Simplified
open private prefix_endpoint_section measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open private prefix_site_in_cube from BRW.SimplifiedAnnulus

variable {d : ℕ} [NeZero d]

def sectionSpace (g : KestenSample) (i : ℕ) : MeasurableSpace (StepField d) :=
  MeasurableSpace.comap (fun δ ↦ truncateSpine i (g,δ)) inferInstance

structure Early (i : ℕ) (f : SpatialSample d → ℝ≥0∞) : Prop where
  measurable : Measurable f
  sections : ∀ g, Measurable[sectionSpace g i] (fun δ ↦ f (g,δ))

variable {i : ℕ} {f : SpatialSample d → ℝ≥0∞} (p : CriticalOffspring)

def atTime (i : ℕ) (x : Site d) := {ω : SpatialSample d | spatialSpine 0 ω i = x}

omit [NeZero d] in
theorem measurable_time (i : ℕ) (x : Site d) : MeasurableSet (atTime i x) :=
  measurableSet_endpoint i x

theorem Early.probability (h : Early i f) (x z : Site d) (k : ℕ)
    {U : Set ℝ≥0∞} (hU : MeasurableSet U) :
    spatialLaw p d ((f ⁻¹' U ∩ atTime i x) ∩ atTime (i+k) z) =
      spatialLaw p d (f ⁻¹' U ∩ atTime i x) * srwMass k x z := by
  have hE := (h.measurable hU).inter (measurable_time i x)
  rw [spatialLaw,Measure.prod_apply (hE.inter (measurable_time _ z)),
    Measure.prod_apply hE,← lintegral_mul_const' (srwMass k x z) _
      (by rw [srwMass_eq_srwHeat]; exact ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro g
  obtain ⟨S,hS,he⟩ := h.sections g hU
  have hh : Prod.mk g ⁻¹' (f ⁻¹' U) =
      (fun δ : StepField d ↦ truncateSpine i (g,δ)) ⁻¹' S := he.symm
  simp only [Set.preimage_inter,hh]
  exact prefix_endpoint_section g i k S hS x z

theorem Early.order_two (h : Early i f) (x z : Site d) (k : ℕ) :
    (∫⁻ ω in atTime i x ∩ atTime (i+k) z, f ω ∂spatialLaw p d) =
      srwMass k x z * ∫⁻ ω in atTime i x, f ω ∂spatialLaw p d := by
  let μ := spatialLaw p d
  have he : (μ.restrict (atTime i x ∩ atTime (i+k) z)).map f =
      srwMass k x z • (μ.restrict (atTime i x)).map f := by
    ext U hU
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply h.measurable hU,
      Measure.map_apply h.measurable hU,Measure.restrict_apply (h.measurable hU),
      Measure.restrict_apply (h.measurable hU),← Set.inter_assoc,mul_comm]
    exact h.probability p x z k hU
  have hi := congrArg (fun ν ↦ ∫⁻ a : ℝ≥0∞, a ∂ν) he
  rwa [lintegral_smul_measure,lintegral_map (show Measurable (fun a : ℝ≥0∞ ↦ a) from measurable_id) h.measurable,
    lintegral_map (show Measurable (fun a : ℝ≥0∞ ↦ a) from measurable_id) h.measurable,smul_eq_mul] at hi

theorem outside_early {n R : ℕ} (hn : n ≤ R) (ω : SpatialSample d) :
    spatialSpine 0 ω n ∉ spineAnnulus d R := by
  intro he
  exact (mem_sdiff.mp he).2 ((mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
    (((mem_latticeCube_iff_dist_le _ _ (by positivity)).mp (prefix_site_in_cube ω n)).trans
      (Nat.cast_le.mpr hn)))

theorem shift_visits (i : ℕ) {R : ℕ} (hi : i ≤ R) (ω : SpatialSample d) :
    visits (spineAnnulus d R) ω =
      ∑ z ∈ spineAnnulus d R, ∑' k, (atTime (i+k) z).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  let Q := spineAnnulus d R
  let a (n) := (Q : Set (Site d)).indicator (1 : Site d → ℝ≥0∞) (spatialSpine 0 ω n)
  have ht : (∑' k, a (i+k)) = ∑' n, a n := by
    apply (show Function.Injective (fun k : ℕ ↦ i+k) from fun _ _ ↦ Nat.add_left_cancel).tsum_eq
    intro n hn
    by_cases h : i ≤ n
    · exact ⟨n-i,Nat.add_sub_of_le h⟩
    exact (hn (Set.indicator_of_notMem (outside_early ((le_of_not_ge h).trans hi) ω) _)).elim
  change (∑' n, a n) = _
  rw [← ht,← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  exact tsum_congr fun k ↦ by simp [a,Q,atTime,Set.indicator_apply]

theorem Early.slice (h : Early i f) (x : Site d) {R : ℕ} (hi : i ≤ R) :
    (∫⁻ ω in atTime i x, weight R ω * f ω ∂spatialLaw p d) =
      ((annulusGreen R (0 : Site d))⁻¹ * annulusGreen R x) *
        ∫⁻ ω in atTime i x, f ω ∂spatialLaw p d := by
  have he (ω : SpatialSample d) : weight R ω * f ω =
      (annulusGreen R (0 : Site d))⁻¹ * ∑ z ∈ spineAnnulus d R,
        ∑' k, (atTime (i+k) z).indicator f ω := by
    rw [weight,shift_visits i hi,mul_assoc,sum_mul]
    congr 1
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun k ↦ by simp [Set.indicator_apply,ite_mul]
  have hm (z : Site d) (k) : Measurable ((atTime (i+k) z).indicator f) :=
    h.measurable.indicator (measurable_time _ _)
  simp_rw [he]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun z _ ↦ Measurable.tsum (hm z)),
    lintegral_finsetSum _ (fun z _ ↦ Measurable.tsum (hm z)),mul_assoc,
    show annulusGreen R x = ∑ z ∈ spineAnnulus d R, srwGreen x z from rfl,sum_mul]
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  rw [lintegral_tsum (f := fun k ↦ (atTime (i+k) z).indicator f)
    (fun k ↦ (hm z k).aemeasurable),srwGreen,← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator (measurable_time _ _),Measure.restrict_restrict
    (measurable_time _ _),Set.inter_comm]
  exact h.order_two p x z k

end BRW.Merged.Annular
