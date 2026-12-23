module

public import BRW.ProofOutsideEstimate
public import BRW.EternalInverse
public import BRW.ProofCutIntensity
public import BRW.TransienceOfZhu
public import Batteries.Tactic.OpenPrivate
import all BRW.TransienceOfZhu
import all BRW.ProofOutsideEstimate

@[expose] public section

open LatticeProb MeasureTheory BRW BRW.Cut
open scoped Classical ENNReal

open private forestInverseMoment_of_spatial_bounds measurableTest_inverseBoundary
  from BRW.TransienceOfZhu
open BRW.Cut (farInverse radiusMoment)
open private measurable_ordinaryRadius measurable_radiusMoment from BRW.ProofOutsideEstimate

#print axioms BRW.Cut.visitForestValue_farInverse_le_inverseMass
#print axioms BRW.Cut.visitForestValue_farInverse_le
#print axioms BRW.Cut.radiusMoment_tail_identity
#print axioms BRW.Cut.forestInverseMoment_of_visit_bounds
#print axioms BRW.Cut.lintegral_conditionalFarInverse_le_visits
#print axioms BRW.Cut.crossingPotential_finite_of_visitMoment
#print axioms BRW.Cut.lintegral_conditionalCutMean_of_visitCut
#print axioms forestInverseMoment_of_spatial_bounds
#print axioms BRW.Five.outsideEstimate_proved

noncomputable section
namespace Round10

-- Check the actual upstream estimates without adding an import to either
-- production module. The small-radius estimate uses only total mass one.
private theorem tail (p : CriticalOffspring) : OrdinaryRadiusTail p := by
  obtain ⟨A, hA, _, h⟩ := Ord.survival_radius (d := 5) p
  let B := max 1 A
  have hB : 1 ≤ B := le_max_left _ _
  have hBA : A ≤ B := le_max_right _ _
  refine ⟨4 * B, by positivity, fun r hr ↦ ?_⟩
  change Ord.law p 5 {t | ENNReal.ofReal r ≤ Ord.radius t} ≤ _
  rcases le_total 1 r with hr' | hr'
  · refine (h r hr').trans (ENNReal.ofReal_le_ofReal ?_)
    have hr₀ : 0 < r := zero_lt_one.trans_le hr'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) (by linarith : 1 + r ≤ 2 * r) 2
    calc
      _ ≤ A * (2 * r)^2 := mul_le_mul_of_nonneg_left hs hA.le
      _ = 4 * A * r^2 := by ring
      _ ≤ _ := by gcongr
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (by positivity)]
    nlinarith

theorem moment (p : CriticalOffspring) : VisitForestInverseMoment p :=
  forestInverseMoment_of_visit_bounds (tail p) (reciprocal_visits_bound p)

-- EternalInverse and EternalReroot currently generate the same local instance
-- names. This audit uses the actual inverse bound and takes the visit cutting
-- identity as input. The complementary run is recorded in the work log.
theorem whole_spine (p : CriticalOffspring) (hCut : VisitCutIdentity p) :
    (∫⁻ ω, kestenValue inverseBoundary ω ∂spatialLaw p 5) < ⊤ :=
  (hCut _ measurableTest_inverseBoundary).trans_lt (moment p)

-- The same kernel realizes both conclusions used in Round 11.
theorem step_one (p : CriticalOffspring) (hCut : VisitCutIdentity p) :
    ∃ K : Five.CutIntensity, RepresentsCutIntensity p (Five.observationLaw p) K ∧
      RootNormalized (Five.observationLaw p) K ∧
      (∀ᵐ D ∂Five.observationLaw p, ∀ u, crossingPotential K D u ≠ ⊤) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
        (∫⁻ D, conditionalCutMean K (farInverse s) D ∂Five.observationLaw p) ≤
          ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨K, hDis, hNorm⟩ := exists_cutIntensity_reffree p
  exact ⟨K, hDis, hNorm,
    crossingPotential_finite_of_visitMoment hCut hDis measurableTest_inverseBoundary (moment p),
    lintegral_conditionalFarInverse_le_visits hCut hDis (tail p) (reciprocal_visits_bound p)⟩

#check Round10.moment
#check Round10.whole_spine
#print axioms Round10.moment
#print axioms Round10.whole_spine
#print axioms Round10.step_one

-- A deterministic tree consisting of r steps along the first coordinate.
-- The check below computes all three integrals directly under its point mass.
def ray (r : ℕ) : OrdinarySample :=
  (fun w ↦ if w.length < r then 1 else 0, fun _ ↦ (0, true))

private theorem ray_coord (r : ℕ) (w : List ℕ) (i : Fin 5) :
    position 0 (ray r).2 w i = if i = 0 then (w.length : ℤ) else 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    rw [position_child, Pi.add_apply, ih]
    by_cases hi : i = 0 <;> simp [hi, ray, dirVec]

private theorem ray_dist (r : ℕ) (w : List ℕ) :
    dist (position 0 (ray r).2 w) 0 = w.length := by
  refine le_antisymm ((dist_pi_le_iff (by positivity)).mpr ?_) ?_
  · intro i
    rw [Int.dist_eq', ray_coord]
    split <;> simp
  · simpa [Int.dist_eq', ray_coord] using
      (dist_le_pi_dist (position 0 (ray r).2 w) 0 (0 : Fin 5))

theorem ray_radius (r : ℕ) : ordinaryRadius (ray r) = r := by
  have hbound (w : List ℕ) (hw : w ∈ ordinaryTree (ray r).1) : w.length ≤ r := by
    by_contra! h
    have hbad := hw ⟨r, h⟩
    simp [ray, List.length_take, Nat.min_eq_left h.le] at hbad
  have hfull : List.replicate r (0 : ℕ) ∈ ordinaryTree (ray r).1 := by
    intro i
    have hi : i.val < r := by simpa using i.isLt
    simp [ray, Nat.min_eq_left hi.le, hi]
  unfold ordinaryRadius
  refine le_antisymm (iSup_le fun w ↦ ?_) (le_iSup_of_le (List.replicate r 0) ?_)
  · split_ifs with hw
    · rw [ray_dist, ENNReal.ofReal_natCast]
      exact Nat.cast_le.mpr (hbound w hw)
    · exact bot_le
  · rw [ite_eq_left hfull, ray_dist, List.length_replicate, ENNReal.ofReal_natCast]

/-- For δ_(ray r), return (truncated moment, boundary term, strict tail integral). -/
def parts (r : ℕ) (s : ℝ) : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ :=
  let μ := Measure.dirac (ray r)
  (∫⁻ t, radiusMoment s t ∂μ,
   (1 + ENNReal.ofReal s) * μ {t | ENNReal.ofReal s ≤ ordinaryRadius t},
   ∫⁻ u in Set.Ioi s, μ {t | ENNReal.ofReal u < ordinaryRadius t} ∂volume)

-- Direct evaluation by the point mass and the length of (s,r).
-- No tail formula or auxiliary result from its proof is used here.
theorem parts_eq (r : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    parts r s =
      (if s ≤ r then 1 + (r : ℝ≥0∞) else 0,
       if s ≤ r then 1 + ENNReal.ofReal s else 0,
       ENNReal.ofReal ((r : ℝ) - s)) := by
  have hle : ENNReal.ofReal s ≤ ordinaryRadius (ray r) ↔ s ≤ r := by
    rw [ray_radius, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have htail : (∫⁻ u in Set.Ioi s, Measure.dirac (ray r)
      {t | ENNReal.ofReal u < ordinaryRadius t} ∂volume) =
      ENNReal.ofReal ((r : ℝ) - s) := by
    calc
      _ = ∫⁻ u in Set.Ioi s, (Set.Iio (r : ℝ)).indicator 1 u := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro u hu
        have hlt : ENNReal.ofReal u < ordinaryRadius (ray r) ↔ u < r := by
          rw [ray_radius, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hs.trans hu.le)]
        dsimp only
        rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_ordinaryRadius)]
        simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Iio, hlt, Pi.one_apply]
      _ = _ := by
        rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Set.inter_comm, Set.Ioi_inter_Iio, Real.volume_Ioo]
  unfold parts
  dsimp only
  rw [htail, lintegral_dirac' _ (measurable_radiusMoment s),
    Measure.dirac_apply' _ (measurableSet_le measurable_const measurable_ordinaryRadius)]
  simp only [radiusMoment, Set.indicator, Set.mem_ofPred_eq, hle, Pi.one_apply]
  by_cases h : s ≤ r <;> simp [h, ray_radius]

theorem radius_one :
    parts 1 0 = (2, 1, 1) ∧ parts 1 1 = (2, 2, 0) ∧ parts 1 2 = (0, 0, 0) := by
  norm_num [parts_eq 1 0 le_rfl, parts_eq 1 1 zero_le_one, parts_eq 1 2 (by norm_num)]

theorem radius_two :
    parts 2 0 = (3, 1, 2) ∧ parts 2 1 = (3, 2, 1) ∧ parts 2 2 = (3, 3, 0) ∧
      parts 2 3 = (0, 0, 0) := by
  norm_num [parts_eq 2 0 le_rfl, parts_eq 2 1 zero_le_one, parts_eq 2 2 (by norm_num),
    parts_eq 2 3 (by norm_num)]

#check radius_one
#check radius_two
#print axioms Round10.radius_one
#print axioms Round10.radius_two

end Round10
