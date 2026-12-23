module

public import BRW.OccupationStatement

@[expose] public section

/-! First moments under the concrete joint law. -/

noncomputable section

namespace BRW

open MeasureTheory LatticeProb
open scoped ENNReal

variable {d : ℕ} [NeZero d]

/-- Independence of the genealogy and the steps factors the probability of
seeing a given particle at a given site. Tonelli sums these probabilities. -/
theorem meanLocalTime_eq_address_sum (p : CriticalOffspring) (y v : Site d) :
    meanLocalTime p y v = ∑' w : List ℕ,
      kestenLaw p {ω | w ∈ kestenTree ω} * edgeStepLaw d {δ | position y δ w = v} := by
  classical
  let A (w : List ℕ) := {ω : KestenSample | w ∈ kestenTree ω}
  let B (w : List ℕ) := {δ : StepField d | position y δ w = v}
  have hm (w) : MeasurableSet (A w ×ˢ B w) := (measurableSet_mem_kestenTree w).prod
    (measurableSet_eq_fun (measurable_position y w) measurable_const)
  have hexp : meanLocalTime p y v = ∫⁻ ω, ∑' w : List ℕ,
      (A w ×ˢ B w).indicator (1 : SpatialSample d → ℝ≥0∞) ω ∂spatialLaw p d := by
    unfold meanLocalTime particleLocalTime localTime
    apply lintegral_congr
    intro ω
    apply tsum_congr
    intro w
    simp [A, B, Set.indicator_apply, Set.mem_prod]
  rw [hexp]
  rw [lintegral_tsum fun w ↦ (measurable_one.indicator (hm w)).aemeasurable]
  exact tsum_congr fun w ↦ (lintegral_indicator_one (hm w)).trans (Measure.prod_prod _ _)

/-- Regroup the address sum by generation and substitute the two independent
marginals. The assumptions specify exactly the inputs from genealogy and walk. -/
theorem meanLocalTime_eq_time_sum_of_marginals (p : CriticalOffspring) (y v : Site d)
    (hgen : ∀ n : ℕ,
      (∑' w : {w : List ℕ // w.length = n}, kestenLaw p {ω | w.val ∈ kestenTree ω}) =
        1 + (n : ℝ≥0∞) * p.variance)
    (hwalk : ∀ w : List ℕ, edgeStepLaw d {δ | position y δ w = v} = srwMass w.length y v) :
    meanLocalTime p y v = ∑' n : ℕ, (1 + (n : ℝ≥0∞) * p.variance) * srwMass n y v := by
  rw [meanLocalTime_eq_address_sum]
  simp_rw [hwalk]
  let F := fun w : List ℕ ↦ kestenLaw p {ω | w ∈ kestenTree ω} * srwMass w.length y v
  calc
    ∑' w : List ℕ, F w =
        ∑' q : (n : ℕ) × {w : List ℕ // w.length = n}, F q.2.val :=
      ((Equiv.sigmaFiberEquiv List.length).tsum_eq F).symm
    _ = ∑' n : ℕ, ∑' w : {w : List ℕ // w.length = n}, F w.val := ENNReal.tsum_sigma' _
    _ = _ := by
      apply tsum_congr
      intro n
      rw [← hgen, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun w ↦ by simp only [F, w.property]

/-- Algebraic form of the occupation identity, once the generation sum is known. -/
theorem occupation_kernel_identity (a : ℝ≥0∞) (y v : Site d) :
    (∑' n : ℕ, (1 + (n : ℝ≥0∞) * a) * srwMass n y v) =
      BRW.srwGreen y v + a * srwGPG y v := by
  simp only [add_mul, one_mul, ENNReal.tsum_add, BRW.srwGreen, srwGPG_eq_time_sum,
    ← ENNReal.tsum_mul_left]
  exact congrArg (_ + ·) (tsum_congr fun n ↦ by ac_rfl)

/-- Sum a pointwise first moment bound over a lattice cube. -/
theorem mean_cube_bound (p : CriticalOffspring) (A B : ℝ) (hA : 0 ≤ A)
    (hsite : ∀ y v : Site d, meanLocalTime p y v ≤
      ENNReal.ofReal (A * (1 + dist y v) ^ ((4 : ℝ) - d)))
    (hgeom : ∀ (y z : Site d) (r : ℝ), 1 ≤ r →
      (∑ v ∈ latticeCube z r, (1 + dist y v) ^ ((4 : ℝ) - d)) ≤ B * r ^ 4)
    (y z : Site d) (r : ℝ) (hr : 1 ≤ r) :
    (∫⁻ ω, ∑ v ∈ latticeCube z r, particleLocalTime y ω v ∂spatialLaw p d) ≤
      ENNReal.ofReal ((A*B) * r ^ 4) := by
  rw [lintegral_finsetSum _ fun v _ ↦ measurable_particleLocalTime y v]
  calc
    _ ≤ ∑ v ∈ latticeCube z r, ENNReal.ofReal (A * (1 + dist y v) ^ ((4 : ℝ) - d)) :=
      Finset.sum_le_sum fun v _ ↦ hsite y v
    _ = ENNReal.ofReal (A * ∑ v ∈ latticeCube z r, (1 + dist y v) ^ ((4 : ℝ) - d)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgeom y z r hr) hA)

/-- Assemble the two bounds with a single constant and deduce almost-sure
finiteness at all lattice sites on the same event. -/
theorem meanOccupation_of_estimates (p : CriticalOffspring)
    (hid : ∀ y v : Site d, meanLocalTime p y v = BRW.srwGreen y v + p.variance * srwGPG y v)
    (hpoint : 4 < d → ∃ A : ℝ, 0 < A ∧ ∀ y v : Site d, meanLocalTime p y v ≤
      ENNReal.ofReal (A * (1 + dist y v) ^ ((4 : ℝ) - d)))
    (hsum : 4 < d → ∃ B : ℝ, 0 < B ∧ ∀ (y z : Site d) (r : ℝ), 1 ≤ r →
      (∑ v ∈ latticeCube z r, (1 + dist y v) ^ ((4 : ℝ) - d)) ≤ B * r ^ 4) :
    MeanOccupationStatement p d := by
  intro hd
  obtain ⟨A, hA, hsite⟩ := hpoint hd
  obtain ⟨B, _, hgeom⟩ := hsum hd
  refine ⟨hid, ⟨max A (A*B), hA.trans_le (le_max_left _ _), ?_, ?_⟩, ?_⟩
  · intro y v
    exact (hsite y v).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro y z r hr
    exact (mean_cube_bound p A B hA.le hsite hgeom y z r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · exact fun y ↦ localTimes_finite_ae p y fun v ↦ (hsite y v).trans_lt ENNReal.ofReal_lt_top

end BRW
