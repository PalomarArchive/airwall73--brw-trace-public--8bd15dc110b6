module

public import BRW.SimplifiedShellVisits
import all BRW.SimplifiedFiniteSpine
import all BRW.ProofTelescopeEstimate

@[expose] public section

/-! The ordered-time Green bound for all integer moments of the spatial spine
used on the exceptional event in Proposition 5.3. -/

noncomputable section
open MeasureTheory LatticeProb Finset Filter
open scoped ENNReal Classical Topology

namespace BRW.Simplified
open private measurableSet_endpoint measurable_prefixEvent preimage_prefix from BRW.SimplifiedFiniteSpine
open private measurable_spatialSpine from BRW.ProofTelescopeEstimate

set_option maxHeartbeats 650000 in
/-- Ordering the first of k+1 time indices, with ties allowed, gives the
factor k+1 and the k-th power of the remaining tail. -/
theorem occupation_power_le (a : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' n, a n)^(k+1) ≤ (k+1 : ℕ) * ∑' n, a n * (∑' j, a (n+j))^k := by
  have algebra (x y : ℝ≥0∞) (j : ℕ) :
      (x+y)^(j+1) ≤ y^(j+1) + (j+1 : ℕ)*x*(x+y)^j := by
    induction j with
    | zero => simp [add_comm]
    | succ j ih =>
      calc
        (x+y)^(j+1+1) = x*(x+y)^(j+1) + y*(x+y)^(j+1) := by rw [pow_succ _ (j+1)]; ring
        _ ≤ x*(x+y)^(j+1) + y*(y^(j+1)+(j+1 : ℕ)*x*(x+y)^j) := by gcongr
        _ ≤ y^(j+1+1) + (x*(x+y)^(j+1) + ((j+1 : ℕ)*x*(x+y)^j)*(x+y)) := by
          rw [mul_add,pow_succ _ (j+1)]
          calc
            _ = y^(j+1)*y + (x*(x+y)^(j+1) + ((j+1 : ℕ)*x*(x+y)^j)*y) := by ring
            _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le
        _ = _ := by push_cast; ring
  have hl (N l : ℕ) : (∑ n ∈ range N, a (l+n))^(k+1) ≤
      (k+1 : ℕ)*∑' n, a (l+n)*(∑' j, a (l+n+j))^k := by
    induction N generalizing l with
    | zero => simp
    | succ N ih =>
      let v (n : ℕ) := a (l+n)*(∑' j : ℕ, a (l+n+j))^k
      change _ ≤ (k+1 : ℕ) * ∑' n, v n
      have hv : (∑' n, v n) = v 0 + ∑' n, v (n+1) := tsum_eq_zero_add' (f := v) ENNReal.summable
      rw [sum_range_succ' (fun n : ℕ ↦ a (l+n)),hv]
      dsimp only [v]
      simp only [Nat.add_zero]
      let u := ∑ n ∈ range N, a (l+(n+1))
      have htail : u^(k+1) ≤ (k+1 : ℕ)*∑' n, a (l+(n+1))*(∑' j, a (l+(n+1)+j))^k := by
        simpa only [u,Nat.add_right_comm l 1,Nat.add_assoc,Nat.add_comm 1] using ih (l+1)
      have hsum : a l + u ≤ ∑' j, a (l+j) := by
        rw [tsum_eq_zero_add' (f := fun j : ℕ ↦ a (l+j)) ENNReal.summable]
        simpa only [Nat.add_zero] using add_le_add_right (ENNReal.sum_le_tsum (f := fun n : ℕ ↦ a (l+(n+1))) (range N)) (a l)
      calc
        (u+a l)^(k+1) = (a l+u)^(k+1) := by rw [add_comm]
        _ ≤ _ := algebra _ _ k
        _ ≤ _ := add_le_add htail (mul_le_mul_right (pow_le_pow_left' hsum k) _)
        _ = _ := by ring
  have hlim := (ENNReal.continuous_pow (k+1)).continuousAt.tendsto.comp (ENNReal.summable (f := a)).hasSum.tendsto_sum_nat
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro N
  change (∑ n ∈ range N, a n)^(k+1) ≤ _
  simpa only [Nat.zero_add] using hl N 0

/-- Visits to a finite box at times i and later. -/
def spineVisitTail (Q : Finset (Site 5)) (i : ℕ) (ω : SpatialSample 5) : ℝ≥0∞ :=
  ∑' j, (Q : Set (Site 5)).indicator 1 (spatialSpine 0 ω (i+j))

/-- The tail visit count is measurable for every deterministic starting time. -/
theorem measurable_spineVisitTail (Q : Finset (Site 5)) (i : ℕ) : Measurable (spineVisitTail Q i) :=
  Measurable.tsum fun j ↦ (measurable_one.indicator Q.measurableSet).comp (measurable_spatialSpine (i+j))

/-- Moment bound on every observed prefix event ending at x. Iterating the
prefix endpoint Markov identity gives a factorial times the uniform Green mass. -/
theorem spineVisitTail_moment (p : CriticalOffspring) (Q : Finset (Site 5)) (D : ℝ≥0∞)
    (hD : ∀ x : Site 5, ∑ y ∈ Q, srwGreen x y ≤ D) (k i : ℕ)
    (S : Set (SpineRecord 5)) (hS : MeasurableSet S) (x : Site 5) :
    let E := {ω : SpatialSample 5 | truncateSpine i ω ∈ S ∧ spatialSpine 0 ω i = x}
    (∫⁻ ω in E, spineVisitTail Q i ω^k ∂spatialLaw p 5) ≤ k.factorial * D^k * spatialLaw p 5 E := by
  induction k generalizing i S x with
  | zero => simp
  | succ k ih =>
    let μ := spatialLaw p 5
    let E := {ω : SpatialSample 5 | truncateSpine i ω ∈ S ∧ spatialSpine 0 ω i = x}
    let V (j : ℕ) := spineVisitTail Q (i+j)
    let H (j : ℕ) (y : Site 5) := {ω : SpatialSample 5 | spatialSpine 0 ω (i+j) = y}
    let A (j : ℕ) (ω : SpatialSample 5) := (Q : Set (Site 5)).indicator (1 : Site 5 → ℝ≥0∞) (spatialSpine 0 ω (i+j))
    have hA j : Measurable (A j) := (measurable_one.indicator Q.measurableSet).comp (measurable_spatialSpine (i+j))
    have hV j : Measurable (V j) := measurable_spineVisitTail _ _
    have hp (ω : SpatialSample 5) : spineVisitTail Q i ω^(k+1) ≤
        (k+1 : ℕ) * ∑' j, A j ω * (V j ω)^k := by
      simpa only [V,A,spineVisitTail,Nat.add_assoc] using occupation_power_le (fun j ↦ A j ω) k
    let B : ℝ≥0∞ := k.factorial*D^k
    have hterm (j : ℕ) : (∫⁻ ω in E, A j ω * (V j ω)^k ∂μ) ≤
        (B*μ E) * ∑ y ∈ Q, srwMass j x y := by
      have he (ω : SpatialSample 5) : A j ω * (V j ω)^k =
          ∑ y ∈ Q, (H j y).indicator (fun q ↦ (V j q)^k) ω := by
        by_cases h : spatialSpine 0 ω (i+j) ∈ Q <;> simp [A,H,Set.indicator_apply,h,eq_comm]
      have hI : (∫⁻ ω in E, A j ω * (V j ω)^k ∂μ) =
          ∑ y ∈ Q, ∫⁻ ω in H j y ∩ E, (V j ω)^k ∂μ := by
        rw [lintegral_congr he,lintegral_finsetSum _ (fun y _ ↦ ((hV j).pow_const k).indicator (measurableSet_endpoint _ _))]
        exact sum_congr rfl fun y _ ↦ by rw [lintegral_indicator (show MeasurableSet (H j y) from measurableSet_endpoint _ _),
          Measure.restrict_restrict (show MeasurableSet (H j y) from measurableSet_endpoint _ _)]
      rw [hI]
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      have hE : {ω : SpatialSample 5 | truncateSpine (i+j) ω ∈ prefixEvent i S x ∧ spatialSpine 0 ω (i+j) = y} = E ∩ H j y := by
        change (truncateSpine (i+j) ⁻¹' prefixEvent i S x) ∩ H j y = _
        rw [preimage_prefix (Nat.le_add_right i j)]
      have h := ih (i+j) (prefixEvent i S x) (measurable_prefixEvent i hS x) y
      rw [hE] at h
      rw [Set.inter_comm (H j y) E]
      apply h.trans
      rw [show μ (E ∩ H j y) = μ E * srwMass j x y from prefix_endpoint_mass p i j S hS x y]
      dsimp only [B]; simp only [mul_assoc,le_refl]
    calc
      _ ≤ _ := lintegral_mono hp
      _ = (k+1 : ℕ)*∑' j, ∫⁻ ω in E, A j ω*(V j ω)^k ∂μ := by
        rw [lintegral_const_mul' _ _ (by simp),lintegral_tsum (f := fun j ω ↦ A j ω * (V j ω)^k)
          (fun j ↦ ((hA j).mul ((hV j).pow_const k)).aemeasurable)]
      _ ≤ (k+1 : ℕ)*∑' j, (B*μ E)*∑ y ∈ Q, srwMass j x y := mul_le_mul_right (ENNReal.tsum_le_tsum hterm) _
      _ = (k+1 : ℕ)*((B*μ E)*∑ y ∈ Q, srwGreen x y) := by
        rw [ENNReal.tsum_mul_left,Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]; rfl
      _ ≤ (k+1 : ℕ)*((B*μ E)*D) := mul_le_mul_right (mul_le_mul_right (hD x) _) _
      _ = _ := by simp only [Nat.factorial_succ,Nat.cast_mul,pow_succ,B]; ring

/-- The spatial spine has uniformly bounded normalized occupation moments of
every order in every translated cube of radius r ≥ 1, including the fourth. -/
theorem cube_spine_visit_moments : ∃ C : ℝ, 0 < C ∧ ∀ (p : CriticalOffspring) (z : Site 5) (r : ℝ), 1 ≤ r →
    ∀ k : ℕ, (∫⁻ ω, spineBoxVisits (latticeCube z r) ω^k ∂spatialLaw p 5) ≤
      k.factorial * (ENNReal.ofReal (C*r^2))^k := by
  obtain ⟨C,hC,hgreen⟩ := cube_spine_green_bound
  refine ⟨C,hC,fun p z r hr k ↦ ?_⟩
  have h := spineVisitTail_moment p (latticeCube z r) _ (fun x ↦ hgreen z x r hr) k 0 Set.univ MeasurableSet.univ 0
  have he : {ω : SpatialSample 5 | truncateSpine 0 ω ∈ Set.univ ∧ spatialSpine 0 ω 0 = 0} = Set.univ := by
    ext; simp [spatialSpine,spine]
  simpa only [he,Measure.restrict_univ,measure_univ,mul_one,spineBoxVisits,spineVisitTail,Nat.zero_add] using h

end BRW.Simplified
