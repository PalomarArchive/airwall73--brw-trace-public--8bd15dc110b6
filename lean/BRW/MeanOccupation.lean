module

public import BRW.OccupationIdentity
public import BRW.OccupationBound
public import BRW.CubeSum
public import LatticeProb.Walk.GreenAndPotential.GreenPointwise

@[expose] public section

/-! Lemma 2.1 of `critical_brw.tex`. -/

noncomputable section

namespace BRW

open LatticeProb MeasureTheory
open scoped ENNReal

variable {d : ℕ} [NeZero d]

/-- The pointwise bound is uniform in both the starting and target sites. -/
theorem meanLocalTime_pointwise (p : CriticalOffspring) (hd : 4 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ y v : Site d,
      meanLocalTime p y v ≤ ENNReal.ofReal (A * (1 + dist y v) ^ ((4 : ℝ) - d)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k+5 := ⟨d-5, by omega⟩
  obtain ⟨C, hC, hheat⟩ := exists_tsum_weighted_srwHeat_le k
  let a := p.variance.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hvar : ENNReal.ofReal a = p.variance := ENNReal.ofReal_toReal p.variance_lt_top.ne
  refine ⟨(1+a)*C, by positivity, ?_⟩
  intro y v
  have he : (4 : ℝ) - ((k+5 : ℕ) : ℝ) = -((k+1 : ℕ) : ℝ) := by push_cast; ring
  rw [meanLocalTime_eq_time_sum, he, Real.rpow_neg (by positivity), Real.rpow_natCast]
  simpa only [hvar, div_eq_mul_inv] using occupation_sum_bound (k+1) a C ha hC hheat y v

/-- Mean occupation of the concrete spatial Kesten tree, including the cube
bound and simultaneous almost-sure finiteness of all local times. -/
theorem meanOccupation (p : CriticalOffspring) (d : ℕ) [NeZero d] : MeanOccupationStatement p d :=
  meanOccupation_of_estimates p (meanLocalTime_eq_green p) (meanLocalTime_pointwise p)
    (exists_cubeSum_decay_le d)

omit [NeZero d] in
/-- The extended local time is finite precisely when finitely many actual tree
addresses lie over the given site. -/
theorem localTime_lt_top_iff_finite_addresses (y : Site d) (ω : SpatialSample d) (v : Site d) :
    particleLocalTime y ω v < ∞ ↔
      {w : List ℕ | w ∈ kestenTree ω.1 ∧ position y ω.2 w = v}.Finite := by
  classical
  let s := {w : List ℕ | w ∈ kestenTree ω.1 ∧ position y ω.2 w = v}
  have h : particleLocalTime y ω v = (s.encard : ℝ≥0∞) := calc
    _ = ∑' w, s.indicator (fun _ : List ℕ ↦ (1 : ℝ≥0∞)) w := by
      unfold particleLocalTime localTime
      apply tsum_congr
      intro w
      simp [s, Set.indicator_apply]
    _ = ∑' _ : s, (1 : ℝ≥0∞) := (tsum_subtype s (fun _ : List ℕ ↦ (1 : ℝ≥0∞))).symm
    _ = _ := ENNReal.tsum_set_one s
  rw [h, ENat.toENNReal_lt_top, Set.encard_lt_top_iff]

/-- Almost surely, the actual particle set is finite at every site. -/
theorem finite_particles_at_all_sites (p : CriticalOffspring) (hd : 4 < d) (y : Site d) :
    ∀ᵐ ω ∂spatialLaw p d, ∀ v : Site d,
      {w : List ℕ | w ∈ kestenTree ω.1 ∧ position y ω.2 w = v}.Finite :=
  ((meanOccupation p d hd).2.2 y).mono fun ω h v ↦
    (localTime_lt_top_iff_finite_addresses y ω v).mp (h v)

end BRW
