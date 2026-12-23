module

public import BRW.SimplifiedCutMarginal
import all BRW.SimplifiedFiniteSpine
import all BRW.ProofGluingReconstruction
import all BRW.OrdinaryPoint

@[expose] public section

/-! The finite two-ordinary-tree identity for tests retaining the whole root-side
prefix and the joining bond. The far tree is integrated out. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open private endpoint_mass measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open private position_with_origin from BRW.ProofGluingReconstruction
open private green_symm from BRW.OrdinaryPoint

/-- Joint mass of an actual oriented cut prefix and the endpoint k steps later. -/
theorem cut_endpoint_mass (p : CriticalOffspring) (z : Site starDim) (c : SpatialCutPrefix) (k : ℕ) :
    spatialLaw p starDim (c.kestenEvent ∩ {ω | spatialSpine 0 ω (c.1.exitWord.length+k)=z}) =
      c.weight p * srwMass k c.arrivalSite z := by
  let E := {ω : SpatialSample starDim | spatialSpine 0 ω k=z-c.arrivalSite}
  have hm : MeasurableSet E := measurableSet_endpoint _ _
  have h := congrArg (fun ν : Measure (SpatialSample starDim) ↦ ν E) (c.kestenEvent_continuation p)
  simp only [Measure.map_apply c.measurable_continuation hm,Measure.restrict_apply (c.measurable_continuation hm),
    Measure.smul_apply,smul_eq_mul] at h
  have hs : c.kestenEvent ∩ {ω | spatialSpine 0 ω (c.1.exitWord.length+k)=z} = c.continuation ⁻¹' E ∩ c.kestenEvent := by
    ext ω; by_cases hc : ω ∈ c.kestenEvent
    · have he : spatialSpine 0 ω (c.1.exitWord.length+k) = c.arrivalSite + spatialSpine 0 (c.continuation ω) k := by
        change position 0 ω.2 _ = _
        rw [← c.continuation_spine hc,c.continuation_position,c.position_rootSide hc _ c.1.legal,position_with_origin]
        rfl
      simp only [E,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage,hc,true_and,and_true,he]
      constructor
      · rintro rfl; abel
      · intro he; rw [he]; abel
    · simp [hc]
  rw [hs,h,show spatialLaw p starDim E = _ from endpoint_mass p k (z-c.arrivalSite)]
  simp [srwMass_eq_srwHeat]

/-- The marked finite endpoint measure evaluated at all cuts and a root-side
test. The prefix depth is the arrival time, and k ranges over the remaining
steps to the empty-slot owner. Every tested finite path therefore has positive length. -/
def endpointCutMass (p : CriticalOffspring) (z : Site starDim) (F : SpatialCutPrefix → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' c : SpatialCutPrefix, ∑' k : ℕ,
    spatialLaw p starDim (c.kestenEvent ∩ {ω | spatialSpine 0 ω (c.1.exitWord.length+k)=z}) * F c

/-- A depth-d cut contributes once at each endpoint time d+k. -/
theorem endpoint_depth_sum {d : ℕ} (hd : 0<d) (f : ℕ → ℝ≥0∞) :
    (∑' k, f (d+k)) = ∑' n, if d≤n+1 then f (n+1) else 0 := by
  let m := d-1
  let a (n : ℕ) := if d ≤ n+1 then f (n+1) else 0
  have hshift := (ENNReal.summable (f := fun n ↦ a (n+m))).sum_add_tsum_nat_add' (f := a) (k := m)
  have hzero : ∑ n ∈ range m, a n = 0 := by
    apply sum_eq_zero; intro n hn
    exact ite_eq_right (by have := mem_range.mp hn; dsimp only [m] at this; omega)
  change _ = ∑' n, a n
  rw [← hshift,hzero,zero_add]
  apply tsum_congr; intro k
  dsimp only [a,m]
  rw [show k+(d-1)+1=d+k by omega,ite_eq_left (Nat.le_add_right ..)]

/-- Grouping endpoint cuts first by the depth of the empty-slot owner gives
the ordinary μ_z sum over positive depths and every cut along that finite spine. -/
theorem endpointCutMass_by_depth (p : CriticalOffspring) (z : Site starDim) (F : SpatialCutPrefix → ℝ≥0∞) :
    endpointCutMass p z F = ∑' n : ℕ, ∑' c : SpatialCutPrefix,
      if c.1.exitWord.length ≤ n+1 then
        spatialLaw p starDim (c.kestenEvent ∩ {ω | spatialSpine 0 ω (n+1)=z}) * F c else 0 := by
  let g (n : ℕ) (c : SpatialCutPrefix) := if c.1.exitWord.length ≤ n+1 then
    spatialLaw p starDim (c.kestenEvent ∩ {ω | spatialSpine 0 ω (n+1)=z}) * F c else 0
  change endpointCutMass p z F = ∑' n, ∑' c, g n c
  rw [ENNReal.tsum_comm (f := g)]
  apply tsum_congr; intro c
  exact endpoint_depth_sum (List.length_pos_iff.mpr c.1.exit_nonempty)
    (fun n ↦ spatialLaw p starDim (c.kestenEvent ∩ {ω | spatialSpine 0 ω n=z}) * F c)

/-- Exact finite facing-leaf pairing for an arbitrary root-side prefix test.
Both ordinary trees are sampled independently, at 0 and z. The normalization
factor is 2d/p₀² in five dimensions. The test may see the full near tree and cut. -/
theorem root_side_pairlaw (p : CriticalOffspring) (z : Site starDim) (F : SpatialCutPrefix → ℝ≥0∞) :
    endpointCutMass p z F = (2 * (starDim : ℝ≥0∞)) / (p.μ 0)^2 *
      ∫⁻ T, ∑' i : SpatialCutPrefix × SpatialCutPrefix,
        (i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent).indicator
          (fun _ ↦ if facingPrefixes z i.1 i.2 then F i.1 else 0) T
        ∂(Ord.law p starDim).prod (Ord.law p starDim) := by
  rw [ordinary_facing_pair_sum p z (fun c _ ↦ F c),ENNReal.tsum_prod']
  have hn : (p.μ 0)^2 ≠ 0 := pow_ne_zero _ (Cut.leaf_probability_pos p).ne'
  have ht : (p.μ 0)^2 ≠ ⊤ := ENNReal.pow_ne_top (p.μ.apply_ne_top 0)
  rw [div_eq_mul_inv,← mul_assoc,mul_assoc (2 * (starDim : ℝ≥0∞)) _ ((p.μ 0)^2),ENNReal.inv_mul_cancel hn ht,mul_one,← ENNReal.tsum_mul_left]
  apply tsum_congr; intro c
  have he (d : SpatialCutPrefix) : (if facingPrefixes z c d then c.weight p*d.weight p*F c else 0) =
      c.weight p*(if facingPrefixes z c d then d.weight p else 0)*F c := by split_ifs <;> simp
  simp_rw [cut_endpoint_mass,he]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,facing_cut_mass]
  rw [show (∑' k : ℕ, srwMass k c.arrivalSite z)=srwGreen c.arrivalSite z from rfl,green_symm c.arrivalSite z]
  calc
    _ = ((2 * (starDim : ℝ≥0∞))*(2 * (starDim : ℝ≥0∞))⁻¹)*(c.weight p*srwGreen z c.arrivalSite*F c) := by
      rw [ENNReal.mul_inv_cancel starDegree_ne_zero starDegree_ne_top,one_mul]
    _ = _ := by ac_rfl

end BRW.Simplified

