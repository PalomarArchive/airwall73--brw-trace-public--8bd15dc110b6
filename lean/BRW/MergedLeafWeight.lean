module

public import BRW.SimplifiedTwoSidedPairing

@[expose] public section

/-! Dec23 §4.1. With a fixed auxiliary direction for the unused
slot, the two consecutive ordered prefixes encode the chosen cut.
For its probability we sum out that direction. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Simplified

variable [ambientStar : StarDimension]

def cutEquiv (z : Site starDim) (c : SpatialCutPrefix) (s : Dir starDim) :
    {d : SpatialCutPrefix // d.directions d.1.exitWord = s ∧
      position c.arrivalSite d.directions d.1.exitWord.dropLast = z} ≃
    {f : SpatialCutPrefix // facingPrefixes z c f} where
  toFun d := ⟨reversePrefix d.val (facingStep c),(reversed_facing_iff z c d.val).mpr d.property.2⟩
  invFun f := ⟨reversePrefix f.val s,reversePrefix_last ..,by
    rw [← reversed_facing_iff,← facing_direction f.property,reversePrefix_inverse]
    exact f.property⟩
  left_inv d := Subtype.ext (by
    change reversePrefix (reversePrefix d.val (facingStep c)) s = d.val
    exact (congrArg (reversePrefix (reversePrefix d.val (facingStep c))) d.property.1.symm).trans
      (reversePrefix_inverse ..))
  right_inv f := Subtype.ext (by
    change reversePrefix (reversePrefix f.val s) (facingStep c) = f.val
    rw [← facing_direction f.property,reversePrefix_inverse])

/-- Total forward cylinder mass of a specified pair of ordered trees
and specified leaf addresses. The last vacant direction is unobserved. -/
def slotMass (p : CriticalOffspring) (z : Site starDim) (c f : SpatialCutPrefix) :=
  ∑' d : SpatialCutPrefix,
    if position c.arrivalSite d.directions d.1.exitWord.dropLast = z ∧
      reversePrefix d (facingStep c) = f then spatialLaw p starDim (jointCut c d) else 0

theorem slot_mass (p : CriticalOffspring) {z : Site starDim} {c f : SpatialCutPrefix}
    (hf : facingPrefixes z c f) :
    slotMass p z c f = (2 * (starDim : ℝ≥0∞)) * (c.weight p * f.weight p) := by
  let F (a : SpatialCutPrefix) : ℝ≥0∞ := if a = f then 1 else 0
  have he (d : SpatialCutPrefix) :
      (if position c.arrivalSite d.directions d.1.exitWord.dropLast = z ∧
        reversePrefix d (facingStep c) = f then spatialLaw p starDim (jointCut c d) else 0) =
      c.weight p * (if position c.arrivalSite d.directions d.1.exitWord.dropLast = z then
        d.weight p * F (reversePrefix d (facingStep c)) else 0) := by
    rw [jointCut_mass]
    by_cases ha : position c.arrivalSite d.directions d.1.exitWord.dropLast = z <;>
      by_cases hb : reversePrefix d (facingStep c) = f <;> simp [ha,hb,F]
  unfold slotMass
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,far_prefix_sum,tsum_eq_single f]
  · simp [hf,F,mul_left_comm]
  · intro g hg
    simp [F,hg]

/-- Equation (4.1) with the factor in the direction used in the text. -/
theorem leafweight (p : CriticalOffspring) {z : Site starDim} {c f : SpatialCutPrefix}
    (hf : facingPrefixes z c f) :
    ((Ord.law p starDim).prod (Ord.law p starDim)) (c.ordinaryEvent ×ˢ f.ordinaryEvent) =
      (p.μ 0)^2 / (2 * (starDim : ℝ≥0∞)) * slotMass p z c f := by
  rw [Measure.prod_prod,slot_mass p hf]
  change ordinarySpatialLaw p c.ordinaryEvent * ordinarySpatialLaw p f.ordinaryEvent = _
  rw [c.ordinaryEvent_mass,f.ordinaryEvent_mass,div_eq_mul_inv,
    mul_assoc ((p.μ 0)^2),← mul_assoc (2 * (starDim : ℝ≥0∞))⁻¹,
    ENNReal.inv_mul_cancel starDegree_ne_zero starDegree_ne_top,one_mul,pow_two]
  ac_rfl

end BRW.Merged.Star
