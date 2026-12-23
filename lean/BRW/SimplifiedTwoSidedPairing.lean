module

public import BRW.SimplifiedPairBijection
public import BRW.SimplifiedRootPairing
import all BRW.ProofGluingReconstruction

@[expose] public section

/-! The finite two-ordinary-tree count retaining both complete ordered
components. The second prefix on the endpoint side is read from the actual
continuation of the first. Reversal integrates out only the auxiliary
direction in the vacant slot. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open private position_with_origin directionVector_injective from BRW.ProofGluingReconstruction

/-- Incoming step required at the facing leaf of the second ordinary tree. -/
def facingStep (c : SpatialCutPrefix) : Dir starDim := oppositeStep (c.directions c.1.exitWord)

/-- The position of a real particle in an ordinary prefix cylinder agrees with its coded position for every origin. -/
theorem prefix_position (c : SpatialCutPrefix) {X : Ord.Sample starDim} (hX : X∈c.ordinaryEvent)
    (x : Site starDim) (w : List ℕ) (hw : w∈ordinaryTree c.1.degree) :
    position x X.2 w = position x c.directions w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    have h := ((c.mem_ordinaryEvent _).mp hX).2.2 ⟨_,(prefix_steps_iff ..).mpr ⟨hw,by simp⟩⟩
    rw [position_child,position_child,ih (Descriptive.Tree.mem_of_append hw)]
    exact congrArg (fun q ↦ position x c.directions u + dirVec q) (h.trans (by simp [SpatialCutPrefix.directions,(prefix_steps_iff ..).mpr ⟨hw,by simp⟩]))

/-- The signed step from the far owner back to the near owner traverses the actual cut bond. -/
theorem facingStep_spec (c : SpatialCutPrefix) : c.arrivalSite+dirVec (facingStep c)=c.departureSite := by
  have h := position_child 0 c.directions c.1.exitWord.dropLast (c.1.exitWord.getLast c.1.exit_nonempty)
  rw [List.dropLast_append_getLast] at h
  change position 0 c.directions c.1.exitWord + dirVec (oppositeStep _) = _
  rw [h,dirVec_oppositeStep]; abel

/-- The vacant-slot owner of the forward far prefix is at z exactly when its reversed leaf faces the near one. -/
theorem reversed_facing_iff (z : Site starDim) (c d : SpatialCutPrefix) :
    facingPrefixes z c (reversePrefix d (facingStep c)) ↔ position c.arrivalSite d.directions d.1.exitWord.dropLast=z := by
  let v := d.1.exitWord
  let s := d.directions v
  let t := facingStep c
  let f := reversePrefix d t
  let z₀ := position c.arrivalSite d.directions v.dropLast
  let Y := rerootFields v s t d.ordinary
  obtain ⟨he,hf⟩ := reversePrefix_spec d t
  have hv : v ≠ [] := d.1.exit_nonempty
  obtain ⟨k,r,hkr⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨hp,_⟩ := reversed_owners d.ordinary c.arrivalSite z₀ v s t d.1.legal rfl [] r k hkr
  have hword : f.1.exitWord=r.reverse++[k] := by rw [show f.1.exitWord=v.reverse from he,hkr,List.reverse_cons]
  have hparent : f.1.exitWord.dropLast∈ordinaryTree f.1.degree := by
    have hv' := f.1.legal
    rw [hword] at hv' ⊢; simpa only [List.dropLast_concat] using Descriptive.Tree.mem_of_append hv'
  have hpos : position z₀ f.directions f.1.exitWord.dropLast=c.arrivalSite := by
    rw [← prefix_position f hf _ _ hparent,hword,List.dropLast_concat]
    simpa using hp
  have htip : position z₀ f.directions f.1.exitWord=c.departureSite := by
    have h := position_child z₀ f.directions f.1.exitWord.dropLast (f.1.exitWord.getLast f.1.exit_nonempty)
    rw [List.dropLast_append_getLast,hpos,show f.directions f.1.exitWord=t from reversePrefix_last ..] at h
    exact h.trans (facingStep_spec c)
  change (c.departureSite=position z f.directions f.1.exitWord ∧ c.arrivalSite=position z f.directions f.1.exitWord.dropLast) ↔ z₀=z
  constructor
  · intro h
    have hh := hpos.trans h.2
    rwa [position_with_origin z₀,position_with_origin z,add_left_inj] at hh
  · rintro rfl; exact ⟨htip.symm,hpos.symm⟩

/-- The facing bond determines the required direction without ambiguity. -/
theorem facing_direction {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) :
    f.directions f.1.exitWord=facingStep c := by
  apply directionVector_injective
  apply add_left_cancel (a := c.arrivalSite)
  rw [facingStep_spec,h.2,h.1]
  have he := position_child z f.directions f.1.exitWord.dropLast (f.1.exitWord.getLast f.1.exit_nonempty)
  rw [List.dropLast_append_getLast] at he
  exact he.symm

/-- Joint cylinder of a cut and of the complete continuation up to its own vacant slot. -/
def jointCut (c d : SpatialCutPrefix) : Set (SpatialSample starDim) :=
  c.continuation ⁻¹' d.kestenEvent ∩ c.kestenEvent

/-- Joint mass of the two forward plane prefixes read on the very same Kesten sample. -/
theorem jointCut_mass (p : CriticalOffspring) (c d : SpatialCutPrefix) :
    spatialLaw p starDim (jointCut c d)=c.weight p*d.weight p := by
  have h := congrArg (fun μ : Measure (SpatialSample starDim) ↦ μ d.kestenEvent) (c.kestenEvent_continuation p)
  simpa [jointCut,Measure.map_apply c.measurable_continuation d.measurableSet_kestenEvent,
    Measure.restrict_apply (c.measurable_continuation d.measurableSet_kestenEvent),d.kestenEvent_mass] using h

/-- The real marked endpoint on a joint cylinder is the owner of the far vacant slot, at the sum of the two depths minus one. -/
theorem jointCut_endpoint {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    spatialSpine 0 ω (c.1.exitWord.length+(d.1.exitWord.length-1)) =
      position c.arrivalSite d.directions d.1.exitWord.dropLast := by
  let k := d.1.exitWord.length-1
  have hl : d.1.exitWord.length=k+1 := by have := List.length_pos_iff.mpr d.1.exit_nonempty; dsimp [k]; omega
  have hh := (vacantRecord_actual d k hl h.1).2
  change position 0 ω.2 _ = _
  rw [← c.continuation_spine h.2,c.continuation_position,c.position_rootSide h.2 _ c.1.legal,position_with_origin]
  change c.arrivalSite+spatialSpine 0 (c.continuation ω) k=_
  rw [hh,position_with_origin c.arrivalSite]; rfl

/-- Sum over the ten possible directions at the unused slot. The test can see every vertex and every side family of the far tree. -/
theorem far_prefix_sum (p : CriticalOffspring) (z : Site starDim) (c : SpatialCutPrefix) (F : SpatialCutPrefix → ℝ≥0∞) :
    (∑' d : SpatialCutPrefix, if position c.arrivalSite d.directions d.1.exitWord.dropLast=z then
      d.weight p * F (reversePrefix d (facingStep c)) else 0) =
      (2 * (starDim : ℝ≥0∞)) * ∑' f : SpatialCutPrefix, if facingPrefixes z c f then f.weight p*F f else 0 := by
  let last (f : SpatialCutPrefix) := f.directions f.1.exitWord
  let t := facingStep c
  let G (f : SpatialCutPrefix) := if facingPrefixes z c f then f.weight p*F f else 0
  have hs : (∑' d : SpatialCutPrefix, if position c.arrivalSite d.directions d.1.exitWord.dropLast=z then
      d.weight p*F (reversePrefix d t) else 0) = ∑' d : SpatialCutPrefix, G (reversePrefix d t) := by
    apply tsum_congr; intro d
    dsimp only [G,t]
    rw [reversed_facing_iff,reversePrefix_weight]; split_ifs <;> rfl
  rw [hs,← (Equiv.sigmaFiberEquiv last).tsum_eq,ENNReal.tsum_sigma']
  have h (s : Dir starDim) : (∑' d : {d // last d=s}, G (reversePrefix d.val t)) = ∑' f, G f := by
    calc
      _ = ∑' f : {f // last f=t}, G f.val := (prefixDirectionEquiv s t).tsum_eq (fun f ↦ G f.val)
      _ = _ := by
        refine (_root_.tsum_subtype {f | last f=t} G).trans ?_
        apply tsum_congr; intro f
        by_cases hf : last f=t
        · simp [hf]
        · have hn : ¬facingPrefixes z c f := fun q ↦ hf (facing_direction q)
          simp [G,hn,Set.indicator_apply]
  change (∑' s : Dir starDim, ∑' d : {d // last d=s}, G (reversePrefix d.val t))=(2 * (starDim : ℝ≥0∞))*∑' f, G f
  simp_rw [h]
  simp [tsum_fintype,nsmul_eq_mul,Dir,mul_comm]

/-- Finite endpoint integral counting every cut with an arbitrary joint test of the two ordered trees and the specified facing leaves. -/
def twoSidedCutMass (p : CriticalOffspring) (z : Site starDim) (F : SpatialCutPrefix → SpatialCutPrefix → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' c : SpatialCutPrefix, ∑' d : SpatialCutPrefix,
    spatialLaw p starDim (jointCut c d) * (if position c.arrivalSite d.directions d.1.exitWord.dropLast=z then
      F c (reversePrefix d (facingStep c)) else 0)

/-- The two-ordinary-tree identity before naming or completing the matching, with full far and near internal data. -/
theorem two_sided_pairlaw (p : CriticalOffspring) (z : Site starDim) (F : SpatialCutPrefix → SpatialCutPrefix → ℝ≥0∞) :
    twoSidedCutMass p z F = (2 * (starDim : ℝ≥0∞))/(p.μ 0)^2 * ∫⁻ T, ∑' i : SpatialCutPrefix × SpatialCutPrefix,
      (i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent).indicator
        (fun _ ↦ if facingPrefixes z i.1 i.2 then F i.1 i.2 else 0) T ∂(Ord.law p starDim).prod (Ord.law p starDim) := by
  rw [ordinary_facing_pair_sum,div_eq_mul_inv,← mul_assoc,mul_assoc (2 * (starDim : ℝ≥0∞)) _ ((p.μ 0)^2),
    ENNReal.inv_mul_cancel (pow_ne_zero _ (Cut.leaf_probability_pos p).ne') (ENNReal.pow_ne_top (p.μ.apply_ne_top 0)),mul_one,
    ENNReal.tsum_prod',← ENNReal.tsum_mul_left]
  apply tsum_congr; intro c
  have he d : spatialLaw p starDim (jointCut c d) * (if position c.arrivalSite d.directions d.1.exitWord.dropLast=z then
      F c (reversePrefix d (facingStep c)) else 0) = c.weight p * (if position c.arrivalSite d.directions d.1.exitWord.dropLast=z then
      d.weight p*F c (reversePrefix d (facingStep c)) else 0) := by rw [jointCut_mass]; split_ifs <;> simp [mul_assoc]
  have hf d : (if facingPrefixes z c d then c.weight p*d.weight p*F c d else 0) =
      c.weight p*(if facingPrefixes z c d then d.weight p*F c d else 0) := by split_ifs <;> simp [mul_assoc]
  simp_rw [he,hf]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,far_prefix_sum]; ac_rfl

end BRW.Simplified
