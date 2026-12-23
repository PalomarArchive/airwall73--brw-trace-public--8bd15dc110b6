module

public import BRW.EternalAncestor
public import BRW.OrdinaryStopping
import all BRW.EternalVisits
import all BRW.OrdinaryStopping

@[expose] public section

/-! Reciprocal numbers of visits (Lemma 3.6). Count the ancestors of a
visit at each distance in a half-open generation block. The denominator
sees the entire eternal tree, even though only the ordinary descendants
of its root can contribute to the numerator. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal BigOperators Classical

namespace BRW.Cut

/-- Visits among the generation-i descendants of the distinguished vertex. -/
def generationVisits (r i : ℕ) (z : Site 5) (ω : SpatialSample 5) : ℝ≥0∞ :=
  ∑' v : desc z ω i (originVertex z ω),
    if (eternalTree z ω).site v.val ∈ latticeCube 0 r then 1 else 0

/-- The numerator in (count-ancestors), counting particles with multiplicity. -/
def blockVisits (r n : ℕ) (z : Site 5) (ω : SpatialSample 5) : ℝ≥0∞ :=
  ∑ i ∈ Finset.Ico n (2 * n), generationVisits r i z ω

/-- Ordinary-tree event B_r. Both endpoints refer to generation numbers. -/
def blockHit (r : ℕ) (z : Site 5) : Set (Ord.Sample 5) :=
  {t | ∃ w : List ℕ, w.length ∈ Finset.Ico (r^2) (2 * r^2) ∧
    w ∈ ordinaryTree t.1 ∧ position z t.2 w ∈ latticeCube 0 r}

private def rootFamily (ω : SpatialSample 5) : Ord.Sample 5 :=
  (fun w ↦ ω.1.2 (0 :: w), fun w ↦ ω.2 (0 :: w))

private theorem measurable_rootFamily : Measurable rootFamily :=
  (Measurable.of_eval fun w ↦ (measurable_pi_apply (0 :: w)).comp
    (measurable_snd.comp measurable_fst)).prodMk
    (Measurable.of_eval fun w ↦ (measurable_pi_apply (0 :: w)).comp measurable_snd)

private theorem rootFamily_law (p : CriticalOffspring) :
    MeasurePreserving rootFamily (spatialLaw p 5) (Ord.law p 5) := by
  have hinj : Function.Injective (List.cons (0 : ℕ)) := fun _ _ h ↦ (List.cons.inj h).2
  have hc : MeasurePreserving (fun c : OffspringField ↦ fun w ↦ c (0 :: w))
      (ordinaryLaw p) (ordinaryLaw p) :=
    ⟨Measurable.of_eval fun w ↦ measurable_pi_apply (0 :: w),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ p.μ.toMeasure) hinj⟩
  have hd : MeasurePreserving (fun δ : StepField 5 ↦ fun w ↦ δ (0 :: w))
      (edgeStepLaw 5) (edgeStepLaw 5) :=
    ⟨Measurable.of_eval fun w ↦ measurable_pi_apply (0 :: w),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ stepLaw 5) hinj⟩
  have hp : MeasurePreserving Prod.snd (kestenLaw p) (ordinaryLaw p) := measurePreserving_snd
  exact (hc.comp hp).prod hd

private theorem measurable_visitWord (r : ℕ) (z : Site 5) (w : List ℕ) :
    MeasurableSet {t : Ord.Sample 5 | w ∈ ordinaryTree t.1 ∧
      position z t.2 w ∈ latticeCube 0 r} :=
  (measurable_fst (measurableSet_mem_ordinaryTree w)).inter
    (((measurable_position z w).comp measurable_snd)
      (latticeCube (0 : Site 5) r).finite_toSet.measurableSet)

theorem measurableSet_blockHit (r : ℕ) (z : Site 5) : MeasurableSet (blockHit r z) := by
  rw [blockHit, Set.ofPred_exists]
  exact .iUnion fun w ↦ (MeasurableSet.const _).inter (measurable_visitWord r z w)

-- The word map is injective on descendants of the root, including i = 0.
private theorem generationVisits_eq (r i : ℕ) (z : Site 5) (ω : SpatialSample 5) :
    generationVisits r i z ω = ∑' w : List ℕ, if w.length = i ∧
      w ∈ ordinaryTree (rootFamily ω).1 ∧ position z (rootFamily ω).2 w ∈ latticeCube 0 r
      then (1 : ℝ≥0∞) else 0 := by
  let f (w : List ℕ) : ℝ≥0∞ := if w.length = i ∧ w ∈ ordinaryTree (rootFamily ω).1 ∧
    position z (rootFamily ω).2 w ∈ latticeCube 0 r then 1 else 0
  let g (v : desc z ω i (originVertex z ω)) := v.val.val.2
  have hg (v : desc z ω i (originVertex z ω)) : v.val.val = (0, g v) :=
    Prod.ext ((mem_desc_origin_iff _ _ _ _).mp v.property).1 rfl
  have hi : Function.Injective g := by
    intro u v huv
    exact Subtype.ext (Subtype.ext (by rw [hg u, hg v, huv]))
  have hs : Function.support f ⊆ Set.range g := by
    intro w hw
    by_cases h : w.length = i ∧ w ∈ ordinaryTree (rootFamily ω).1 ∧
        position z (rootFamily ω).2 w ∈ latticeCube 0 r
    · exact ⟨⟨⟨(0,w), h.2.1⟩, (mem_desc_origin_iff _ _ _ _).mpr ⟨rfl, h.1⟩⟩, rfl⟩
    · exact (hw (ite_eq_right h)).elim
  refine Eq.trans ?_ (hi.tsum_eq hs)
  refine tsum_congr fun v ↦ ?_
  have hw : g v ∈ ordinaryTree (rootFamily ω).1 :=
    show (0, g v) ∈ (eternalTree z ω).vertices by rw [← hg]; exact v.val.property
  have hl : (g v).length = i := ((mem_desc_origin_iff _ _ _ _).mp v.property).2
  rw [hg]
  simp only [hl, hw, true_and]
  rfl

private theorem measurable_generationVisits (r i : ℕ) (z : Site 5) :
    Measurable (generationVisits r i z) := by
  rw [funext (generationVisits_eq r i z)]
  exact Measurable.tsum fun w ↦ Measurable.ite ((MeasurableSet.const _).inter
    (measurable_rootFamily (measurable_visitWord r z w))) measurable_const measurable_const

/-! ### Transport a visit, keeping its absolute position and its weight -/

section Transport

local instance instMeasurableSpaceAddress_eternalInverse : MeasurableSpace Address := ⊤
local instance instDiscreteMeasurableSpaceAddress_eternalInverse : DiscreteMeasurableSpace Address := ⟨fun _ ↦ trivial⟩

private def lowerVisit (r : ℕ) : BiClass 5 → ℝ≥0∞ :=
  Quot.lift (fun s ↦ if s.tree.site s.second ∈ latticeCube 0 r
    then invVisits r s.tree else 0) (by
      rintro s t ⟨e, hu, hv, hs, hg⟩
      have h : SameRootedTree (⟨s.tree, s.first⟩ : PointedTree 5) ⟨t.tree, t.first⟩ :=
        ⟨e, hu, hs, hg⟩
      have hi : invVisits r s.tree = invVisits r t.tree := h.invVisits_eq r
      rw [hi, ← hv, hs])

open private measurable_spatialCode from BRW.EternalVisits in
private theorem measurable_lowerVisit (r : ℕ) : Measurable (lowerVisit r) := by
  have h : Measurable (fun s : TwoPointedTree 5 ↦ (s.tree, s.first.val, s.second.val)) :=
    comap_measurable _
  have ev : Measurable (fun p : Address × SpatialTree 5 ↦ p.2.site p.1) :=
    measurable_from_prod_countable_right fun a ↦
      (measurable_pi_apply a).comp measurable_spatialCode.snd.snd
  have hm : Measurable (fun s : TwoPointedTree 5 ↦
      if s.tree.site s.second ∈ latticeCube 0 r then invVisits r s.tree else 0) :=
    Measurable.ite ((ev.comp (h.snd.snd.prodMk h.fst))
      (latticeCube (0 : Site 5) r).finite_toSet.measurableSet)
      ((measurable_invVisits r).comp h.fst) measurable_const
  exact fun _ hs ↦ hm hs

private theorem count_generation (p : CriticalOffspring) (r i : ℕ) :
    inverseMass p r = ∑' z : Site 5, ∫⁻ ω,
      invVisits r (eternalTree z ω) * generationVisits r i z ω ∂spatialLaw p 5 := by
  refine Eq.trans ?_ ((ancestor_transport p i (lowerVisit r) (measurable_lowerVisit r)).trans ?_)
  · simp only [lowerVisit, at2, origin_site]
    erw [tsum_eq_sum (s := latticeCube (0 : Site 5) r) (fun x hx ↦ by simp [hx])]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
  · refine tsum_congr fun z ↦ lintegral_congr fun ω ↦ ?_
    rw [generationVisits, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun v ↦ by simp [lowerVisit, at2, mul_ite]

end Transport

/-- Equation (count-ancestors). Each distance gives the same left-hand
side, and the right endpoint of the block is excluded. -/
theorem count_ancestors (p : CriticalOffspring) (r : ℕ) (hr : 0 < r) :
    let n := r^2
    (n : ℝ≥0∞) * inverseMass p r =
      ∑' z : Site 5, ∫⁻ ω,
        invVisits r (eternalTree z ω) * blockVisits r n z ω ∂spatialLaw p 5 := by
  intro n
  let I := Finset.Ico n (2 * n)
  have hlt : n < 2 * n := lt_two_mul_self (pow_pos hr 2)
  have hc : I.card = n := by rw [Nat.card_Ico, Nat.sub_eq_iff_eq_add hlt.le, two_mul]
  have hm (z : Site 5) (i : ℕ) : Measurable (fun ω : SpatialSample 5 ↦
      invVisits r (eternalTree z ω) * generationVisits r i z ω) :=
    ((measurable_invVisits r).comp (measurable_eternalTree z)).mul
      (measurable_generationVisits r i z)
  calc
    _ = ∑ _i ∈ I, inverseMass p r := by rw [Finset.sum_const, hc, nsmul_eq_mul]
    _ = ∑ i ∈ I, ∑' z : Site 5, ∫⁻ ω, invVisits r (eternalTree z ω) *
          generationVisits r i z ω ∂spatialLaw p 5 :=
      Finset.sum_congr rfl fun i _ ↦ count_generation p r i
    _ = _ := by
      rw [← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      refine tsum_congr fun z ↦ ?_
      rw [← lintegral_finsetSum _ (fun i _ ↦ hm z i)]
      exact lintegral_congr fun ω ↦ (Finset.mul_sum I (fun i ↦ generationVisits r i z ω) _).symm

/-- An address of height zero contributes at most at its unique word
length. All other addresses can only increase the denominator. -/
theorem blockVisits_le_visitCount (r n : ℕ) (z : Site 5) (ω : SpatialSample 5) :
    blockVisits r n z ω ≤ visitCount r (eternalTree z ω) := by
  rw [blockVisits, visitCount_eq_tsum]
  simp_rw [generationVisits_eq]
  rw [← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  have hinj : Function.Injective (fun w : List ℕ ↦ ((0,w) : Address)) :=
    fun _ _ h ↦ congrArg Prod.snd h
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
  refine ENNReal.tsum_le_tsum fun w ↦ ?_
  by_cases hl : w.length ∈ Finset.Ico n (2 * n)
  · rw [Finset.sum_eq_single_of_mem w.length hl (fun i _ hi ↦ by simp [Ne.symm hi])]
    simp only [true_and]
    exact le_rfl
  · refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) bot_le
    intro i hi
    have hne : w.length ≠ i := fun h ↦ hl (h.symm ▸ hi)
    simp [hne]

private theorem blockVisits_zero (r : ℕ) (z : Site 5) (ω : SpatialSample 5)
    (h : rootFamily ω ∉ blockHit r z) : blockVisits r (r^2) z ω = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [generationVisits_eq, ENNReal.tsum_eq_zero]
  intro w
  split_ifs with hw
  · exact (h ⟨w, hw.1.symm ▸ hi, hw.2⟩).elim
  · rfl

private theorem blockFraction_le (r : ℕ) (z : Site 5) (ω : SpatialSample 5) :
    invVisits r (eternalTree z ω) * blockVisits r (r^2) z ω ≤
      (blockHit r z).indicator (1 : Ord.Sample 5 → ℝ≥0∞) (rootFamily ω) := by
  by_cases ht : rootFamily ω ∈ blockHit r z
  · rw [Set.indicator_of_mem ht, Pi.one_apply, invVisits]
    split_ifs
    · simp
    · exact (mul_le_mul_right (blockVisits_le_visitCount r (r^2) z ω) _).trans
        (ENNReal.inv_mul_le_one _)
  · simp [blockVisits_zero r z ω ht]

private theorem inverseMass_mul_le (p : CriticalOffspring) (r : ℕ) (hr : 0 < r) :
    ((r^2 : ℕ) : ℝ≥0∞) * inverseMass p r ≤
      ∑' z : Site 5, Ord.law p 5 (blockHit r z) := by
  rw [count_ancestors p r hr]
  refine ENNReal.tsum_le_tsum fun z ↦ (lintegral_mono (blockFraction_le r z)).trans_eq ?_
  have hm := measurableSet_blockHit r z
  rw [(rootFamily_law p).lintegral_comp (measurable_one.indicator hm),
    lintegral_indicator_one hm]

/-! ### The two parts of the ordinary-tree bound -/

private theorem blockHit_near (p : CriticalOffspring) (r : ℕ) (z : Site 5) :
    Ord.law p 5 (blockHit r z) ≤ ordinaryLaw p (ordinaryReachesHeight (r^2)) := by
  have hm : MeasurableSet (ordinaryReachesHeight (r^2)) := by
    rw [ordinaryReachesHeight, Set.ofPred_exists]
    exact .iUnion fun w ↦ measurableSet_mem_ordinaryTree w.val
  have hp : MeasurePreserving Prod.fst (Ord.law p 5) (ordinaryLaw p) := measurePreserving_fst
  rw [← hp.measure_preimage hm.nullMeasurableSet]
  apply measure_mono
  rintro t ⟨v, hi, hv, _⟩
  have hn := (Finset.mem_Ico.mp hi).1
  exact ⟨⟨v.take (r^2), by rw [List.length_take, Nat.min_eq_left hn]⟩,
    Descriptive.Tree.mem_of_append (show v.take (r^2) ++ v.drop (r^2) ∈ ordinaryTree t.1
      by simpa using hv)⟩

private def innerBox (r : ℕ) : Set (Site 5) := ↑(latticeCube (0 : Site 5) (2 * (r : ℝ)))

private theorem mem_innerBox (r : ℕ) (y : Site 5) :
    y ∈ innerBox r ↔ dist y 0 ≤ 2 * (r : ℝ) := by
  rw [dist_comm]
  exact mem_latticeCube_iff_dist_le 0 y (show 0 ≤ 2 * (r : ℝ) by positivity)

-- A step into the closed box from its complement lands on its boundary.
open private dist_le_of_lt_succ step_dist from BRW.OrdinaryStopping in
private theorem first_inward (r : ℕ) (z : Site 5) (hz : z ∉ innerBox r)
    (δ : StepField 5) (v : List ℕ) (hv : position z δ v ∈ innerBox r) :
    ∃ k ≤ v.length, dist (position z δ (v.take k)) 0 = 2 * (r : ℝ) ∧
      ∀ i < k, position z δ (v.take i) ∉ innerBox r := by
  let X (i : ℕ) := position z δ (v.take i)
  have hx : ∃ k, X k ∈ innerBox r := ⟨v.length, by simpa [X] using hv⟩
  let k := Nat.find hx
  have hk : k ≤ v.length := Nat.find_min' hx (by simpa [X] using hv)
  have hfirst : X k ∈ innerBox r := Nat.find_spec hx
  have hprev (i : ℕ) (hi : i < k) : X i ∉ innerBox r := Nat.find_min hx hi
  refine ⟨k, hk, le_antisymm ((mem_innerBox r _).mp hfirst) ?_, hprev⟩
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 from by
    intro h
    exact hz (by simpa [h, X] using hfirst))
  by_contra! hlt
  apply hprev i (by omega)
  rw [mem_innerBox]
  have hd : dist (X i) (X k) ≤ 1 := by
    have hil : i < v.length := by omega
    unfold X
    rw [hi, List.take_succ_eq_append_getElem hil, position_child]
    exact step_dist _ _
  have h : dist (X i) 0 < 2 * (r : ℝ) + 1 :=
    (dist_triangle _ (X k) _).trans_lt ((add_lt_add_of_le_of_lt hd hlt).trans_eq (add_comm _ _))
  have h' := dist_le_of_lt_succ (X i) (2*r) (by push_cast; exact h)
  push_cast at h'
  exact h'

private theorem far_witness (r : ℕ) (z : Site 5) (hz : z ∉ innerBox r)
    (t : Ord.Sample 5) (h : t ∈ blockHit r z) :
    ∃ k ≤ 2 * r^2, ∃ w : Generation k, t ∈ Ord.entrance z (innerBox r) w ∧
      ENNReal.ofReal (r : ℝ) ≤ Ord.radius (Ord.subtree w.val t) := by
  obtain ⟨v, hi, hv, hy⟩ := h
  have hlen := (Finset.mem_Ico.mp hi).2
  rw [mem_latticeCube_iff_dist_le _ _ (by positivity), dist_comm] at hy
  obtain ⟨k, hk, he, hprev⟩ := first_inward r z hz t.2 v
    ((mem_innerBox r _).mpr (by linarith))
  let w : Generation k := ⟨v.take k, by rw [List.length_take, Nat.min_eq_left hk]⟩
  have ht : w.val ++ v.drop k ∈ ordinaryTree t.1 := by simpa [w] using hv
  refine ⟨k, by omega, w, ⟨Descriptive.Tree.mem_of_append ht, ?_, ?_⟩, ?_⟩
  · rw [Ord.linePath_last, mem_innerBox]
    exact he.le
  · intro i
    change position z t.2 ((v.take k).take i) ∉ innerBox r
    rw [List.take_take, Nat.min_eq_left i.isLt.le]
    exact hprev _ i.isLt
  · have hs : w.val ++ v.drop k = v := List.take_append_drop _ _
    rw [← hs, Ord.position_subtree, dist_zero_right] at hy
    change dist (position z t.2 w.val) 0 = _ at he
    rw [dist_zero_right] at he
    have hrad : (r : ℝ) ≤ dist (position 0 (Ord.subtree w.val t).2 (v.drop k)) 0 := by
      rw [dist_zero_right]
      have htri (a b : Site 5) : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (a + b) b
      linarith only [he, hy, htri (position z t.2 w.val)
        (position 0 (Ord.subtree w.val t).2 (v.drop k))]
    unfold Ord.radius
    refine le_iSup_of_le (v.drop k) ?_
    rw [ite_eq_left ((Ord.mem_subtree t _ _).mp ht).2]
    exact ENNReal.ofReal_le_ofReal hrad

private theorem blockHit_far (p : CriticalOffspring) (r : ℕ) (z : Site 5)
    (hz : z ∉ innerBox r) :
    Ord.law p 5 (blockHit r z) ≤ Ord.hitBy z (innerBox r) (2 * r^2) *
      Ord.law p 5 {t | ENNReal.ofReal (r : ℝ) ≤ Ord.radius t} := by
  let B := {t : Ord.Sample 5 | ENNReal.ofReal (r : ℝ) ≤ Ord.radius t}
  have hB : MeasurableSet B := measurableSet_le measurable_const Ord.measurable_radius
  rw [← Ord.markedEntrantsBy_mean p z _ _ B hB,
    ← lintegral_indicator_one (measurableSet_blockHit r z)]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ blockHit r z
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    obtain ⟨k, hk, w, hw, hs⟩ := far_witness r z hz t ht
    have he : t ∈ Ord.entrance z (innerBox r) w ∩ Ord.subtree w.val ⁻¹' B := ⟨hw, hs⟩
    unfold Ord.markedEntrantsBy
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    refine le_trans ?_ (ENNReal.le_tsum w)
    rw [Set.indicator_of_mem he, Pi.one_apply]
  · rw [Set.indicator_of_notMem ht]
    exact bot_le

/-! ### A finite-horizon walk after entrance

Peel off independent steps until the first visit to the inner box.
At that point there are at most 2r² steps left. The squared displacement
has expectation equal to the remaining number of steps. -/

private def endIn (Q : Finset (Site 5)) (z : Site 5) (m : ℕ) : Set (Fin m → Dir 5) :=
  {u | z + pos u m ∈ Q}

private def enterBy (A : Set (Site 5)) (z : Site 5) (m : ℕ) : Set (Fin m → Dir 5) :=
  {u | ∃ i ≤ m, z + pos u i ∈ A}

private theorem hitBy_words (A : Set (Site 5)) (z : Site 5) (m : ℕ) :
    Ord.hitBy z A m = walkLaw 5 m (enterBy A z m) := by
  rw [Ord.hitBy, Ord.walkPathLaw, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  congr 1
  ext u
  change (∃ i : Fin (m+1), z + pos u i ∈ A) ↔ ∃ i ≤ m, z + pos u i ∈ A
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Nat.le_of_lt_succ i.isLt, hi⟩,
    fun ⟨i, hi, ha⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, ha⟩⟩

-- Specialize the bounded stopping formula to the deterministic horizon.
open BRW.Ord (stop) in
open private stop_spec stopped_sqNorm_mean from BRW.OrdinaryStopping in
private theorem displacement_mean (m : ℕ) :
    (∫ u, sqNorm (pos u m) ∂walkLaw 5 m) = (m : ℝ) := by
  have ht (u : Fin m → Dir 5) : stop ∅ u = m :=
    (stop_spec ∅ u).2.1.resolve_right (Set.notMem_empty _)
  simpa [ht] using stopped_sqNorm_mean (∅ : Set (Site 5)) m

open private dist_sq_le_sqNorm from BRW.OrdinaryStopping in
private theorem endIn_half (r : ℕ) (hr : 0 < r) (z : Site 5) (hz : z ∈ innerBox r)
    (m : ℕ) (hm : m ≤ 2 * r^2) :
    1 ≤ 2 * walkLaw 5 m (endIn (latticeCube 0 (4 * (r : ℝ))) z m) := by
  let S := endIn (latticeCube 0 (4 * (r : ℝ))) z m
  have hS := (Set.to_countable S).measurableSet
  have hb : (walkLaw 5 m).real Sᶜ * (2 * (r : ℝ))^2 ≤ (m : ℝ) := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hS.compl, ← displacement_mean m]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro u
    by_cases hu : u ∈ Sᶜ
    · rw [Set.indicator_of_mem hu]
      have hd : 2 * (r : ℝ) ≤ dist (pos u m) 0 := by
        by_contra! h
        apply hu
        refine (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr ?_
        have h₁ := (mem_innerBox r z).mp hz
        rw [dist_comm, dist_zero_right]
        rw [dist_zero_right] at h₁ h
        exact (norm_add_le _ _).trans (by linarith)
      exact (pow_le_pow_left₀ (by positivity) hd 2).trans (dist_sq_le_sqNorm _)
    · rw [Set.indicator_of_notMem hu]
      exact sqNorm_nonneg _
  rw [probReal_compl_eq_one_sub hS] at hb
  have hm' : (m : ℝ) ≤ 2 * (r : ℝ)^2 := by exact_mod_cast hm
  change 1 ≤ 2 * walkLaw 5 m S
  apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def]
  apply le_of_mul_le_mul_right _ (show 0 < (r : ℝ)^2 by positivity)
  linarith only [hb, hm']

private theorem walk_step (m : ℕ) (S : Set (Fin (m+1) → Dir 5)) :
    walkLaw 5 (m+1) S = ∫⁻ a, walkLaw 5 m {u | Fin.cons a u ∈ S} ∂stepLaw 5 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ Dir 5) 0
  have hp : MeasurePreserving e.symm ((stepLaw 5).prod (walkLaw 5 m)) (walkLaw 5 (m+1)) := by
    rw [walkLaw_eq_pi, walkLaw_eq_pi]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ stepLaw 5) 0).symm
  have hS := (Set.to_countable S).measurableSet
  rw [← hp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hp.measurable hS)]
  apply lintegral_congr
  intro a
  congr 1
  ext u
  have he : e.symm (a, u) = Fin.cons a u := by
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.consEquiv]
  exact iff_of_eq (congrArg (· ∈ S) he)

private theorem walk_cons {m : ℕ} (z : Site 5) (a : Dir 5) (u : Fin m → Dir 5) (i : ℕ) :
    z + pos (Fin.cons a u : Fin (m+1) → Dir 5) (i+1) = (z + dirVec a) + pos u i := by
  simp [pos, Fin.sum_univ_succ, add_assoc]

private theorem hitBy_le_endIn (r : ℕ) (hr : 0 < r) (z : Site 5)
    (m : ℕ) (hm : m ≤ 2 * r^2) :
    Ord.hitBy z (innerBox r) m ≤
      2 * walkLaw 5 m (endIn (latticeCube 0 (4 * (r : ℝ))) z m) := by
  rw [hitBy_words]
  induction m generalizing z with
  | zero =>
    by_cases hz : z ∈ innerBox r
    · exact prob_le_one.trans (endIn_half r hr z hz 0 hm)
    · have he : enterBy (innerBox r) z 0 = ∅ := by
        ext u
        simp [enterBy, pos_zero, hz]
      rw [he, measure_empty]
      exact bot_le
  | succ m ih =>
    by_cases hz : z ∈ innerBox r
    · exact prob_le_one.trans (endIn_half r hr z hz _ hm)
    rw [walk_step, walk_step, ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun a ↦ ?_
    have hs : {u : Fin m → Dir 5 | Fin.cons a u ∈ enterBy (innerBox r) z (m+1)} ⊆
        enterBy (innerBox r) (z + dirVec a) m := by
      rintro u ⟨_ | i, hi, hu⟩
      · exact (hz (by simpa [pos_zero] using hu)).elim
      · rw [walk_cons] at hu
        exact ⟨i, Nat.le_of_succ_le_succ hi, hu⟩
    refine (measure_mono hs).trans ((ih (z + dirVec a) (by omega)).trans_eq ?_)
    simp only [endIn, Set.mem_ofPred_eq, walk_cons]

-- For each word the endpoint is a translation of the starting site.
private theorem sum_endIn (Q : Finset (Site 5)) (m : ℕ) :
    (∑' z : Site 5, walkLaw 5 m (endIn Q z m)) = (Q.card : ℝ≥0∞) := by
  let f (z : Site 5) (u : Fin m → Dir 5) : ℝ≥0∞ := if z + pos u m ∈ Q then 1 else 0
  have he (z : Site 5) : walkLaw 5 m (endIn Q z m) = ∫⁻ u, f z u ∂walkLaw 5 m := by
    rw [← lintegral_indicator_one (Set.to_countable (endIn Q z m)).measurableSet]
    refine lintegral_congr fun u ↦ ?_
    by_cases h : z + pos u m ∈ Q <;> simp [Set.indicator, endIn, f, h]
  simp_rw [he]
  rw [← lintegral_tsum (f := f) (fun z ↦ (measurable_of_countable _).aemeasurable)]
  have h (u : Fin m → Dir 5) : (∑' z, f z u) = (Q.card : ℝ≥0∞) := by
    refine ((Equiv.addRight (pos u m)).tsum_eq
      (fun y ↦ if y ∈ Q then (1 : ℝ≥0∞) else 0)).trans ?_
    rw [tsum_eq_sum (s := Q) (fun y hy ↦ ite_eq_right hy)]
    simp
  simp [h]

private theorem hitBy_sum_le (r : ℕ) (hr : 0 < r) :
    (∑' z : Site 5, Ord.hitBy z (innerBox r) (2 * r^2)) ≤
      2 * ((latticeCube (0 : Site 5) (4 * (r : ℝ))).card : ℝ≥0∞) := by
  refine (ENNReal.tsum_le_tsum (fun z ↦ hitBy_le_endIn r hr z _ le_rfl)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, sum_endIn]

/-! ### Summing the two regions and dividing by the block length -/

private theorem cube_volume_bound {A : ℝ} (hA : 0 < A) (r : ℕ) (hr : 0 < r) :
    (((latticeCube (0 : Site 5) (2 * (r : ℝ))).card : ℝ≥0∞) +
      2 * ((latticeCube (0 : Site 5) (4 * (r : ℝ))).card : ℝ≥0∞)) *
        ENNReal.ofReal (A / (r : ℝ)^2) ≤
      ENNReal.ofReal (((5^5 + 2 * 9^5) * A) * (r : ℝ)^3) := by
  let q (a : ℝ) := ((latticeCube (0 : Site 5) (a * (r : ℝ))).card : ℝ)
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have h₂ : q 2 ≤ (5 * (r : ℝ))^5 := by
    refine (card_latticeCube_le _ (by positivity)).trans ?_
    gcongr
    linarith
  have h₄ : q 4 ≤ (9 * (r : ℝ))^5 := by
    refine (card_latticeCube_le _ (by positivity)).trans ?_
    gcongr
    linarith
  have hq : (q 2 + 2 * q 4) * (A / (r : ℝ)^2) ≤
      ((5^5 + 2 * 9^5) * A) * (r : ℝ)^3 := by
    calc
      _ ≤ ((5 * (r : ℝ))^5 + 2 * (9 * (r : ℝ))^5) * (A / (r : ℝ)^2) := by gcongr
      _ = _ := by field_simp
  have hb := ENNReal.ofReal_le_ofReal hq
  unfold q at hb
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at hb
  exact hb

/-- The near part uses survival to r². For the far part we count only
first entrants with a subtree of radius at least r, then sum over starts. -/
theorem blockHit_sum_le (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
      (∑' z : Site 5, Ord.law p 5 (blockHit r z)) ≤ ENNReal.ofReal (C * (r : ℝ)^3) := by
  obtain ⟨A, hA, hs, ht⟩ := Ord.survival_radius (d := 5) p
  refine ⟨(5^5 + 2 * 9^5) * A, by positivity, fun r hr ↦ ?_⟩
  let Q := latticeCube (0 : Site 5) (2 * (r : ℝ))
  let b := ENNReal.ofReal (A / (r : ℝ)^2)
  let P (z : Site 5) := Ord.hitBy z (innerBox r) (2 * r^2)
  have hnear : ordinaryLaw p (ordinaryReachesHeight (r^2)) ≤ b := by
    refine (hs (r^2)).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    exact div_le_div_of_nonneg_left hA.le (by positivity) (by linarith)
  have hfar := ht (r : ℝ) (by exact_mod_cast hr)
  have h (z : Site 5) : Ord.law p 5 (blockHit r z) ≤
      ((if z ∈ Q then 1 else 0) + P z) * b := by
    by_cases hz : z ∈ Q
    · rw [ite_eq_left hz, add_mul, one_mul]
      exact le_add_right ((blockHit_near p r z).trans hnear)
    · rw [ite_eq_right hz, zero_add]
      exact (blockHit_far p r z hz).trans (mul_le_mul_right hfar _)
  have hsum : (∑' z : Site 5, if z ∈ Q then (1 : ℝ≥0∞) else 0) = Q.card := by
    rw [tsum_eq_sum (s := Q) (fun _ hy ↦ ite_eq_right hy)]
    simp
  refine (ENNReal.tsum_le_tsum h).trans ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, hsum]
  refine le_trans ?_ (cube_volume_bound hA r hr)
  exact mul_le_mul_left (add_le_add le_rfl (hitBy_sum_le r hr)) b

private theorem inverseMass_zero_le (p : CriticalOffspring) : inverseMass p 0 ≤ 1 := by
  have he : latticeCube (0 : Site 5) 0 = {0} := by
    ext z
    simp [mem_latticeCube_iff_dist_le _ _ le_rfl]
  have hx : (0 : Site 5) ∈ latticeCube 0 0 := by simp [he]
  simp only [inverseMass, atStarts, Nat.cast_zero, he, Finset.sum_singleton]
  refine le_trans ?_ (show (∫⁻ _ω, (1 : ℝ≥0∞) ∂spatialLaw p 5) ≤ 1 by simp)
  apply lintegral_mono
  intro ω
  change invVisits 0 (eternalTree 0 ω) ≤ 1
  have h := one_le_visitCount 0 0 hx ω
  rw [invVisits, ite_eq_right (zero_lt_one.trans_le h).ne']
  exact ENNReal.inv_le_one.mpr h

/-- Lemma 3.6, equation (inverse), with a common constant including r = 0. -/
theorem reciprocal_visits_bound (p : CriticalOffspring) : ReciprocalVisitsBound p := by
  obtain ⟨C, hC, h⟩ := blockHit_sum_le p
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r ↦ ?_⟩
  by_cases hr : r = 0
  · subst r
    refine (inverseMass_zero_le p).trans ?_
    simp
  have hr' := Nat.pos_of_ne_zero hr
  have hn : ((r^2 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hr)
  have he : ENNReal.ofReal (C * (r : ℝ)^3) =
      ((r^2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal C * r) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
      Nat.cast_pow, pow_succ]
    ac_rfl
  apply (ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _)).mp
  refine ((inverseMass_mul_le p r hr').trans (h r hr')).trans ?_
  rw [he]
  gcongr
  · exact le_max_right _ _
  · exact le_add_self

end BRW.Cut
