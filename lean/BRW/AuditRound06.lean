module

public import BRW.EternalReroot
import all BRW.EternalAncestor
import all BRW.EternalVisits

@[expose] public section

noncomputable section
open LatticeProb MeasureTheory BRW BRW.Cut
open scoped ENNReal BigOperators Classical
namespace Round06

def L (p : CriticalOffspring) (r : ℝ) (F : RootedTreeClass 5 → ℝ≥0∞) :=
  atStarts p r (fun x ω ↦ F (rootAt (eternalTree x ω) (originVertex x ω)))

def R (p : CriticalOffspring) (r : ℝ) (F : RootedTreeClass 5 → ℝ≥0∞) :=
  atStarts p r (fun x ω ↦ invVisits r (eternalTree x ω) * visitSum r (eternalTree x ω) F)

-- (a) Compute each integral before counting the starting sites.
def unitScore : RootedTreeClass 5 → ℝ≥0∞ := fun _ ↦ 1

lemma unit_average (p : CriticalOffspring) (r : ℝ) (x : Site 5) (hx : x ∈ latticeCube 0 r) :
    (∫⁻ ω, invVisits r (eternalTree x ω) * visitSum r (eternalTree x ω) unitScore
      ∂spatialLaw p 5) = 1 := by
  suffices h : (∫⁻ ω, invVisits r (eternalTree x ω) * visitSum r (eternalTree x ω) unitScore
      ∂spatialLaw p 5) = ∫⁻ _ω, 1 ∂spatialLaw p 5 by simpa using h
  apply lintegral_congr_ae
  filter_upwards [visits_finite_ae p x r] with ω hf
  have hp := (zero_lt_one.trans_le (one_le_visitCount x r hx ω)).ne'
  unfold unitScore
  rw [visitSum_one, invVisits, ite_eq_right hp, ENNReal.inv_mul_cancel hp hf.ne]

theorem unit_box (p : CriticalOffspring) (r : ℝ) :
    L p r unitScore = (latticeCube (0 : Site 5) r).card ∧
    R p r unitScore = (latticeCube (0 : Site 5) r).card := by
  constructor
  · simp [L, atStarts, unitScore]
  · unfold R atStarts
    exact (Finset.sum_congr rfl (unit_average p r)).trans (by simp)

theorem constant_counts (p : CriticalOffspring) :
    (L p 0 unitScore = 1 ∧ R p 0 unitScore = 1) ∧
    (L p 1 unitScore = 243 ∧ R p 1 unitScore = 243) ∧
    (L p 2 unitScore = 3125 ∧ R p 2 unitScore = 3125) := by
  simp only [(unit_box p _).1, (unit_box p _).2]
  norm_num [latticeCube, Pi.card_Icc, Int.card_Icc]

-- (b) The entry K(x,y) counts all visits to y, normalized on each sample.
def point (y : Site 5) : RootedTreeClass 5 → ℝ≥0∞ :=
  Quot.lift (fun s ↦ if s.tree.site s.root = y then 1 else 0) (by
    rintro s t ⟨e, h, hs, _⟩
    rw [← h, hs])

local instance : MeasurableSpace Address := ⊤
local instance : DiscreteMeasurableSpace Address := ⟨fun _ ↦ trivial⟩

lemma measurable_point (y : Site 5) : Measurable (point y) := by
  have h : Measurable (fun t : PointedTree 5 ↦ (t.tree.vertices,
      {p : Address × Address | t.tree.graph.Adj p.1 p.2}, t.tree.site, t.root.val)) :=
    comap_measurable _
  have ev : Measurable (fun p : Address × (Address → Site 5) ↦ p.2 p.1) :=
    measurable_from_prod_countable_right fun a ↦ measurable_pi_apply a
  have hm : Measurable (fun t : PointedTree 5 ↦
      if t.tree.site t.root = y then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_eq_fun (ev.comp (h.snd.snd.snd.prodMk h.snd.snd.fst))
      measurable_const) measurable_const measurable_const
  exact fun _ hs ↦ hm hs

def K (p : CriticalOffspring) (r : ℝ) (x y : Site 5) :=
  ∫⁻ ω, invVisits r (eternalTree x ω) * visitSum r (eternalTree x ω) (point y) ∂spatialLaw p 5

lemma row (p : CriticalOffspring) (r : ℝ) (x : Site 5) (hx : x ∈ latticeCube 0 r) :
    ∑ y ∈ latticeCube 0 r, K p r x y = 1 := by
  have hm (y) : Measurable (fun ω : SpatialSample 5 ↦ invVisits r (eternalTree x ω) *
      visitSum r (eternalTree x ω) (point y)) := ((measurable_invVisits r).mul
        (measurable_visitSum r (measurable_point y))).comp (measurable_eternalTree x)
  unfold K
  rw [← lintegral_finsetSum _ (fun y _ ↦ hm y), ← unit_average p r x hx]
  apply lintegral_congr
  intro ω
  rw [← Finset.mul_sum]
  congr 1
  unfold visitSum
  rw [← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  exact tsum_congr fun v ↦ by simp [point, rootAt, unitScore, show
    (eternalTree x ω).site v.val ∈ latticeCube 0 r from v.property]

-- Independent coordinate calculation. From the origin the split distances
-- for address (n,w) are n and length w. At a new root require distinct
-- first children only when both distances are positive.
def apart (d : ℕ × ℕ) (u v : Address) : Prop :=
  d.1 = 0 ∨ d.2 = 0 ∨ parent^[d.1 - 1] u ≠ parent^[d.2 - 1] v

lemma spine (n k : ℕ) : parent^[k] (n, []) = (n+k, []) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

open private parent_append from BRW.EternalAncestor in
lemma climb (i j n : ℕ) (w : List ℕ) :
    parent^[j] (n,w) = (i,[]) ↔ w.length ≤ j ∧ n + j = i + w.length := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp [spine]
  | append_singleton w k ih =>
    cases j with
    | zero => simp
    | succ j => rw [Function.iterate_succ_apply, parent_append, ih]; simp; omega

lemma origin_split (d : ℕ × ℕ) (v : Address) :
    parent^[d.2] v = (d.1, []) ∧ apart d (0, []) v ↔ d = (v.1, v.2.length) := by
  rcases v with ⟨n,w⟩
  unfold apart
  rw [climb, spine, zero_add, ne_comm, Ne, climb, Prod.ext_iff]
  dsimp only
  omega

def score (r : ℝ) (x y : Site 5) (d : ℕ × ℕ) (T : SpatialTree 5) (u v : Address) :=
  if apart d u v ∧ T.site u = x ∧ T.site v = y then invVisits r T else 0

def H (r : ℝ) (x y : Site 5) (d : ℕ × ℕ) : OrientedTest := fun z ω a u ↦
  ∑' v : Address, if v ∈ (eternalTree z ω).vertices ∧ parent^[d.2] v = a
    then score r x y d (eternalTree z ω) u v else 0

lemma H_desc (r : ℝ) (x y : Site 5) (d : ℕ × ℕ) (z : Site 5) (ω : SpatialSample 5)
    (a : (eternalTree z ω).vertices) (u : Address) :
    H r x y d z ω a u = ∑' v : desc z ω d.2 a, score r x y d (eternalTree z ω) u v.val := by
  let T := eternalTree z ω
  let g (v : Address) := if v ∈ T.vertices ∧ parent^[d.2] v = a.val
    then score r x y d T u v else 0
  let f (v : desc z ω d.2 a) := v.val.val
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext (Subtype.ext he)
  have hs : Function.support g ⊆ Set.range f := by
    intro v hv
    by_cases h : v ∈ T.vertices ∧ parent^[d.2] v = a.val
    · exact ⟨⟨⟨v, h.1⟩, Subtype.ext ((anc_val z ω _ _).trans h.2)⟩, rfl⟩
    · exact (hv (ite_eq_right h)).elim
  refine (hi.tsum_eq hs).symm.trans (tsum_congr fun v ↦ ?_)
  have he := congrArg Subtype.val (show anc z ω d.2 v.val = a from v.property)
  rw [anc_val] at he
  exact ite_eq_left ⟨v.val.property, he⟩

open private measurable_spatialCode from BRW.EternalVisits in
lemma valid (r : ℝ) (x y : Site 5) (d : ℕ × ℕ) : IsOrientedTest (H r x y d) := by
  constructor
  · intro z a u
    have ht := measurable_eternalTree z
    have m (b : Address) := (measurable_pi_apply b).comp (measurable_spatialCode.snd.snd.comp ht)
    apply Measurable.tsum
    intro v
    exact Measurable.ite ((measurable_fst (measurableSet_mem_eternalVertices v)).inter
      (MeasurableSet.const _)) (Measurable.ite ((MeasurableSet.const _).inter
        ((measurableSet_eq_fun (m u) measurable_const).inter
          (measurableSet_eq_fun (m v) measurable_const)))
            ((measurable_invVisits r).comp ht) measurable_const) measurable_const
  · intro z ω z' η E a u
    have eqv (v) : v ∈ visitSet r (eternalTree z ω) ↔ E.e v ∈ visitSet r (eternalTree z' η) := by
      simp only [visitSet, Set.mem_ofPred_eq, E.site]
    have hc : visitCount r (eternalTree z ω) = visitCount r (eternalTree z' η) := by
      rw [← visitSum_one, ← visitSum_one]
      exact (E.e.subtypeEquiv eqv).tsum_eq (fun _ ↦ (1 : ℝ≥0∞))
    have hd (v) : v ∈ desc z ω d.2 a ↔ E.e v ∈ desc z' η d.2 (E.e a) := by
      simp only [desc, Set.mem_ofPred_eq, ← E.anc_eq, EmbeddingLike.apply_eq_iff_eq]
    rw [H_desc, H_desc, ← (E.e.subtypeEquiv hd).tsum_eq]
    refine tsum_congr fun v ↦ ?_
    change _ = score r x y d (eternalTree z' η) (E.e u) (E.e v.val)
    simp only [score, apart, ne_eq, ← anc_val, ← Subtype.ext_iff, ← E.anc_eq,
      EmbeddingLike.apply_eq_iff_eq, E.site, invVisits, hc]

lemma origin_sum (r : ℝ) (x y : Site 5) (hy : y ∈ latticeCube 0 r)
    (z : Site 5) (ω : SpatialSample 5) :
    (∑' d : ℕ × ℕ, H r x y d z ω (d.1, []) (0, [])) =
      if z = x then invVisits r (eternalTree z ω) * visitSum r (eternalTree z ω) (point y)
      else 0 := by
  have h0 : (eternalTree z ω).site (0, []) = z := origin_site z ω
  unfold H
  by_cases hx : z = x
  · rw [ite_eq_left hx, ENNReal.tsum_comm, visitSum_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    let d := (v.1, v.2.length)
    rw [tsum_eq_single d]
    · obtain ⟨he, ha⟩ := (origin_split d v).mpr rfl
      subst x
      by_cases hv : (eternalTree z ω).site v = y <;>
        simp [score, he, ha, h0, point, rootAt, hv, hy, dite_eq_ite, mul_ite]
    · intro t ht
      by_cases h : parent^[t.2] v = (t.1, [])
      · have hn : ¬apart t (0, []) v := fun ha ↦ ht ((origin_split t v).mp ⟨h, ha⟩)
        simp [score, hn]
      · simp [h]
  · simp [score, h0, hx]

lemma entries (p : CriticalOffspring) (r : ℝ) (x y : Site 5) (hy : y ∈ latticeCube 0 r) :
    K p r x y = ∑' d : ℕ × ℕ, ∑' z : Site 5, ∫⁻ ω,
      ∑' u : desc z ω d.1 (originVertex z ω), ∑' v : desc z ω d.2 (originVertex z ω),
        score r x y d (eternalTree z ω) u.val v.val ∂spatialLaw p 5 := by
  let A (d : ℕ × ℕ) (z : Site 5) (ω : SpatialSample 5) := H r x y d z ω (d.1, []) (0, [])
  have hm (d z) : Measurable (A d z) := (valid r x y d).measurable _ _ _
  calc
    K p r x y = ∑' z, ∫⁻ ω, ∑' d, A d z ω ∂spatialLaw p 5 := by
      simp_rw [show ∀ z ω, (∑' d, A d z ω) = _ from origin_sum r x y hy]
      rw [tsum_eq_single x (fun z hz ↦ by simp [hz])]
      simp [K]
    _ = ∑' z, ∑' d, ∫⁻ ω, A d z ω ∂spatialLaw p 5 :=
      tsum_congr fun z ↦ lintegral_tsum (f := fun d ↦ A d z) (fun d ↦ (hm d z).aemeasurable)
    _ = ∑' d, ∑' z, ∫⁻ ω, A d z ω ∂spatialLaw p 5 := ENNReal.tsum_comm
    _ = _ := by
      refine tsum_congr fun d ↦ ?_
      have h := ancestor_transport_oriented p d.1 (H r x y d) (valid r x y d)
      simp only [anc_origin_val] at h
      exact h.trans (tsum_congr fun z ↦ lintegral_congr fun ω ↦
        tsum_congr fun u ↦ H_desc r x y d z ω _ u.val)

lemma balance (p : CriticalOffspring) (r : ℝ) (x y : Site 5)
    (hx : x ∈ latticeCube 0 r) (hy : y ∈ latticeCube 0 r) : K p r x y = K p r y x := by
  rw [entries p r x y hy, entries p r y x hx]
  conv_rhs => rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun d ↦ tsum_congr fun z ↦ lintegral_congr fun ω ↦ ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v ↦ tsum_congr fun u ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, score, apart,
    ne_comm, and_comm, or_left_comm]

theorem point_box (p : CriticalOffspring) (r : ℝ) (y : Site 5) :
    L p r (point y) = (if y ∈ latticeCube 0 r then 1 else 0) ∧
    R p r (point y) = (if y ∈ latticeCube 0 r then 1 else 0) := by
  constructor
  · simp [L, atStarts, point, rootAt]
  · change (∑ x ∈ latticeCube 0 r, K p r x y) = _
    by_cases hy : y ∈ latticeCube 0 r
    · rw [ite_eq_left hy, Finset.sum_congr rfl (fun x hx ↦ balance p r x y hx hy), row p r y hy]
    · have hv (T : SpatialTree 5) (v : visitSet r T) : T.site v.val ≠ y :=
        fun he ↦ hy (he ▸ (show T.site v.val ∈ latticeCube 0 r from v.property))
      simp [K, visitSum, point, rootAt, hv, hy]

#check constant_counts
#check point_box

end Round06
end

-- Translate the five integer coordinates to 0,...,2r.
def countCube (r : ℕ) : ℕ × ℕ :=
  (Fintype.card (Fin 5 → Fin (2*r+1)), ∑ _x : Fin 5 → Fin (2*r+1), (1 : ℕ))

#eval ("r=0", countCube 0)
#eval ("r=1", countCube 1)
#eval ("r=2", countCube 2)

-- y = s e₁. The left side counts matching roots and the right side
-- reduces to one full row of K when y is in the cube, zero otherwise.
def countPoint (s : ℤ) : ℕ × ℕ :=
  (∑ x : Fin 5 → Fin 3,
    if ∀ j, (x j).val - (1 : ℤ) = (if j = 0 then s else 0) then 1 else 0,
    if |s| ≤ 1 then 1 else 0)

#eval ("r=1,y=0", countPoint 0)
#eval ("r=1,y=e1", countPoint 1)
#eval ("r=1,y=2e1", countPoint 2)

#print axioms Round06.constant_counts
#print axioms Round06.point_box

-- Specialize the advertised interface separately from the two calculations.
open LatticeProb BRW BRW.Cut Round06

example (p : CriticalOffspring) (r : ℝ) (hr : 0 ≤ r) :
    L p r unitScore = R p r unitScore :=
  reroot_visits p r hr unitScore measurable_const

example (p : CriticalOffspring) (r : ℝ) (hr : 0 ≤ r) (y : Site 5) :
    L p r (point y) = R p r (point y) :=
  reroot_visits p r hr (point y) (measurable_point y)

#print axioms unique_firstMeet
#print axioms mrcaDistances_eq_iff
#print axioms mrcaDistances_swap
#print axioms mrcaDistances_ancestor
#print axioms ParentIso.mrcaDistances_eq
#print axioms pairedMass_eq_tsum
#print axioms pairBlock_transport
#print axioms pairBlock_swap
#print axioms measurable_rootAt
#print axioms measurable_reroot_integrands
#print axioms visitAverage_zero
#print axioms pair_swap
#print axioms reroot_visits
