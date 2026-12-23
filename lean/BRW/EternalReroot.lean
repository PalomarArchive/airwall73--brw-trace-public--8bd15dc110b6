module

public import BRW.EternalAncestor
import all BRW.EternalAncestor

@[expose] public section

/-! Averaging over visits, Lemma 3.5 of the revised paper. We group ordered
pairs by the distances to their first common ancestor. The parent direction
is used for this decomposition only. The final tests live on spatial
isomorphism classes and keep all absolute positions fixed. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal BigOperators Classical

namespace BRW.Cut

variable [ambientStar : StarDimension]

/-! ### First meeting of two parent chains -/

private def level (u : Address) : ℤ := (u.1 : ℤ) - u.2.length

private theorem level_parent (u : Address) : level (parent u) = level u + 1 := by
  rcases u with ⟨n, _ | ⟨j, w⟩⟩ <;> simp [parent, level]
  omega

private theorem level_iterate (i : ℕ) (u : Address) :
    level (parent^[i] u) = level u + i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', level_parent, ih]; omega

open private parent_append from BRW.EternalAncestor in
private theorem reach_spine (n : ℕ) (w : List ℕ) (k : ℕ) :
    parent^[k + w.length] (n, w) = (n + k, []) := by
  have h : parent^[w.length] (n, w) = (n, []) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w j ih =>
      rw [List.length_append, List.length_singleton, Function.iterate_succ_apply,
        parent_append, ih]
  rw [Function.iterate_add_apply, h]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Minimize the total distance along the two parent chains. The difference
of the two distances is fixed by the levels of the endpoints. -/
def FirstMeet (u v : Address) (d : ℕ × ℕ) : Prop :=
  parent^[d.1] u = parent^[d.2] v ∧
  ∀ i j : ℕ, parent^[i] u = parent^[j] v → d.1 + d.2 ≤ i + j

theorem unique_firstMeet (u v : Address) : ∃! d, FirstMeet u v d := by
  let P := fun s : ℕ ↦ ∃ i j : ℕ, parent^[i] u = parent^[j] v ∧ i + j = s
  have hP : ∃ s, P s := by
    obtain ⟨n, w⟩ := u
    obtain ⟨m, t⟩ := v
    exact ⟨_, m + w.length, n + t.length, by rw [reach_spine, reach_spine, add_comm n m], rfl⟩
  obtain ⟨i, j, hij, hs⟩ := Nat.find_spec hP
  have hmin (k l : ℕ) (h : parent^[k] u = parent^[l] v) : i + j ≤ k + l := by
    rw [hs]
    exact Nat.find_min' hP ⟨k, l, h, rfl⟩
  refine ⟨(i, j), ⟨hij, hmin⟩, ?_⟩
  rintro ⟨k, l⟩ ⟨hkl, hm⟩
  have he : k + l = i + j := le_antisymm (hm i j hij) (hmin k l hkl)
  have h₁ := congrArg level hij
  have h₂ := congrArg level hkl
  simp only [level_iterate] at h₁ h₂
  exact Prod.ext (show k = i by omega) (show l = j by omega)

def mrcaDistances (u v : Address) : ℕ × ℕ := (unique_firstMeet u v).choose

theorem mrcaDistances_eq_iff (u v : Address) (d : ℕ × ℕ) :
    mrcaDistances u v = d ↔ FirstMeet u v d := by
  have h := (unique_firstMeet u v).choose_spec
  exact ⟨fun e ↦ e ▸ (show FirstMeet u v (mrcaDistances u v) from h.1),
    fun hd ↦ (h.2 d hd).symm⟩

theorem mrcaDistances_swap (u v : Address) :
    mrcaDistances v u = (mrcaDistances u v).swap := by
  have h := (mrcaDistances_eq_iff u v _).mp rfl
  apply (mrcaDistances_eq_iff _ _ _).mpr
  refine ⟨h.1.symm, fun i j he ↦ ?_⟩
  simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using h.2 j i he.symm

/-- Includes the diagonal at i = 0. Swapping gives the other ancestry order. -/
theorem mrcaDistances_ancestor (u : Address) (i : ℕ) :
    mrcaDistances u (parent^[i] u) = (i, 0) := by
  apply (mrcaDistances_eq_iff _ _ _).mpr
  refine ⟨rfl, fun k l h ↦ ?_⟩
  have he := congrArg level h
  simp only [level_iterate] at he
  change i + 0 ≤ k + l
  omega

theorem ParentIso.mrcaDistances_eq {x ω z η} (E : ParentIso x ω z η)
    (u v : (eternalTree x ω).vertices) :
    mrcaDistances u v = mrcaDistances (E.e u) (E.e v) := by
  have lift (i j : ℕ) : parent^[i] u.val = parent^[j] v.val ↔
      parent^[i] (E.e u).val = parent^[j] (E.e v).val := by
    simp only [← anc_val, ← Subtype.ext_iff, ← E.anc_eq, EmbeddingLike.apply_eq_iff_eq]
  have h := (mrcaDistances_eq_iff (E.e u) (E.e v) _).mp rfl
  exact (mrcaDistances_eq_iff _ _ _).mpr
    ⟨(lift _ _).mpr h.1, fun i j he ↦ h.2 i j ((lift i j).mp he)⟩

/-! ### Moving an ordered pair to its first common ancestor -/

def pairedMass (p : CriticalOffspring) (B : BiClass starDim → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : Site starDim, ∫⁻ ω, ∑' v : (eternalTree x ω).vertices,
    B (at2 (eternalTree x ω) (originVertex x ω) v) ∂spatialLaw p starDim

-- The upper endpoint is already determined by the first mark and d.1.
-- For fixed addresses the distance check is independent of the sample.
private def blockTest (B : BiClass starDim → ℝ≥0∞) (d : ℕ × ℕ) : OrientedTest :=
  fun x ω _ u ↦ ∑' v : Address, if mrcaDistances u v = d then biTest B x ω u v else 0

private theorem blockTest_apply (B : BiClass starDim → ℝ≥0∞) (d : ℕ × ℕ)
    (x : Site starDim) (ω : SpatialSample starDim) (a u : (eternalTree x ω).vertices) :
    blockTest B d x ω a u = ∑' v : (eternalTree x ω).vertices,
      if mrcaDistances u v = d then B (at2 (eternalTree x ω) u v) else 0 := by
  let f (v : Address) := if mrcaDistances u v = d then biTest B x ω u v else 0
  have hs : Function.support f ⊆ (eternalTree x ω).vertices := by
    intro v hv
    by_contra h
    exact hv (by simp [f, biTest, h])
  refine (tsum_subtype_eq_of_support_subset hs).symm.trans ?_
  exact tsum_congr fun v ↦ by simp only [f, biTest_apply]

private theorem isOrientedTest_blockTest (B : BiClass starDim → ℝ≥0∞) (hB : Measurable B)
    (d : ℕ × ℕ) : IsOrientedTest (blockTest B d) := by
  constructor
  · intro x a u
    exact Measurable.tsum fun v ↦ Measurable.ite (MeasurableSet.const _)
      ((isOrientedTest_biTest B hB).measurable x u v) measurable_const
  · intro x ω z η E a u
    rw [blockTest_apply, blockTest_apply, ← E.e.tsum_eq]
    apply tsum_congr
    intro v
    rw [E.mrcaDistances_eq, E.at2_eq]

private theorem blockTest_desc (B : BiClass starDim → ℝ≥0∞) (d : ℕ × ℕ)
    (z : Site starDim) (ω : SpatialSample starDim) (a : (eternalTree z ω).vertices)
    (u : desc z ω d.1 a) :
    blockTest B d z ω a u.val = ∑' v : desc z ω d.2 a,
      if mrcaDistances u.val v.val = d then B (at2 (eternalTree z ω) u.val v.val) else 0 := by
  rw [blockTest_apply]
  symm
  refine tsum_subtype_eq_of_support_subset (s := desc z ω d.2 a)
    (f := fun v : (eternalTree z ω).vertices ↦
      if mrcaDistances u.val v = d then B (at2 (eternalTree z ω) u.val v) else 0) ?_
  intro v hv
  have hd : mrcaDistances u.val v = d := by
    by_contra h
    exact hv (ite_eq_right h)
  have he := ((mrcaDistances_eq_iff _ _ _).mp hd).1
  change anc z ω d.2 v = a
  refine Eq.trans ?_ (show anc z ω d.1 u.val = a from u.property)
  rw [Subtype.ext_iff, anc_val, anc_val, he]

/-- Contribution with ordered distances d from the two marks to their MRCA. -/
def pairBlock (p : CriticalOffspring) (B : BiClass starDim → ℝ≥0∞) (d : ℕ × ℕ) : ℝ≥0∞ :=
  ∑' x : Site starDim, ∫⁻ ω, ∑' v : (eternalTree x ω).vertices,
    if mrcaDistances (originVertex x ω) v = d then
      B (at2 (eternalTree x ω) (originVertex x ω) v) else 0 ∂spatialLaw p starDim

/-- The bijection sends a vertex to its distance pair and itself in that
fiber. The inverse just forgets the distances. -/
theorem pairedMass_eq_tsum (p : CriticalOffspring) (B : BiClass starDim → ℝ≥0∞)
    (hB : Measurable B) : pairedMass p B = ∑' d, pairBlock p B d := by
  let G (d : ℕ × ℕ) (x : Site starDim) (ω : SpatialSample starDim) :=
    blockTest B d x ω (anc x ω d.1 (originVertex x ω)) (originVertex x ω)
  have hm (d x) : Measurable (G d x) := by
    simp only [G, anc_origin_val]
    exact (isOrientedTest_blockTest B hB d).measurable x (d.1, []) (0, [])
  have expand (x : Site starDim) (ω : SpatialSample starDim) :
      (∑' v : (eternalTree x ω).vertices, B (at2 (eternalTree x ω) (originVertex x ω) v)) =
        ∑' d, G d x ω := by
    let g (v : (eternalTree x ω).vertices) := mrcaDistances (originVertex x ω) v
    let f (v : (eternalTree x ω).vertices) := B (at2 (eternalTree x ω) (originVertex x ω) v)
    rw [← (Equiv.sigmaFiberEquiv g).tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun d ↦ (tsum_subtype {v | g v = d} f).trans ?_
    simp only [G, blockTest_apply, Set.indicator, Set.mem_ofPred_eq, g, f]
  calc
    pairedMass p B = ∑' x, ∑' d, ∫⁻ ω, G d x ω ∂spatialLaw p starDim := by
      unfold pairedMass
      apply tsum_congr
      intro x
      simp_rw [expand]
      exact lintegral_tsum (f := fun d ↦ G d x) (fun d ↦ (hm d x).aemeasurable)
    _ = ∑' d, ∑' x, ∫⁻ ω, G d x ω ∂spatialLaw p starDim := ENNReal.tsum_comm
    _ = _ := by simp only [G, blockTest_apply, pairBlock]

/-- Equation (ancestor) moves the root to the first meeting. Both marks now
range over descendants of the new root, with the first-meeting guard. -/
theorem pairBlock_transport (p : CriticalOffspring) (B : BiClass starDim → ℝ≥0∞)
    (hB : Measurable B) (d : ℕ × ℕ) :
    pairBlock p B d = ∑' z : Site starDim, ∫⁻ ω,
      ∑' u : desc z ω d.1 (originVertex z ω), ∑' v : desc z ω d.2 (originVertex z ω),
        if mrcaDistances u.val v.val = d then B (at2 (eternalTree z ω) u.val v.val) else 0
      ∂spatialLaw p starDim := by
  refine Eq.trans ?_ ((ancestor_transport_oriented p d.1 (blockTest B d)
    (isOrientedTest_blockTest B hB d)).trans ?_)
  · simp only [pairBlock, blockTest_apply]
  · exact tsum_congr fun z ↦ lintegral_congr fun ω ↦
      tsum_congr fun u ↦ blockTest_desc B d z ω _ u

theorem pairBlock_swap (p : CriticalOffspring) (B : BiClass starDim → ℝ≥0∞)
    (hB : Measurable B) (d : ℕ × ℕ) :
    pairBlock p B d = pairBlock p (B ∘ swap2) d.swap := by
  rw [pairBlock_transport p B hB, pairBlock_transport p _ (hB.comp measurable_swap2)]
  refine tsum_congr fun z ↦ lintegral_congr fun ω ↦ ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v ↦ tsum_congr fun u ↦ ?_
  simp only [Function.comp_apply, swap2_at2, mrcaDistances_swap u.val v.val, Prod.swap_inj]

/-- Mass transport for arbitrary nonnegative measurable spatial pair tests. -/
theorem pair_swap (p : CriticalOffspring) (B : BiClass starDim → ℝ≥0∞)
    (hB : Measurable B) : pairedMass p B = pairedMass p (B ∘ swap2) := by
  rw [pairedMass_eq_tsum p B hB, pairedMass_eq_tsum p _ (hB.comp measurable_swap2)]
  exact (tsum_congr (pairBlock_swap p B hB)).trans
    ((Equiv.prodComm ℕ ℕ).tsum_eq (pairBlock p (B ∘ swap2)))

/-! ### Averaging over visits -/

section Measurability

local instance instMeasurableSpaceAddress_eternalReroot : MeasurableSpace Address := ⊤
local instance instDiscreteMeasurableSpaceAddress_eternalReroot : DiscreteMeasurableSpace Address := ⟨fun _ ↦ trivial⟩

private theorem measurable_treeCode :
    Measurable (fun T : SpatialTree starDim ↦
      (T.vertices, {p : Address × Address | T.graph.Adj p.1 p.2}, T.site)) :=
  comap_measurable _

theorem measurable_rootAt {Ω : Type*} [MeasurableSpace Ω] {T : Ω → SpatialTree starDim}
    (a : ∀ t, (T t).vertices) (hT : Measurable T)
    (ha : Measurable fun t ↦ (a t).val) :
    Measurable (fun t ↦ rootAt (T t) (a t)) := by
  have h := measurable_treeCode.comp hT
  have hp : Measurable (fun t ↦ (⟨T t, a t⟩ : PointedTree starDim)) :=
    measurable_comap_iff.mpr (h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.prodMk ha)))
  exact measurable_quot_mk.comp hp

theorem measurable_reroot_integrands (x : Site starDim) (r : ℝ)
    {F : RootedTreeClass starDim → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun ω ↦ F (rootAt (eternalTree x ω) (originVertex x ω))) ∧
    Measurable (fun ω ↦ invVisits r (eternalTree x ω) * visitSum r (eternalTree x ω) F) :=
  ⟨hF.comp (measurable_rootAt (originVertex x) (measurable_eternalTree x) measurable_const),
    ((measurable_invVisits r).mul (measurable_visitSum r hF)).comp (measurable_eternalTree x)⟩

/-- The two visits are tested on the same spatial representative. The
reciprocal is zero at zero visits, also when the marked score is infinite. -/
private def visitPair (r : ℝ) (F : RootedTreeClass starDim → ℝ≥0∞) : BiClass starDim → ℝ≥0∞ :=
  Quot.lift (fun s ↦
    if dist 0 (s.tree.site s.first) ≤ r ∧ dist 0 (s.tree.site s.second) ≤ r
    then invVisits r s.tree * F (rootAt s.tree s.first) else 0) (by
      rintro s t ⟨e, hu, hv, hs, hg⟩
      have h : SameRootedTree (⟨s.tree, s.first⟩ : PointedTree starDim) ⟨t.tree, t.first⟩ :=
        ⟨e, hu, hs, hg⟩
      have hi : invVisits r s.tree = invVisits r t.tree := h.invVisits_eq r
      have he : rootAt s.tree s.first = rootAt t.tree t.first := Quot.sound h
      rw [hi, he, ← hu, ← hv, hs, hs])

private theorem measurable_visitPair (r : ℝ) {F : RootedTreeClass starDim → ℝ≥0∞}
    (hF : Measurable F) : Measurable (visitPair r F) := by
  have h : Measurable (fun s : TwoPointedTree starDim ↦ (s.tree, s.first.val, s.second.val)) :=
    comap_measurable _
  have ev : Measurable (fun p : Address × SpatialTree starDim ↦ p.2.site p.1) :=
    measurable_from_prod_countable_right fun a ↦
      (measurable_pi_apply a).comp measurable_treeCode.snd.snd
  have hQ := (Set.to_countable {x : Site starDim | dist 0 x ≤ r}).measurableSet
  have hb := ((ev.comp (h.snd.fst.prodMk h.fst)) hQ).inter
    ((ev.comp (h.snd.snd.prodMk h.fst)) hQ)
  have hv := hF.comp (measurable_rootAt (T := TwoPointedTree.tree)
    TwoPointedTree.first h.fst h.snd.fst)
  have hm : Measurable (fun s : TwoPointedTree starDim ↦
      if dist 0 (s.tree.site s.first) ≤ r ∧ dist 0 (s.tree.site s.second) ≤ r
      then invVisits r s.tree * F (rootAt s.tree s.first) else 0) :=
    Measurable.ite hb (((measurable_invVisits r).comp h.fst).mul hv) measurable_const
  exact fun _ hs ↦ hm hs

end Measurability

private theorem visitPair_at2 (r : ℝ) (hr : 0 ≤ r) (F : RootedTreeClass starDim → ℝ≥0∞)
    (T : SpatialTree starDim) (u v : T.vertices) :
    visitPair r F (at2 T u v) =
      if T.site u ∈ latticeCube 0 r ∧ T.site v ∈ latticeCube 0 r
      then invVisits r T * F (rootAt T u) else 0 := by
  simp only [visitPair, at2, mem_latticeCube_iff_dist_le _ _ hr]

theorem visitAverage_zero (r : ℝ) (T : SpatialTree starDim) (F : RootedTreeClass starDim → ℝ≥0∞)
    (h : visitCount r T = 0) : invVisits r T * visitSum r T F = 0 := by
  simp [invVisits, h]

-- In either order the first mark forces the starting site into the cube.
-- The second mark restricts the vertex sum to the subtype of actual visits.
private theorem pairedMass_visits (p : CriticalOffspring) (r : ℝ) (B : BiClass starDim → ℝ≥0∞)
    (G : ∀ T : SpatialTree starDim, T.vertices → T.vertices → ℝ≥0∞)
    (h : ∀ (T : SpatialTree starDim) (u v : T.vertices), B (at2 T u v) =
      if T.site u ∈ latticeCube 0 r ∧ T.site v ∈ latticeCube 0 r
      then invVisits r T * G T u v else 0) :
    pairedMass p B = atStarts p r (fun x ω ↦ invVisits r (eternalTree x ω) *
      ∑' v : visitSet r (eternalTree x ω), G (eternalTree x ω) (originVertex x ω) v.val) := by
  unfold pairedMass atStarts
  simp_rw [h, origin_site]
  rw [tsum_eq_sum (s := latticeCube (0 : Site starDim) r) (fun x hx ↦ by simp [hx])]
  apply Finset.sum_congr rfl
  intro x hx
  apply lintegral_congr
  intro ω
  rw [tsum_subtype (visitSet r _) (G _ _), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : (eternalTree x ω).site v ∈ latticeCube 0 r <;>
    simp [hx, visitSet, Set.indicator, hv]

private theorem visitSum_const (r : ℝ) (T : SpatialTree starDim) (c : ℝ≥0∞) :
    (∑' _ : visitSet r T, c) = visitCount r T * c := by
  rw [← visitSum_one, visitSum, ← ENNReal.tsum_mul_right]
  simp only [one_mul]

/-- Lemma 3.5, equation (reroot). The expectations may be infinite. Only
the visit count is cancelled, on the full-measure set where it is finite
and the starting site supplies at least one visit. -/
theorem reroot_visits (p : CriticalOffspring) (r : ℝ) (hr : 0 ≤ r)
    (F : RootedTreeClass starDim → ℝ≥0∞) (hF : Measurable F) :
    atStarts p r (fun x ω ↦ F (rootAt (eternalTree x ω) (originVertex x ω))) =
    atStarts p r (fun x ω ↦
      invVisits r (eternalTree x ω) * visitSum r (eternalTree x ω) F) := by
  have h := pair_swap p (visitPair r F) (measurable_visitPair r hF)
  rw [pairedMass_visits p r _ (fun T u _ ↦ F (rootAt T u)) (visitPair_at2 r hr F),
    pairedMass_visits p r _ (fun T _ v ↦ F (rootAt T v)) (by
      intro T u v
      simp only [Function.comp_apply, swap2_at2, visitPair_at2 r hr, and_comm])] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro x hx
  apply lintegral_congr_ae
  filter_upwards [visits_finite_ae p x r] with ω hfin
  have hpos := (lt_of_lt_of_le zero_lt_one (one_le_visitCount x r hx ω)).ne'
  rw [visitSum_const, ← mul_assoc, invVisits, ite_eq_right hpos,
    ENNReal.inv_mul_cancel hpos hfin.ne, one_mul]

end BRW.Cut
