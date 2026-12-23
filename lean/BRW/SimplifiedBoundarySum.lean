module

public import BRW.SimplifiedNamedBoundary

@[expose] public section

/-! The ordinary side of the two-tree count is the actual public boundary
sum under one common randomization of the forest. The other side still
uses the reconnected representation of the endpoint cut. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- The distinguished named root of a pooled forest is the tagged root of the first ordinary component. -/
def PoolGeometry.hasRoot (g : PoolGeometry) : Prop := [0]∈g.1 ∧ IsStar (g.1 : Set _) [0]

/-- Public data in one geometry, independent of the leaves used to retrieve its two ordinary samples. -/
def PoolGeometry.observations (g : PoolGeometry) (hr : g.hasRoot) (X : GeometryDraw g) : Observations starDim where
  stars := Set.range fun s : Star (g.1 : Set _) ↦ (X.1 (.inl s),g.2 s.val)
  terminals := Set.range (namedTerminal g.2 X.1)
  root := X.1 (.inl ⟨[0],hr⟩)
  pairs := namedPair g.2 X.1 '' drawPairs X.2

/-- Names of all stars supplied by the first ordinary component in the common forest draw. -/
def PoolGeometry.side (g : PoolGeometry) (X : GeometryDraw g) : Set Name :=
  (fun s : Star (g.1 : Set _) ↦ X.1 (.inl s)) '' {s | s.val.head?=some 0}

/-- A specified, present facing pair reads precisely its term of the public conductance-weighted crossing sum. -/
theorem sharedPairScore_boundary {z : Site starDim} {i : SpatialCutPrefix × SpatialCutPrefix} {g : PoolGeometry}
    (he : poolGeometry z i=g) (hr : g.hasRoot) (hf : facingPrefixes z i.1 i.2) (Φ : TestInput → ℝ≥0∞)
    (X : GeometryDraw g) (hi : Function.Injective X.1) :
    let D := g.observations hr X
    let A := g.side X
    sharedPairScore he hf Φ X =
      ∑' e : NamedEdge starDim, if e∈crossing D A ∧ readsLeaves g X i.1.1.exitWord i.2.1.exitWord e then
        (D.conductance e : ℝ≥0∞) * Φ ⟨D,A,e⟩ else 0 := by
  subst g
  let e₀ := (pooledTest hf X).edge
  have hD : (poolGeometry z i).observations hr X=pooledObservation X := rfl
  have hA : (poolGeometry z i).side X=(pooledTest hf X).rootSide := rfl
  dsimp only
  rw [hD,hA]
  have read (e : NamedEdge starDim) : readsLeaves (poolGeometry z i) X i.1.1.exitWord i.2.1.exitWord e ↔
      pooledPair hf∈X.2 (pairBond i.1) ∧ e₀=e := readsLeaves_iff hf X e
  rw [tsum_eq_single e₀]
  · unfold sharedPairScore
    dsimp only
    split
    next hp =>
      have hp' : pooledPair hf∈X.2 (pairBond i.1) := hp
      have h₀ := pooledPair_crosses hf X hi hp'
      rw [ite_eq_left ⟨h₀,(read _).mpr ⟨hp',rfl⟩⟩,show (pooledObservation X).conductance e₀=_ from pooled_conductance hf X hi]
      rfl
    next hp =>
      have hp' : pooledPair hf∉X.2 (pairBond i.1) := hp
      exact (ite_eq_right (fun h ↦ hp' ((read _).mp h.2).1)).symm
  · intro e he; exact ite_eq_right fun h ↦ he (((read e).mp h.2).2.symm)

/-- Expected public crossing sum for the actual independent ordinary inputs, with every named boundary edge counted once. -/
def forestBoundaryMean (z : Site starDim) (T : Ord.Sample starDim × Ord.Sample starDim) (Φ : TestInput → ℝ≥0∞) : ℝ≥0∞ :=
  let occurs (i : SpatialCutPrefix × SpatialCutPrefix) := T∈i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent
  if ex : ∃ i, occurs i then
    let i := ex.choose
    let g := poolGeometry z i
    ∫⁻ X : GeometryDraw g, ∑' e : NamedEdge starDim,
      let D := g.observations (pooledRoot i.1 i.2).property X
      let A := g.side X
      if e∈crossing D A then (D.conductance e : ℝ≥0∞)*Φ ⟨D,A,e⟩ else 0 ∂treeRandomization g.1 g.2 (geometry_finite g)
  else 0

/-- For each pair of ordinary genealogies the shared leaf sum equals the full public boundary sum under a single draw of every mark and matching. -/
theorem sampledForestSum_eq_boundary (z : Site starDim) (T : Ord.Sample starDim × Ord.Sample starDim) (Φ : TestInput → ℝ≥0∞) :
    sampledForestSum z T Φ=forestBoundaryMean z T Φ := by
  let occurs (i : SpatialCutPrefix × SpatialCutPrefix) := T∈i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent
  unfold sampledForestSum forestBoundaryMean
  by_cases ex : ∃ i, occurs i
  · rw [dite_eq_left ex,dite_eq_left ex]
    let j := ex.choose
    let g := poolGeometry z j
    have hj : occurs j := ex.choose_spec
    let hr : g.hasRoot := (pooledRoot j.1 j.2).property
    apply lintegral_congr_ae
    filter_upwards [treeRandomization_good _ _ (geometry_finite g)] with X hX
    let D := g.observations hr X
    let A := g.side X
    let W (e : NamedEdge starDim) := (D.conductance e : ℝ≥0∞)*Φ ⟨D,A,e⟩
    let R (i : SpatialCutPrefix × SpatialCutPrefix) (e : NamedEdge starDim) := readsLeaves g X i.1.1.exitWord i.2.1.exitWord e
    let H (i : SpatialCutPrefix × SpatialCutPrefix) (e : NamedEdge starDim) := if e∈crossing D A ∧ occurs i ∧ R i e then W e else 0
    have row (i : SpatialCutPrefix × SpatialCutPrefix) :
        (if h : occurs i ∧ facingPrefixes z i.1 i.2 then sharedPairScore (poolGeometry_eq z h.1 hj) h.2 Φ X else 0) = ∑' e, H i e := by
      by_cases hi : occurs i
      · by_cases hf : facingPrefixes z i.1 i.2
        · rw [dite_eq_left ⟨hi,hf⟩,sharedPairScore_boundary _ hr _ _ _ hX.1]
          exact tsum_congr fun e ↦ by simp only [H,hi,true_and,D,A,W,R]
        · rw [dite_eq_right (fun h ↦ hf h.2)]
          symm; apply ENNReal.tsum_eq_zero.mpr; intro e
          refine ite_eq_right fun h ↦ hf ?_
          have aux {s : PoolGeometry} (hs : poolGeometry z i=s) (Y : GeometryDraw s)
              (he : readsLeaves s Y i.1.1.exitWord i.2.1.exitWord e) : facingPrefixes z i.1 i.2 := by
            subst s; exact readsLeaves_facing Y he
          exact aux (poolGeometry_eq z hi hj) X h.2.2
      · simp [hi,H]
    change (∑' i, if h : occurs i ∧ facingPrefixes z i.1 i.2 then sharedPairScore (poolGeometry_eq z h.1 hj) h.2 Φ X else 0) =
      ∑' e, if e∈crossing D A then W e else 0
    simp_rw [row]
    rw [ENNReal.tsum_comm]
    apply tsum_congr; intro e
    by_cases he : e∈crossing D A
    · have unique := (public_crossing_leaves hj.1 hj.2 X hX.1 hX.2 e).mp he
      obtain ⟨i,hi,hu⟩ := unique
      rw [ite_eq_left he,tsum_eq_single i]
      · exact ite_eq_left ⟨he,hi.1,hi.2⟩
      · intro k hk; exact ite_eq_right fun h ↦ hk (hu k ⟨h.2.1,h.2.2⟩)
    · simp [he,H]
  · rw [dite_eq_right ex,dite_eq_right ex]

/-- The full two-ordinary-tree boundary integral for arbitrary measurable named tests. On the endpoint side the randomization includes the reconnected cut pair. -/
theorem endpoint_forest_boundary_pairlaw (p : CriticalOffspring) (z : Site starDim) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    endpointPairIntegral p z (fun c f ↦ if h : facingPrefixes z c f then ∫⁻ X, Φ (pooledTest h X) ∂joinedPairLaw h else 0) =
      (2 * (starDim : ℝ≥0∞))/(p.μ 0)^2 * ∫⁻ T, forestBoundaryMean z T Φ ∂(Ord.law p starDim).prod (Ord.law p starDim) := by
  rw [endpoint_one_forest_pairlaw p z Φ hΦ]
  exact congrArg ((2 * (starDim : ℝ≥0∞))/(p.μ 0)^2 * ·) (lintegral_congr fun T ↦ sampledForestSum_eq_boundary z T Φ)

/-- Public boundary integral on fixed finite geometry, retaining the canonical named root. -/
def geometryBoundaryValue (g : PoolGeometry) (hr : g.hasRoot) (Φ : TestInput → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ X : GeometryDraw g, ∑' e : NamedEdge starDim,
    let D := g.observations hr X
    let A := g.side X
    if e∈crossing D A then (D.conductance e : ℝ≥0∞)*Φ ⟨D,A,e⟩ else 0 ∂treeRandomization g.1 g.2 (geometry_finite g)

/-- On a finite ordinary tree a prefix chart exists precisely when its root has a child. A sterile root has no incident pair to join. -/
theorem ordinary_prefix_nonempty_iff (X : Ord.Sample starDim) (hx : (ordinaryTree X.1 : Set (List ℕ)).Finite) :
    (∃ c : SpatialCutPrefix, X∈c.ordinaryEvent) ↔ 0<X.1 [] := by
  constructor
  · rintro ⟨c,h⟩
    have leaf := c.ordinaryEvent_leaf h
    obtain ⟨i,u,he⟩ := List.exists_cons_of_ne_nil leaf.1
    have ha : [i]++u∈ordinaryTree X.1 := by simpa [he] using leaf.2.1
    have hroot := (child_mem_ordinaryTree X.1 [] i).mp (Descriptive.Tree.mem_of_append ha)
    exact Nat.zero_lt_of_lt hroot.2
  · intro h
    have h0 : [0]∈ordinaryTree X.1 := (child_mem_ordinaryTree X.1 [] 0).mpr ⟨root_mem_ordinaryTree _,h⟩
    obtain ⟨w,hw,hm⟩ := hx.toFinset.exists_max_image List.length ⟨[0],hx.mem_toFinset.mpr h0⟩
    have hn : w≠[] := by intro e; have hh := hm [0] (hx.mem_toFinset.mpr h0); simp [e] at hh
    have hz : X.1 w=0 := by
      by_contra hp
      have ha := (child_mem_ordinaryTree X.1 w 0).mpr ⟨hx.mem_toFinset.mp hw,Nat.pos_of_ne_zero hp⟩
      have hh := hm (w++[0]) (hx.mem_toFinset.mpr ha); simp at hh
    obtain ⟨c,hc,_⟩ := SpatialCutPrefix.existsUnique_ordinary X (show OrdinaryLeaf X w from ⟨hn,hx.mem_toFinset.mp hw,hz⟩) hx
    exact ⟨c,hc.2⟩

/-- All compatible charts compute the same entire boundary mean at an ordinary pair, with no dependence on how its first leaf was chosen. -/
theorem forestBoundaryMean_on {z : Site starDim} {T : Ord.Sample starDim × Ord.Sample starDim} {i : SpatialCutPrefix × SpatialCutPrefix}
    (hi : T∈i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent) (Φ : TestInput → ℝ≥0∞) :
    forestBoundaryMean z T Φ=geometryBoundaryValue (poolGeometry z i) (pooledRoot i.1 i.2).property Φ := by
  let ex : ∃ j : SpatialCutPrefix × SpatialCutPrefix, T∈j.1.ordinaryEvent ×ˢ j.2.ordinaryEvent := ⟨i,hi⟩
  rw [forestBoundaryMean,dite_eq_left ex]
  have congrValue {g g' : PoolGeometry} (h : g=g') (hr : g.hasRoot) (hr' : g'.hasRoot) :
      geometryBoundaryValue g hr Φ=geometryBoundaryValue g' hr' Φ := by cases h; rfl
  exact congrValue (poolGeometry_eq z ex.choose_spec hi) _ _

/-- The full public boundary mean is a measurable function of the two ordinary inputs. Measurability follows from agreement on their countable prefix cylinders. -/
theorem measurable_forestBoundaryMean (z : Site starDim) (Φ : TestInput → ℝ≥0∞) :
    Measurable (fun T ↦ forestBoundaryMean z T Φ) := by
  let E (i : SpatialCutPrefix × SpatialCutPrefix) := i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent
  let V (i : SpatialCutPrefix × SpatialCutPrefix) := geometryBoundaryValue (poolGeometry z i) (pooledRoot i.1 i.2).property Φ
  have hm i : MeasurableSet (E i) := i.1.measurableSet_ordinaryEvent.prod i.2.measurableSet_ordinaryEvent
  have value {T i} (hi : T∈E i) : forestBoundaryMean z T Φ=V i := forestBoundaryMean_on (z := z) hi Φ
  intro B _
  have he : (fun T ↦ forestBoundaryMean z T Φ) ⁻¹' B =
      (⋃ i, if V i∈B then E i else ∅) ∪ ((⋃ i, E i)ᶜ ∩ {T | (0 : ℝ≥0∞)∈B}) := by
    ext T
    by_cases h : ∃ i, T∈E i
    · obtain ⟨i,hi⟩ := h
      have hU : T∈⋃ j, E j := Set.mem_iUnion.mpr ⟨i,hi⟩
      change forestBoundaryMean z T Φ∈B ↔ _
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,hU,not_true_eq_false,false_and,or_false,Set.mem_iUnion]
      constructor
      · intro hh
        have hv : V i∈B := (value hi) ▸ hh
        exact ⟨i,by rw [ite_eq_left hv]; exact hi⟩
      · rintro ⟨j,hj⟩
        by_cases hv : V j∈B
        · rw [ite_eq_left hv] at hj; rw [value hj]; exact hv
        · simp [hv] at hj
    · have hU : T∉⋃ j, E j := fun h' ↦ h (Set.mem_iUnion.mp h')
      have hE (i) : T∉E i := fun hi ↦ h ⟨i,hi⟩
      change forestBoundaryMean z T Φ∈B ↔ _
      rw [forestBoundaryMean,dite_eq_right h]
      simp only [Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_compl_iff,hU,not_false_eq_true,true_and,Set.mem_ofPred_eq]
      exact ⟨Or.inr,fun hh ↦ hh.elim (fun ⟨i,hi⟩ ↦ by split at hi <;> simp_all) id⟩
  rw [he]
  exact (MeasurableSet.iUnion fun i ↦ by split <;> first | exact hm i | exact MeasurableSet.empty).union
    ((MeasurableSet.iUnion hm).compl.inter (MeasurableSet.const _))

end BRW.Simplified
