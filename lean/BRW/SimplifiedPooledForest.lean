module

public import BRW.SimplifiedPairObservation

@[expose] public section

/-! All facing-leaf choices in an ordinary pair use a single naming and
completion law. The full finite geometry read on a cylinder is independent
of the leaf used to index the cylinder, even at the unused field coordinates. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Finite tagged genealogy and its ambient coordinate function, before a facing pair is selected. -/
abbrev PoolGeometry := Finset (List ℕ) × (List ℕ → Site starDim)

/-- The geometry of the two entire ordinary components recorded on a pair of cylinders. -/
def poolGeometry (z : Site starDim) (i : SpatialCutPrefix × SpatialCutPrefix) : PoolGeometry :=
  (pooledVertices i.1 i.2,pooledSite z i.1 i.2)

/-- Every compatible leaf cylinder reads the same vertex set and the same canonical step field of an ordinary input. -/
theorem ordinary_prefix_geometry {X : Ord.Sample starDim} {a b : SpatialCutPrefix}
    (ha : X∈a.ordinaryEvent) (hb : X∈b.ordinaryEvent) :
    prefixVertices a=prefixVertices b ∧ a.directions=b.directions := by
  have ht := (a.ordinaryEvent_tree ha).symm.trans (b.ordinaryEvent_tree hb)
  have hv w : w∈ordinaryTree a.1.degree ↔ w∈ordinaryTree b.1.degree := Set.ext_iff.mp ht w
  refine ⟨Finset.ext fun w ↦ (mem_prefixVertices a w).trans ((hv w).trans (mem_prefixVertices b w).symm),?_⟩
  funext w
  have he : w∈a.1.steps ↔ w∈b.1.steps := (prefix_steps_iff a w).trans (((hv w).and Iff.rfl).trans (prefix_steps_iff b w).symm)
  by_cases h : w∈a.1.steps
  · have hk := he.mp h
    have eqA := ((a.mem_ordinaryEvent X).mp ha).2.2 ⟨w,h⟩
    have eqB := ((b.mem_ordinaryEvent X).mp hb).2.2 ⟨w,hk⟩
    simpa [SpatialCutPrefix.directions,h,hk] using eqA.symm.trans eqB
  · simp [SpatialCutPrefix.directions,h,mt he.mpr h]

/-- For one ordinary forest all compatible choices yield identical tagged sites and exactly the same types of names and matchings. -/
theorem poolGeometry_eq (z : Site starDim) {i j : SpatialCutPrefix × SpatialCutPrefix} {T : Ord.Sample starDim × Ord.Sample starDim}
    (hi : T∈i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent) (hj : T∈j.1.ordinaryEvent ×ˢ j.2.ordinaryEvent) :
    poolGeometry z i=poolGeometry z j := by
  obtain ⟨hv,hs⟩ := ordinary_prefix_geometry hi.1 hj.1
  obtain ⟨hw,ht⟩ := ordinary_prefix_geometry hi.2 hj.2
  apply Prod.ext
  · change pooledVertices i.1 i.2=pooledVertices j.1 j.2
    simp only [pooledVertices,hv,hw]
  · funext w
    cases w <;> simp [poolGeometry,pooledSite,hs,ht]

/-- The names and all bond completions in a single sample of a finite tagged geometry. -/
abbrev GeometryDraw (g : PoolGeometry) := TreeNames (g.1 : Set _) × BondDraw (g.1 : Set _) g.2

/-- Every finite genealogy has finite fibres, so its pooled randomization can be sampled without choosing any cut. -/
theorem geometry_finite (g : PoolGeometry) (b : Sym2 (Site starDim)) : (bondTerminals g.1 g.2 b).Finite := by
  have h : (Set.univ : Set (Terminal (g.1 : Set _))).Finite := by
    apply ((g.1.finite_toSet.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).preimage Subtype.val_injective.injOn).subset
    intro t _; exact ⟨t.property.1.2.1,Set.mem_univ _⟩
  exact h.subset (Set.subset_univ _)

/-- Conductance-weighted test of one selected leaf pair in an already sampled geometry, transported by equality of the recorded inputs. -/
def sharedPairScore {z : Site starDim} {i : SpatialCutPrefix × SpatialCutPrefix} {g : PoolGeometry}
    (e : poolGeometry z i=g) (h : facingPrefixes z i.1 i.2) (Φ : TestInput → ℝ≥0∞) (X : GeometryDraw g) : ℝ≥0∞ :=
  let Y : PooledDraw z i.1 i.2 := cast (congrArg GeometryDraw e.symm) X
  if pooledPair h∈Y.2 (pairBond i.1) then
    ((4*bondTerminalNumber (pooledVertices i.1 i.2) (pooledSite z i.1 i.2) (pairBond i.1) : ℕ) : ℝ≥0∞) *
      Φ (pooledTest h Y) else 0

/-- A selected-pair score is measurable in the common pooled draw for every measurable full public test. -/
theorem measurable_sharedPairScore {z : Site starDim} {i : SpatialCutPrefix × SpatialCutPrefix} {g : PoolGeometry}
    (e : poolGeometry z i=g) (h : facingPrefixes z i.1 i.2) {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    Measurable (sharedPairScore e h Φ) := by
  subst g
  have hm : Measurable (fun X : PooledDraw z i.1 i.2 ↦ X.2 (pairBond i.1)) := (measurable_pi_apply _).comp measurable_snd
  exact Measurable.ite (hm (measurableSet_mem_finset _)) (measurable_const.mul (measurable_pooled_test h hΦ)) measurable_const

/-- A single mean over all shared names and matchings for a given ordinary forest, summed over the leaf pairs that actually occur. -/
def sampledForestSum (z : Site starDim) (T : Ord.Sample starDim × Ord.Sample starDim) (Φ : TestInput → ℝ≥0∞) : ℝ≥0∞ :=
  let occurs (i : SpatialCutPrefix × SpatialCutPrefix) := T∈i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent
  if ex : ∃ i, occurs i then
    let g := poolGeometry z ex.choose
    ∫⁻ X : GeometryDraw g, ∑' i, if h : occurs i ∧ facingPrefixes z i.1 i.2 then
      sharedPairScore (poolGeometry_eq z h.1 ex.choose_spec) h.2 Φ X else 0 ∂treeRandomization g.1 g.2 (geometry_finite g)
  else 0

/-- The finite endpoint pairlaw with a single joint randomization on each actual two-tree sample, for full measurable observations. -/
theorem endpoint_one_forest_pairlaw (p : CriticalOffspring) (z : Site starDim) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    endpointPairIntegral p z (fun c f ↦ if h : facingPrefixes z c f then ∫⁻ X, Φ (pooledTest h X) ∂joinedPairLaw h else 0) =
      (2 * (starDim : ℝ≥0∞))/(p.μ 0)^2 * ∫⁻ T, sampledForestSum z T Φ ∂(Ord.law p starDim).prod (Ord.law p starDim) := by
  rw [endpoint_named_pairlaw]
  congr 1
  apply lintegral_congr; intro T
  let occurs (i : SpatialCutPrefix × SpatialCutPrefix) := T∈i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent
  by_cases ex : ∃ i, occurs i
  · rw [sampledForestSum,dite_eq_left ex]
    have hm (i : SpatialCutPrefix × SpatialCutPrefix) : Measurable (fun X : GeometryDraw (poolGeometry z ex.choose) ↦
        if h : occurs i ∧ facingPrefixes z i.1 i.2 then sharedPairScore (poolGeometry_eq z h.1 ex.choose_spec) h.2 Φ X else 0) := by
      split <;> first | exact measurable_sharedPairScore _ _ hΦ | exact measurable_const
    rw [lintegral_tsum (fun i ↦ (hm i).aemeasurable)]
    apply tsum_congr; intro i
    by_cases hi : occurs i
    · rw [Set.indicator_of_mem hi]
      by_cases hf : facingPrefixes z i.1 i.2
      · simp only [dite_eq_left hf,dite_eq_left (And.intro hi hf)]
        have eqInt {g : PoolGeometry} (e : poolGeometry z i=g) :
            (∫⁻ X, sharedPairScore e hf Φ X ∂treeRandomization g.1 g.2 (geometry_finite g)) =
              ∫⁻ X : PooledDraw z i.1 i.2, if pooledPair hf∈X.2 (pairBond i.1) then
                ((pooledObservation X).conductance (pooledTest hf X).edge : ℝ≥0∞)*Φ (pooledTest hf X) else 0
                ∂treeRandomization _ _ (pooled_finite z i.1 i.2) := by
          subst g
          apply lintegral_congr_ae
          filter_upwards [treeRandomization_good _ _ (pooled_finite z i.1 i.2)] with X hX
          simp [sharedPairScore,pooled_conductance hf X hX.1]
          rfl
        exact (eqInt (poolGeometry_eq z hi ex.choose_spec)).symm
      · simp [hf]
    · rw [Set.indicator_of_notMem hi]
      simp only [dite_eq_right (fun h ↦ hi h.1 : ¬(occurs i ∧ facingPrefixes z i.1 i.2)),lintegral_zero]
  · rw [sampledForestSum,dite_eq_right ex]
    exact ENNReal.tsum_eq_zero.mpr fun i ↦ Set.indicator_of_notMem (fun hi ↦ ex ⟨i,hi⟩) _

end BRW.Simplified
