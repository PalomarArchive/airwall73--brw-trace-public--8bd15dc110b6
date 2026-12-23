module

public import BRW.SimplifiedPairTerminals

@[expose] public section

/-! Finite facing-leaf pairing on both complete ordinary trees, including
independent names for every star and terminal and the full matching on all
bonds. The reconnected experiment requires the distinguished pair. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Name and completion arrays on the actual pooled ordinary components. -/
abbrev PooledDraw (z : Site starDim) (c f : SpatialCutPrefix) :=
  TreeNames (pooledVertices c f) × BondDraw (pooledVertices c f) (pooledSite z c f)

/-- Under the joined experiment the selected pair is required along with all true pairs internal to either component. -/
def joinedPairLaw {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) : Measure (PooledDraw z c f) := by
  let T : Set (List ℕ) := pooledVertices c f
  let S := pooledSite z c f
  let _ (b) := leftTerminalFintype T S b (pooled_finite z c f b)
  let _ (b) := rightTerminalFintype T S b (pooled_finite z c f b)
  let m := treeTruePairs T S (pooled_finite z c f)
  exact (nameLaw (Star T ⊕ Terminal T)).prod (Shearer.independentCompletions
    (Function.update m (pairBond c) (insert (pooledPair h) (m (pairBond c)))))

/-- Requiring the additional crossing multiplies the original law on its event by the actual conductance. -/
theorem joinedPairLaw_density {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) :
    joinedPairLaw h = (4 * (bondTerminalNumber (pooledVertices c f) (pooledSite z c f) (pairBond c) : ℝ≥0∞)) •
      (treeRandomization _ _ (pooled_finite z c f)).restrict {X : PooledDraw z c f | pooledPair h∈X.2 (pairBond c)} := by
  let T : Set (List ℕ) := pooledVertices c f
  let S := pooledSite z c f
  let b := pairBond c
  let _ (u) := leftTerminalFintype T S u (pooled_finite z c f u)
  let _ (u) := rightTerminalFintype T S u (pooled_finite z c f u)
  let m := treeTruePairs T S (pooled_finite z c f)
  let _ := Shearer.independentCompletions_probability m (treeTruePairs_matching T S _)
  have hm := pooledPair_matching h
  change (nameLaw _).prod (Shearer.independentCompletions (Function.update m b (insert (pooledPair h) (m b)))) =
    (4 * (bondTerminalNumber T S b : ℝ≥0∞)) • ((nameLaw _).prod (Shearer.independentCompletions m)).restrict {X : PooledDraw z c f | pooledPair h∈X.2 (pairBond c)}
  rw [independentCompletions_insert_pair m (treeTruePairs_matching T S _) b _ hm.1 hm.2,Measure.prod_smul_right]
  rw [show {X : PooledDraw z c f | pooledPair h∈X.2 (pairBond c)} = Set.univ ×ˢ {M | pooledPair h∈M b} by ext X; simp [b],
    ← Measure.prod_restrict,Measure.restrict_univ]
  change (4 * ((Fintype.card (LeftTerminal T S b)+Fintype.card (RightTerminal T S b) : ℕ) : ℝ≥0∞)) • _ = _
  rw [card_bondSides T S b (pooled_finite z c f b)]

/-- The near ordinary root is observable on every facing-leaf record, including when it has exactly one child. -/
def pooledRoot (c f : SpatialCutPrefix) : Star (pooledVertices c f : Set (List ℕ)) := by
  refine ⟨[0],(pooled_mem c f []).1.mpr (root_mem_ordinaryTree _),Or.inr ?_⟩
  obtain ⟨k,r,hr⟩ := List.exists_cons_of_ne_nil c.1.exit_nonempty
  have hw : [k]++r∈ordinaryTree c.1.degree := by simpa only [hr,List.singleton_append] using c.1.legal
  exact ⟨k,(pooled_mem c f [k]).1.mpr (Descriptive.Tree.mem_of_append hw)⟩

/-- Forget addresses and plane order. Only the near component supplies the designated root. -/
def pooledObservation {z : Site starDim} {c f : SpatialCutPrefix} (X : PooledDraw z c f) : Observations starDim where
  stars := Set.range fun s : Star (pooledVertices c f : Set (List ℕ)) ↦ (X.1 (.inl s),pooledSite z c f s.val)
  terminals := Set.range (namedTerminal (pooledSite z c f) X.1)
  root := X.1 (.inl (pooledRoot c f))
  pairs := namedPair (pooledSite z c f) X.1 '' drawPairs X.2

/-- Full public test input of the marked ordinary pair: both internal networks, all names, the near side and the named bond. -/
def pooledTest {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) (X : PooledDraw z c f) : TestInput where
  observations := pooledObservation X
  rootSide := (fun s : Star (pooledVertices c f : Set (List ℕ)) ↦ X.1 (.inl s)) '' {s | s.val.head? = some 0}
  edge := namedPair (pooledSite z c f) X.1 (forgetBondPair (pooledPair h))

/-- The conductance of the publicly named joining candidate is four times the entire bond-fibre size. -/
theorem pooled_conductance {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f)
    (X : PooledDraw z c f) (hi : Function.Injective X.1) :
    (pooledObservation X).conductance (pooledTest h X).edge =
      4 * bondTerminalNumber (pooledVertices c f) (pooledSite z c f) (pairBond c) := by
  let S := pooledSite z c f
  have hb : (pooledTest h X).edge.1.bond = pairBond c := (namedTerminal_bond S X.1 _).trans (pooledPair h).1.property.1
  rw [Observations.conductance,hb]
  have he : (pooledObservation X).terminalsOn (pairBond c) = namedTerminal S X.1 '' bondTerminals (pooledVertices c f) S (pairBond c) := by
    ext t
    constructor
    · rintro ⟨⟨u,rfl⟩,hu⟩; exact ⟨u,(namedTerminal_bond S X.1 u).symm.trans hu,rfl⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,rfl⟩,(namedTerminal_bond S X.1 u).trans hu⟩
  rw [he,(namedTerminal_injective S hi).injOn.ncard_image]; rfl

/-- Marking a particular facing pair in the endpoint experiment weights each forest observation by the public conductance on the inclusion event. -/
theorem paired_lintegral {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) (Φ : TestInput → ℝ≥0∞) :
    (∫⁻ X, Φ (pooledTest h X) ∂joinedPairLaw h) = ∫⁻ X : PooledDraw z c f,
      if pooledPair h∈X.2 (pairBond c) then ((pooledObservation X).conductance (pooledTest h X).edge : ℝ≥0∞)*Φ (pooledTest h X) else 0
        ∂treeRandomization _ _ (pooled_finite z c f) := by
  let E := {X : PooledDraw z c f | pooledPair h∈X.2 (pairBond c)}
  have eval : Measurable (fun X : PooledDraw z c f ↦ X.2 (pairBond c)) := (measurable_pi_apply (pairBond c)).comp measurable_snd
  have hm : MeasurableSet E := eval (measurableSet_mem_finset (pooledPair h))
  rw [joinedPairLaw_density,lintegral_smul_measure,smul_eq_mul,← lintegral_indicator hm,← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _))]
  apply lintegral_congr_ae
  filter_upwards [treeRandomization_good _ _ (pooled_finite z c f)] with X hX
  by_cases hp : pooledPair h∈X.2 (pairBond c) <;> simp [E,hp,pooled_conductance h X hX.1]

/-- The finite two-tree identity on facing-leaf cylinders for any test of the entire public observation, the named side and the selected edge. -/
theorem named_facing_pairlaw (p : CriticalOffspring) (z : Site starDim) (Φ : TestInput → ℝ≥0∞) :
    twoSidedCutMass p z (fun c f ↦ if h : facingPrefixes z c f then ∫⁻ X, Φ (pooledTest h X) ∂joinedPairLaw h else 0) =
      (2 * (starDim : ℝ≥0∞))/(p.μ 0)^2 * ∫⁻ T, ∑' i : SpatialCutPrefix × SpatialCutPrefix,
        (i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent).indicator (fun _ ↦ if h : facingPrefixes z i.1 i.2 then
          ∫⁻ X : PooledDraw z i.1 i.2, if pooledPair h∈X.2 (pairBond i.1) then
            ((pooledObservation X).conductance (pooledTest h X).edge : ℝ≥0∞) * Φ (pooledTest h X) else 0
            ∂treeRandomization _ _ (pooled_finite z i.1 i.2) else 0) T ∂(Ord.law p starDim).prod (Ord.law p starDim) := by
  rw [two_sided_pairlaw]
  congr 1
  apply lintegral_congr; intro T
  apply tsum_congr; intro i
  by_cases h : facingPrefixes z i.1 i.2 <;> simp [h,paired_lintegral]

end BRW.Simplified
