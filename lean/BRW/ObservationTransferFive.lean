module

public import BRW.FiveObservationLaw

@[expose] public section

/-! Transfer an almost-sure consequence of the conditional cut
disintegration to the original two-stage Kesten experiment. Testing the
intensity at edges incident to the distinguished root counts the first
spine edge exactly once. This supplies a finite test of total mass one. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Cut

variable [ambientStar : StarDimension]

local instance : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap (fun t ↦ (t.name, t.carrier, t.site, t.toward)) inferInstance

def rootHit (t : TestInput) : ℝ≥0∞ :=
  if t.edge.1.carrier = t.observations.root ∨ t.edge.2.carrier = t.observations.root then 1 else 0

private theorem measurable_rootHit : measurableTest rootHit := by
  have hcoords : Measurable (fun t : NamedTerminal starDim ↦ (t.name, t.carrier, t.site, t.toward)) :=
    comap_measurable _
  have hcar : Measurable (fun t : NamedTerminal starDim ↦ t.carrier) :=
    (measurable_fst.comp measurable_snd).comp hcoords
  have he : Measurable (fun z : TestCode ↦ z.2.2.2.2.2) := by fun_prop
  have hr : Measurable (fun z : TestCode ↦ z.2.2.1) := by fun_prop
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_eq_fun (hcar.comp (measurable_fst.comp he)) hr).union
    (measurableSet_eq_fun (hcar.comp (measurable_snd.comp he)) hr)

private theorem spine_edge_root_iff (ω : SpatialSample starDim) (f : TreeNames (kestenTree ω.1))
    (hf : Function.Injective f) (n : ℕ) :
    let r := f (.inl (rootStar (root_mem_ordinaryTree (kestenDegree ω.1))))
    ((namedSpineEdge ω f n).1.carrier = r ∨ (namedSpineEdge ω f n).2.carrier = r) ↔ n = 0 := by
  let root := rootStar (root_mem_ordinaryTree (kestenDegree ω.1))
  have hstar (s : Star (kestenTree ω.1)) :
      f (.inl s) = f (.inl root) ↔ s.val = [] := by
    constructor
    · intro he
      exact congrArg Subtype.val (Sum.inl.inj (hf he))
    · intro he
      exact congrArg f (congrArg Sum.inl (Subtype.ext he : s = root))
  have hlevel (k : ℕ) : spine ω.1 k = [] ↔ k = 0 := by
    constructor
    · intro he
      simpa only [length_spine, List.length_nil] using congrArg List.length he
    · rintro rfl
      rfl
  have hp : f (.inl (spineParentTerminal ω.1 n).carrier) = f (.inl root) ↔ n = 0 :=
    (hstar _).trans (by rw [spineParentTerminal_carrier]; exact hlevel _)
  have hc : f (.inl (spineChildTerminal ω.1 n).carrier) = f (.inl root) ↔ n + 1 = 0 :=
    (hstar _).trans (by rw [spineChildTerminal_carrier]; exact hlevel _)
  dsimp only
  unfold namedSpineEdge
  dsimp only
  split
  · exact (or_congr hp hc).trans (by simp)
  · exact (or_congr hc hp).trans (by simp)

private abbrev TestDraw (ω : SpatialSample starDim) :=
  TreeNames (kestenTree ω.1) × BondDraw (kestenTree ω.1) (position 0 ω.2)

private def actualD (ω : SpatialSample starDim) (z : TestDraw ω) :=
  observeDraw (position 0 ω.2) (root_mem_ordinaryTree (kestenDegree ω.1)) z.1 z.2

private theorem kestenValue_rootHit (ω : SpatialSample starDim)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    kestenValue (onObservation s rootHit) ω =
      treeRandomization (kestenTree ω.1) (position 0 ω.2) hf (actualD ω ⁻¹' s) := by
  unfold kestenValue
  simp only [dite_eq_left hf]
  have hm : MeasurableSet (actualD ω ⁻¹' s) :=
    measurable_observeDraw (position 0 ω.2) (root_mem_ordinaryTree (kestenDegree ω.1)) hs
  rw [← lintegral_indicator_one (μ := treeRandomization (kestenTree ω.1) (position 0 ω.2) hf) hm]
  apply lintegral_congr_ae
  filter_upwards [treeRandomization_good (kestenTree ω.1) (position 0 ω.2) hf] with z hz
  have hhit (n : ℕ) :
      rootHit ⟨actualD ω z, kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩ =
      if n = 0 then 1 else 0 := by
    unfold rootHit
    simp only [show (actualD ω z).root =
      z.1 (.inl (rootStar (root_mem_ordinaryTree (kestenDegree ω.1)))) from rfl,
      spine_edge_root_iff ω z.1 hz.1 n]
  change (∑' n, onObservation s rootHit
    ⟨actualD ω z, kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩) = _
  by_cases hin : actualD ω z ∈ s
  · simp [onObservation, hin, hhit]
  · simp [onObservation, hin]

/-- Any full-measure observation event under a disintegration of the
original cut intensity holds for almost every actual randomized tree.
The outer potentially nonmeasurable probability is identified a.e. by
its lower integral and the measurable upper bound one. -/
theorem transfer_cut_observation_ae {p : CriticalOffspring} {Q : Measure (Observations starDim)}
    {K : Observations starDim → Measure CutMark} (hDis : RepresentsCutIntensity p Q K)
    {P : Observations starDim → Prop} (hP : ∀ᵐ D ∂Q, P D) :
    ∀ᵐ (ω : SpatialSample starDim) ∂spatialLaw p starDim,
      ∃ hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite,
        ∀ᵐ (z : Five.Draw ω) ∂treeRandomization (kestenTree ω.1) (position 0 ω.2) hf,
          P (observeDraw (T := (kestenTree ω.1 : Set (List ℕ))) (position 0 ω.2)
            (root_mem_ordinaryTree (kestenDegree ω.1)) z.1 z.2) := by
  obtain ⟨bad, hbad, hb, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let s := badᶜ
  have hs : MeasurableSet s := hb.compl
  have hfull : s =ᵐ[Q] Set.univ := ae_eq_univ.mpr (by simpa [s] using hnull)
  let f := kestenValue (onObservation s rootHit)
  let f₀ := kestenValue (onObservation Set.univ rootHit)
  have hf₀ : f₀ =ᵐ[spatialLaw p starDim] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hf
    simpa [f₀] using kestenValue_rootHit ω hf MeasurableSet.univ
  have hle : f ≤ᵐ[spatialLaw p starDim] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hf
    change kestenValue _ ω ≤ 1
    rw [kestenValue_rootHit ω hf hs]
    exact prob_le_one
  have hmass : (∫⁻ ω, f ω ∂spatialLaw p starDim) = 1 := by
    calc
      _ = ∫⁻ D in s, conditionalCutMean K rootHit D ∂Q :=
        (hDis.setIntegral _ measurable_rootHit _ hs).symm
      _ = ∫⁻ D in Set.univ, conditionalCutMean K rootHit D ∂Q := by
        rw [Measure.restrict_congr_set hfull]
      _ = ∫⁻ ω, f₀ ω ∂spatialLaw p starDim := hDis.setIntegral _ measurable_rootHit _ MeasurableSet.univ
      _ = 1 := by rw [lintegral_congr_ae hf₀]; simp
  have heq : f =ᵐ[spatialLaw p starDim] fun _ ↦ (1 : ℝ≥0∞) :=
    ae_eq_of_ae_le_of_lintegral_le hle (by simp [hmass]) aemeasurable_const (by simp [hmass])
  filter_upwards [heq, finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hω hf
  refine ⟨hf, ?_⟩
  have hprob : treeRandomization (kestenTree ω.1) (position 0 ω.2) hf (actualD ω ⁻¹' s) = 1 :=
    (kestenValue_rootHit ω hf hs).symm.trans hω
  have hm : MeasurableSet (actualD ω ⁻¹' s) := measurable_observeDraw (position 0 ω.2)
    (root_mem_ordinaryTree (kestenDegree ω.1)) hs
  have hz : ∀ᵐ (z : TestDraw ω) ∂treeRandomization (kestenTree ω.1) (position 0 ω.2) hf,
      z ∈ actualD ω ⁻¹' s := by
    apply (ae_mem_iff_measure_eq hm.nullMeasurableSet).2
    simpa using hprob
  exact hz.mono fun z h ↦ Classical.byContradiction (fun hn ↦ h (hbad hn))

/-- The conditional expected number of spine edges incident to the root
is one. With this normalization the reference measure itself is the
observation marginal. -/
def RootNormalized (Q : Measure (Observations starDim)) (K : Observations starDim → Measure CutMark) : Prop :=
  conditionalCutMean K rootHit =ᵐ[Q] fun _ ↦ 1

/-- For every measurable observation event the reference probability is the
two-stage probability from the actual spatial tree and its auxiliary draw. -/
theorem observation_marginal_of_rootNormalized {p : CriticalOffspring}
    {Q : Measure (Observations starDim)} {K : Observations starDim → Measure CutMark}
    (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K)
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    Q s = ∫⁻ ω, Five.observationGivenTree ω s ∂spatialLaw p starDim := by
  calc
    Q s = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂Q := by simp
    _ = ∫⁻ D in s, conditionalCutMean K rootHit D ∂Q :=
      lintegral_congr_ae (ae_restrict_of_ae (Filter.EventuallyEq.symm hNorm))
    _ = ∫⁻ ω, kestenValue (onObservation s rootHit) ω ∂spatialLaw p starDim :=
      hDis.setIntegral _ measurable_rootHit _ hs
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hf
      rw [Five.observationGivenTree, dite_eq_left (show Five.FiniteFibers ω from hf),
        Measure.map_apply (Five.measurable_observed ω) hs]
      exact kestenValue_rootHit ω hf hs

theorem observation_probability_of_rootNormalized {p : CriticalOffspring}
    {Q : Measure (Observations starDim)} {K : Observations starDim → Measure CutMark}
    (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) :
    IsProbabilityMeasure Q := by
  constructor
  rw [observation_marginal_of_rootNormalized hDis hNorm MeasurableSet.univ]
  calc
    _ = ∫⁻ _ : SpatialSample starDim, (1 : ℝ≥0∞) ∂spatialLaw p starDim := by
      apply lintegral_congr_ae
      filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hf
      rw [Five.observationGivenTree, dite_eq_left (show Five.FiniteFibers ω from hf),
        Measure.map_apply (Five.measurable_observed ω) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    _ = 1 := by simp

end BRW.Cut
