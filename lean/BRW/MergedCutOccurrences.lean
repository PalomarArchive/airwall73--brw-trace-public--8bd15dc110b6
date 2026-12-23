module

public import BRW.MergedStarSpine
public import BRW.MergedSelectors
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! A root side occurs at most once on the actual spine. The two
counting tests therefore represent probabilities, in the precise sense
of integrals on all observable events. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five
open BRW.Cut (listed)
open private measurableSet_allListed measurableSet_listed from BRW.ProofOutsideEstimate
attribute [local instance] Cut.cutIntensitySiteBorel Cut.cutIntensityNameBorel
  Cut.cutIntensityTerminalTopology Cut.cutIntensityTerminalSpace
  Cut.cutIntensityTerminalBorel Cut.cutIntensityTerminalPolish
  Cut.outsideTerminalInhabited Cut.outsideNameInhabited Cut.outsideProductMeasurableEq

variable [ambientStar : StarDimension]
abbrev Intensity := Observations starDim → Measure CutMark

def alpha (K : Intensity) (D : Observations starDim) (A : Set Name) :=
  K D {m | m.rootSide = A}

def joint (K : Intensity) (D : Observations starDim) (A : Set Name) (f : NamedEdge starDim) :=
  K D {m | m.rootSide = A ∧ m.edge = f}

theorem measurable_mark_side {A : Set Name} (ha : A.Finite) :
    MeasurableSet {m : CutMark | m.rootSide = A} := by
  have h₁ : MeasurableSet {z : Slots Name × NamedEdge starDim | ∀ u ∈ listed z.1, u ∈ A} :=
    measurableSet_allListed measurable_fst (P := fun _ u ↦ u ∈ A)
      (measurable_snd ha.measurableSet)
  have h₂ : MeasurableSet {z : Slots Name × NamedEdge starDim | ∀ u : A, u.val ∈ listed z.1} := by
    rw [Set.ofPred_forall]
    let _ := ha.fintype
    exact .iInter fun _ ↦ measurableSet_listed measurable_fst measurable_const
  change MeasurableSet {z : Slots Name × NamedEdge starDim | listed z.1 = A}
  convert h₁.inter h₂ using 1
  ext z
  exact ⟨fun h ↦ ⟨fun _ hu ↦ h ▸ hu,fun u ↦ h.symm ▸ u.property⟩,
    fun h ↦ Set.Subset.antisymm h.1 fun u hu ↦ h.2 ⟨u,hu⟩⟩

theorem measurable_mark_edge (f : NamedEdge starDim) :
    MeasurableSet {m : CutMark | m.edge = f} :=
  measurableSet_eq_fun (measurable_snd : Measurable (fun z : Slots Name × NamedEdge starDim ↦ z.2))
    measurable_const

theorem mean_side (K : Intensity) (D : Observations starDim) {A : Set Name} (ha : A.Finite)
    {i : SideCode} (hi : side D i = A) :
    conditionalCutMean K (occursTest i) D = alpha K D A := by
  rw [alpha,← lintegral_indicator_one (measurable_mark_side ha)]
  simp [conditionalCutMean,occursTest,Set.indicator_apply,hi]

theorem mean_joint (K : Intensity) (D : Observations starDim) {A : Set Name} (ha : A.Finite)
    (f : NamedEdge starDim) {i : SideCode} {j : EdgeCode} (hi : side D i = A)
    (hj : selected D j = {f}) :
    conditionalCutMean K (jointTest i j) D = joint K D A f := by
  have hm : MeasurableSet {m : CutMark | m.rootSide = A ∧ m.edge = f} :=
    (measurable_mark_side ha).inter (measurable_mark_edge f)
  rw [joint,← lintegral_indicator_one hm]
  simp [conditionalCutMean,jointTest,Set.indicator_apply,hi,hj]

/-- A count of possible cuts with any extra edge condition is a single indicator. -/
theorem count_eq (g : KestenSample) (f : TreeNames (kestenTree g)) (hf : Function.Injective f)
    (A : Set Name) (P : ℕ → Prop) :
    (∑' n : ℕ, if kestenRootSide g f n = A ∧ P n then (1 : ℝ≥0∞) else 0) =
      if ∃ n, kestenRootSide g f n = A ∧ P n then 1 else 0 := by
  by_cases h : ∃ n, kestenRootSide g f n = A ∧ P n
  · rw [if_pos h]
    obtain ⟨n,hn⟩ := h
    rw [tsum_eq_single n]
    · exact if_pos hn
    · exact fun m hm ↦ if_neg fun he ↦ hm ((sides_strict g f hf).injective
        (he.1.trans hn.1.symm))
  · rw [if_neg h]
    exact ENNReal.tsum_eq_zero.mpr (fun n ↦ if_neg fun hn ↦ h ⟨n,hn⟩)

theorem occurrence_le_one {p : CriticalOffspring} {K : Intensity}
    (hd : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K)
    (i : SideCode) :
    ∀ᵐ D ∂observationLaw p, conditionalCutMean K (occursTest i) D ≤ 1 := by
  let _ := observation_probability_of_rootNormalized hd hn
  have hm := measurable_occursTest i
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (g := fun _ ↦ 1)
    (hd.measurable_mean _ hm) ?_
  intro s hs _
  rw [hd.setIntegral _ hm s hs,setLIntegral_one,observation_marginal_of_rootNormalized hd hn hs]
  apply lintegral_mono
  intro ω
  change kestenValue (onObservation s (occursTest i)) ω ≤ observationGivenTree ω s
  unfold kestenValue observationGivenTree
  by_cases hf : FiniteFibers ω
  · rw [dite_eq_left hf,dite_eq_left hf,Measure.map_apply (measurable_observed ω) hs,
      ← lintegral_indicator_one (measurable_observed ω hs)]
    apply lintegral_mono_ae
    filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf] with z hz
    let D := observed ω z
    change (∑' n, onObservation s (occursTest i)
      ⟨D,kestenRootSide ω.1 z.1 n,namedSpineEdge ω z.1 n⟩) ≤ (observed ω ⁻¹' s).indicator 1 z
    rw [Set.indicator_apply,Set.mem_preimage,Pi.one_apply]
    by_cases h : D ∈ s
    · rw [ite_eq_left h]
      simp only [onObservation,occursTest,h,ite_true]
      have hc := count_eq ω.1 z.1 hz.1 (side D i) (fun _ ↦ True)
      simp only [and_true] at hc
      rw [hc]
      split <;> simp
    · simp [onObservation,h]
  · rw [dite_eq_right hf]
    exact zero_le

end BRW.Merged.Star
