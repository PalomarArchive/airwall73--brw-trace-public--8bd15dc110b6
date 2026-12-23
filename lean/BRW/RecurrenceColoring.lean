module

public import BRW.RecurrenceMarkedLaw
public import BRW.RecurrenceFreeTree
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-! Sample the finite fixed-incidence law at each colony. An initial interval
of the first uniform always selects the empty subset. A second independent
uniform supplies the conditional law on its complement. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb
open scoped ENNReal Classical

namespace BRW.Recurrence

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [StandardBorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (a : A)

def atomThreshold : Name :=
  ⟨(μ {a}).toReal, ENNReal.toReal_nonneg, by
    simpa using ENNReal.toReal_mono (b := 1) (by simp) (prob_le_one : μ {a} ≤ 1)⟩

theorem exists_atom_sampler :
    ∃ g : Name × Name → A, MeasurePreserving g (volume.prod volume) μ ∧
      ∀ u v, u < atomThreshold μ a → g (u,v) = a := by
  let T : Set Name := Set.Iio (atomThreshold μ a)
  let B : Set A := {a}ᶜ
  have hT : MeasurableSet T := measurableSet_Iio
  have hB : MeasurableSet B := (measurableSet_singleton a).compl
  have ht : volume T = μ {a} := by
    rw [unitInterval.volume_Iio]; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have htc : volume Tᶜ = μ B := by
    rw [prob_compl_eq_one_sub hT, ht, prob_compl_eq_one_sub (measurableSet_singleton a)]
  let _ : Nonempty A := ⟨a⟩
  by_cases h0 : μ B = 0
  · have hμ : μ = Measure.dirac a := by
      apply Measure.ext
      intro s hs
      by_cases ha : a ∈ s
      · have hsc : μ sᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr ha)) h0
        simp [Measure.dirac_apply' _ hs, ha, (prob_compl_eq_zero_iff hs).mp hsc]
      · have hsB : s ⊆ B := fun x hx he => ha ((Set.mem_singleton_iff.mp he) ▸ hx)
        simp [Measure.dirac_apply' _ hs, ha, measure_mono_null hsB h0]
    exact ⟨fun _ => a, ⟨measurable_const, by simp [hμ]⟩, fun _ _ _ => rfl⟩
  let ν := ProbabilityTheory.cond μ B
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure h0
  obtain ⟨b, hb, hmap⟩ := ν.exists_measurable_map_eq
  let g (z : Name × Name) := if z.1 ∈ T then a else b z.2
  have hg : Measurable g := Measurable.ite (measurable_fst hT) measurable_const (hb.comp measurable_snd)
  refine ⟨g, ⟨hg, ?_⟩, fun u v hu => ite_eq_left hu⟩
  ext s hs
  let C : Set Name := if a ∈ s then Set.univ else ∅
  have hpre : g ⁻¹' s = (T ×ˢ C) ∪ (Tᶜ ×ˢ (b ⁻¹' s)) := by
    ext ⟨u,v⟩
    by_cases h : u ∈ T <;> by_cases ha : a ∈ s <;> simp [g, C, h, ha]
  have hdis : Disjoint (T ×ˢ C) (Tᶜ ×ˢ (b ⁻¹' s)) := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1 h₁.1
  rw [Measure.map_apply hg hs, hpre, measure_union hdis (hT.compl.prod (hb hs)),
    Measure.prod_prod, Measure.prod_prod, ht, htc, ← Measure.map_apply hb hs, hmap, mul_comm (μ B),
    cond_mul_eq_inter hB s μ]
  by_cases ha : a ∈ s
  · have he : s ∩ {a} = ({a} : Set A) := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ha)
    have he' : B ∩ s = s \ {a} := Set.inter_comm _ _
    simpa only [C, ite_eq_left ha, measure_univ, mul_one, he', he] using
      (measure_inter_add_sdiff s (measurableSet_singleton a) (μ := μ))
  · have hi : B ∩ s = s := Set.inter_eq_right.mpr (fun x hx he => ha ((Set.mem_singleton_iff.mp he) ▸ hx))
    simp [C, ha, hi]

def atomSampler := (exists_atom_sampler μ a).choose

theorem atomSampler_law : MeasurePreserving (atomSampler μ a) (volume.prod volume) μ :=
  (exists_atom_sampler μ a).choose_spec.1

theorem atomSampler_first (u v : Name) (hu : u < atomThreshold μ a) :
    atomSampler μ a (u,v) = a := (exists_atom_sampler μ a).choose_spec.2 u v hu

end BRW.Recurrence
