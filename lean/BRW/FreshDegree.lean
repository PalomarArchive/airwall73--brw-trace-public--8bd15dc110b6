module

public import BRW.Model
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

/-! A non-spine particle's existence is decided before its own family is sampled. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BRW

def offSpineEvent (w : List ℕ) : Set KestenSample :=
  {ω | w ∈ kestenTree ω ∧ w ≠ spine ω w.length}

theorem measurableSet_offSpineEvent (w : List ℕ) : MeasurableSet (offSpineEvent w) :=
  (measurableSet_mem_kestenTree w).inter (measurableSet_eq_spine w w.length).compl

private theorem spine_same_marks (m : ℕ → MarkedFamily) (c e : OffspringField) (n : ℕ) :
    spine (m, c) n = spine (m, e) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spine, ih]

private def properParents (w : List ℕ) : Finset (List ℕ) :=
  (Finset.range w.length).image (fun i ↦ w.take i)

private theorem take_mem_properParents (w : List ℕ) (i : Fin w.length) :
    w.take i ∈ properParents w :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.isLt, rfl⟩

private theorem self_not_mem_properParents (w : List ℕ) : w ∉ properParents w := by
  intro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have hlt := Finset.mem_range.mp hi
  have hlen := congrArg List.length he
  simp [List.length_take, Nat.min_eq_left hlt.le] at hlen
  omega

private theorem offSpine_congr (w : List ℕ) (m : ℕ → MarkedFamily) {c e : OffspringField}
    (h : ∀ u ∈ properParents w, c u = e u) :
    (m, c) ∈ offSpineEvent w ↔ (m, e) ∈ offSpineEvent w := by
  change ((∀ i : Fin w.length, w[i] < kestenDegree (m, c) (w.take i)) ∧ _) ↔
    ((∀ i : Fin w.length, w[i] < kestenDegree (m, e) (w.take i)) ∧ _)
  have hd (i : Fin w.length) : kestenDegree (m, c) (w.take i) =
      kestenDegree (m, e) (w.take i) := by
    simp only [kestenDegree, spine_same_marks m c e, h _ (take_mem_properParents w i)]
  simp only [hd, spine_same_marks m c e]

/-- Independence of the degree at an address from membership in the non-spine
    event, conditionally on a fixed sequence of spine marks. -/
private theorem indep_offSpine_degree (p : CriticalOffspring) (w : List ℕ)
    (m : ℕ → MarkedFamily) :
    IndepFun (fun c : OffspringField ↦ (offSpineEvent w).indicator (1 : KestenSample → ℝ≥0∞) (m,c))
      (fun c : OffspringField ↦ (c w : ℝ≥0∞)) (ordinaryLaw p) := by
  classical
  let S := properParents w
  let T := ({w} : Finset (List ℕ))
  have hdis : Disjoint S T := by simpa [S, T] using self_not_mem_properParents w
  have hind := (ordinaryLaw_independent p).indepFun_finset S T hdis
    (fun v ↦ BranchingProcess.measurable_coord v)
  let extField (x : S → ℕ) (u : List ℕ) := if hu : u ∈ S then x ⟨u, hu⟩ else 0
  let f (x : S → ℕ) := (offSpineEvent w).indicator (1 : KestenSample → ℝ≥0∞) (m, extField x)
  let g (x : T → ℕ) := (x ⟨w, by simp [T]⟩ : ℝ≥0∞)
  have hc := hind.comp (measurable_of_countable f) (measurable_of_countable g)
  change IndepFun (fun c : OffspringField ↦ f (fun u : S ↦ c u)) (fun c ↦ (c w : ℝ≥0∞)) _ at hc
  have he (c : OffspringField) : (m, extField (fun u : S ↦ c u)) ∈ offSpineEvent w ↔
      (m,c) ∈ offSpineEvent w := offSpine_congr w m (by intro u hu; simp [extField, S, hu])
  simpa only [f, Set.indicator_apply, he, Pi.one_apply] using hc

private theorem ordinaryDegree_mean (p : CriticalOffspring) (w : List ℕ) :
    (∫⁻ c : OffspringField, (c w : ℝ≥0∞) ∂ordinaryLaw p) = 1 := by
  have hm : MeasurePreserving (fun c : OffspringField ↦ c w) (ordinaryLaw p) p.μ.toMeasure :=
    ⟨measurable_pi_apply _, ordinaryLaw_coord _ _⟩
  rw [hm.lintegral_comp (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))), lintegral_countable']
  simpa only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)] using p.critical

/-- Averaging the number of children of this ordinary particle leaves the
    probability that the particle is present and off the spine. -/
theorem offSpineDegree_mean (p : CriticalOffspring) (w : List ℕ) :
    (∫⁻ ω, (offSpineEvent w).indicator (fun ω : KestenSample ↦ (ω.2 w : ℝ≥0∞)) ω ∂kestenLaw p) =
      kestenLaw p (offSpineEvent w) := by
  classical
  have hs := measurableSet_offSpineEvent w
  have hD : Measurable (fun ω : KestenSample ↦ (ω.2 w : ℝ≥0∞)) :=
    (measurable_of_countable _).comp ((measurable_pi_apply w).comp measurable_snd)
  rw [← lintegral_indicator_one hs]
  unfold kestenLaw
  rw [lintegral_prod _ (hD.indicator hs).aemeasurable,
    lintegral_prod _ (measurable_one.indicator hs).aemeasurable]
  apply lintegral_congr
  intro m
  let f (c : OffspringField) := (offSpineEvent w).indicator (1 : KestenSample → ℝ≥0∞) (m,c)
  let g (c : OffspringField) := (c w : ℝ≥0∞)
  have hh (c : OffspringField) : (offSpineEvent w).indicator
      (fun ω : KestenSample ↦ (ω.2 w : ℝ≥0∞)) (m,c) = (f * g) c := by
    by_cases h : (m,c) ∈ offSpineEvent w <;> simp [f, g, Set.indicator_apply, h]
  simp_rw [hh]
  have hf : Measurable f := (measurable_one.indicator hs).comp measurable_prodMk_left
  have hg : Measurable g := (measurable_of_countable _).comp (measurable_pi_apply w)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hg (indep_offSpine_degree p w m)]
  simp only [f, g, ordinaryDegree_mean, mul_one]

end BRW
