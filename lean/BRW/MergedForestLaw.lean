module

public import BRW.MergedForestPath
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-! Dec23 §§1.3, 2.2. Draw a labelled spanning tree with probability
proportional to its conductance product. The expectation is for this
single draw; each path edge contributes one term of the cost. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace BRW.Merged.Network
variable {V E : Type*} [Fintype E] (G : Network V E)

def treePMF (hc : G.Connected) : PMF (Finset E) :=
  PMF.ofFinset (fun T ↦ if T ∈ G.trees then ENNReal.ofReal (G.mass T / G.treeTotal)
    else 0) G.trees (by
    rw [sum_congr rfl (g := fun T ↦ ENNReal.ofReal (G.mass T / G.treeTotal))
      (fun _ hm ↦ ite_eq_left hm),← ENNReal.ofReal_sum_of_nonneg
        (fun T _ ↦ div_nonneg (G.mass_pos T).le (treeTotal_pos hc).le),← sum_div]
    exact (congrArg ENNReal.ofReal (div_self (treeTotal_pos hc).ne')).trans ENNReal.ofReal_one)
    (fun _ hn ↦ ite_eq_right hn)

theorem treePMF_apply (hc : G.Connected) (T : Finset E) :
    (G.treePMF hc T).toReal = if T ∈ G.trees then G.mass T / G.treeTotal else 0 := by
  change (if T ∈ G.trees then ENNReal.ofReal (G.mass T / G.treeTotal) else 0).toReal = _
  split_ifs
  · exact ENNReal.toReal_ofReal (div_nonneg (G.mass_pos T).le (treeTotal_pos hc).le)
  · exact ENNReal.toReal_zero

theorem treePMF_uniform (hc : G.Connected) (hu : ∀ e, G.c e = 1) :
    G.treePMF hc = PMF.uniformOfFinset G.trees (trees_nonempty hc) := by
  ext T
  change (if T ∈ G.trees then ENNReal.ofReal (G.mass T / G.treeTotal) else 0) = _
  rw [PMF.uniformOfFinset_apply,ENNReal.ofReal_div_of_pos (treeTotal_pos hc)]
  simp [treeTotal,mass,hu]

variable [MeasurableSpace (Finset E)] [MeasurableSingletonClass (Finset E)]

theorem tree_expectation (hc : G.Connected) (f : Finset E → ℝ) :
    ∫ T, f T ∂(G.treePMF hc).toMeasure = (∑ T ∈ G.trees, G.mass T * f T) / G.treeTotal := by
  rw [integral_fintype Integrable.of_finite,sum_div]
  simp only [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    treePMF_apply,smul_eq_mul]
  rw [← sum_subset (subset_univ G.trees) (f := fun T ↦
    (if T ∈ G.trees then G.mass T / G.treeTotal else 0) * f T)
    (fun T _ hn ↦ by rw [ite_eq_right hn,zero_mul])]
  exact sum_congr rfl (fun _ hm ↦ by rw [ite_eq_left hm,div_mul_eq_mul_div])

variable [Fintype V]

theorem expected_cost (hc : G.Connected) (o z : V) :
    ENNReal.ofReal (∫ T, G.treeCost o z T ∂(G.treePMF hc).toMeasure) =
      G.finiteResistance o z := by
  rw [tree_expectation,G.resistance_eq_mean_cost hc]

theorem expected_uniform_cost (hc : G.Connected) (hu : ∀ e, G.c e = 1) (o z : V) :
    ∫ T, G.treeCost o z T ∂(PMF.uniformOfFinset G.trees (trees_nonempty hc)).toMeasure =
      ((G.forests o z).card : ℝ) / G.trees.card := by
  rw [← G.treePMF_uniform hc hu,tree_expectation,G.mean_tree_cost hc]
  simp [forestRatio,treeTotal,mass,hu]

end BRW.Merged.Network
