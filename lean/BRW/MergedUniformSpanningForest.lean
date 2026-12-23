module

public import BRW.MergedLatticeBoxes
public import BRW.MergedFreeForestLimit

@[expose] public section

/-! Dec23 §1.4. A uniform spanning tree in growing boxes of ℤ^d
converges on finite sets of edges to the free uniform spanning forest. -/

noncomputable section
open Finset LatticeProb MeasureTheory Filter Topology
open scoped Classical
namespace BRW.Merged.UST
variable {d : ℕ}

theorem cubes_grow (d : ℕ) :
    Grows (lattice d) (fun n ↦ latticeCube 0 (n : ℝ)) := by
  refine ⟨fun n ↦ cube_connected _ _,fun x ↦ ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (dist (0 : Site d) x))] with n hn
  exact (mem_latticeCube_iff_dist_le _ _ (Nat.cast_nonneg _)).mpr hn

def uniformBox (l u : Site d) : ProbabilityMeasure (Label d → Bool) :=
  fromPMF (lattice d) (Icc l u)
    (PMF.uniformOfFinset ((lattice d).induced (Icc l u)).trees
      (Network.trees_nonempty (rectangle_connected l u)))

theorem uniform_spanning_forest (d : ℕ) :
    ∃ ν : ProbabilityMeasure (Label d → Bool),
      (∀ᵐ X ∂(ν : Measure (Label d → Bool)), SpanningForest (lattice d) X) ∧
      ∀ l u : ℕ → Site d, (∀ x, ∀ᶠ n in atTop, x ∈ Icc (l n) (u n)) →
        ∀ S T : Finset (Label d), Tendsto
          (fun n ↦ prob (uniformBox (l n) (u n)) S T) atTop (𝓝 (prob ν S T)) := by
  obtain ⟨ν,hν⟩ := exhaustion_limit (cubes_grow d)
  have h : Converges (cubes_grow d) ν := hν (cubes_grow d)
  refine ⟨ν,h.support,fun l u hcover S T ↦ ?_⟩
  let a : Grows (lattice d) (fun n ↦ Icc (l n) (u n)) :=
    ⟨fun n ↦ rectangle_connected _ _,hcover⟩
  have he (n : ℕ) : a.draw n = uniformBox (l n) (u n) :=
    uniform _ _ (a.connected n) (fun _ ↦ rfl)
  simpa only [he] using hν a S T

end BRW.Merged.UST
