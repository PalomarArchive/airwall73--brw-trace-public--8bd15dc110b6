module

public import BRW.TraceCapacityCriterion
public import BRW.MeanOccupation

@[expose] public section

/-! For an infinite connected trace, a finite diagonal Green function gives
a uniform positive lower bound on finite root-one test energies. This is the
direction of the Dirichlet criterion needed in §5. -/

noncomputable section
open LatticeProb LatticeProb.Graph LatticeProb.Network MeasureTheory
open scoped ENNReal Classical

namespace BRW.Recurrence

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

private theorem killed_le_full (C : Set V) (n : ℕ) (x y : V) :
    killedHeat G C n x y ≤ heat G n x y := by
  induction n generalizing x with
  | zero =>
    rw [killedHeat_zero]
    by_cases hx : x ∈ C
    · rw [ite_eq_left hx]; rfl
    · rw [ite_eq_right hx]; exact heat_nonneg .. 
  | succ n ih =>
    rw [killedHeat_succ]
    by_cases hx : x ∈ C
    · rw [ite_eq_left hx, heat_succ, Graph.walkOp]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ih z) (Nat.cast_nonneg _)
    · rw [ite_eq_right hx]; exact heat_nonneg ..

private theorem inverse_resistance_le_test (hG : G.Connected) (C : Finset V)
    {o q : V} (ho : o ∈ C) (hq : q ∉ C) (f : V → ℝ)
    (hf : ∀ x, x ∉ C → f x = 0) (hfo : f o = 1) :
    1 / effRes G C o ≤ energyOn G (unitCond G) (nbhd G C) f / 2 := by
  let u := equilibrium G C o
  have hu : u o = 1 := equilibrium_self hG C ho hq
  have hz : ∀ x, x ∉ C → u x = 0 := fun _ hx => equilibrium_eq_zero hG C ho hq hx
  have he : energyOn G (unitCond G) (nbhd G C) u / 2 = 1 / effRes G C o := by
    rw [energyOn_eq_neg_two_mul isCond_unitCond (nbhd G C) C _ hz (subset_nbhd C)
      (fun x hx _ hxy => mem_nbhd_of_adj hx hxy), Finset.sum_eq_single o]
    · rw [hu, netLaplacian_unitCond, laplacian_equilibrium_source hG C ho hq]; ring
    · intro x hx hxo
      rw [netLaplacian_unitCond, laplacian_equilibrium hG C ho hq hx hxo, mul_zero]
    · exact fun h => (h ho).elim
  rw [← he]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply dirichlet_principle isCond_unitCond (nbhd G C) (C.erase o) u f
  · intro x hx
    by_cases heq : x = o
    · simpa only [heq, hu] using (heq ▸ hfo : f x = 1)
    · have hxC : x ∉ C := fun hc => hx (Finset.mem_erase.mpr ⟨heq, hc⟩)
      rw [hf x hxC, hz x hxC]
  · exact (Finset.erase_subset ..).trans (subset_nbhd C)
  · exact fun _ hx _ he => mem_nbhd_of_adj (Finset.mem_erase.mp hx).2 he
  · intro x hx
    rw [netLaplacian_unitCond]
    exact laplacian_equilibrium hG C ho hq (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1

theorem rootEnergyLowerBound_of_summable [Infinite V] (hG : G.Connected) (o : V)
    (h : Summable (fun n => heat G n o o)) : RootEnergyLowerBound G o := by
  let H := ∑' n, heat G n o o
  have hH : 0 ≤ H := tsum_nonneg fun n => heat_nonneg n o o
  refine ⟨1 / (H+1), by positivity, ?_⟩
  intro C f hf hfo
  have ho : o ∈ C := by
    by_contra hn
    linarith [hf o hn]
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset C
  have hR := effRes_pos hG C ho hq
  have hv : visitCount G C o ≤ H :=
    (summable_killedHeat hG C hq o o).tsum_le_tsum (fun n => killed_le_full G C n o o) h
  rw [visitCount_eq_degree_mul_effRes hG C ho hq] at hv
  have hd := degree_pos_of_ne hG (show o ≠ q from fun he => hq (he ▸ ho)) o
  have hd' : (1 : ℝ) ≤ G.degree o := by exact_mod_cast hd
  have hRH : effRes G C o ≤ H+1 := by nlinarith [mul_le_mul_of_nonneg_right hd' hR.le]
  exact (one_div_le_one_div_of_le hR hRH).trans (inverse_resistance_le_test G hG C ho hq f hf hfo)

/-- There are infinitely many spine addresses. A finite set of occupied sites
with finite occupation fibres could contain only finitely many of them. -/
theorem infinite_sites_ae {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 4 < d)
    (y : Site d) : ∀ᵐ ω ∂spatialLaw p d, Infinite (visitedSites y ω) := by
  filter_upwards [finite_particles_at_all_sites p hd y] with ω hω
  by_contra hf
  have hfin : (visitedSites y ω).Finite := Set.finite_coe_iff.mp (not_infinite_iff_finite.mp hf)
  have hu := hfin.biUnion (fun v _ => hω v)
  have hr : (Set.range (spine ω.1)).Finite := hu.subset (by
    rintro _ ⟨n, rfl⟩
    let w := spine ω.1 n
    have hw : w ∈ kestenTree ω.1 := spine_mem_kestenTree _ _
    exact Set.mem_iUnion.mpr ⟨position y ω.2 w, Set.mem_iUnion.mpr
      ⟨(show position y ω.2 w ∈ visitedSites y ω from ⟨w, hw, rfl⟩), ⟨hw, rfl⟩⟩⟩)
  exact Set.infinite_range_of_injective (f := spine ω.1)
    (fun _ _ he => by simpa only [length_spine] using congrArg List.length he) hr

end BRW.Recurrence
