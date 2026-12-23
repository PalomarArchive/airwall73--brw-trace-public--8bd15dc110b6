module

public import BRW.MergedUniformTrials
public import BRW.MergedOccurs

@[expose] public section

/-! Push the consequence of the threshold trials onto the original
marked law. Only the free flags and the contacts are needed for this
projection. -/

noncomputable section
open MeasureTheory LatticeProb Finset Filter
open scoped ENNReal Classical Topology
namespace BRW.Merged.Uniform
open Simplified Simplified.Dimer Recurrence
variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d) (k : ℕ)

theorem free {X : Input d} {n : ℕ} (h : X ∈ successes (event p hd k) n) :
    freeRayStep hd (output p hd X) n := by
  by_cases hn : n % 3 = 1
  · rw [successes,ite_eq_left hn] at h
    have hf := event_free p hd k h
    rwa [show 3*(n/3)+1 = n by omega] at hf
  · simp [successes,hn] at h

theorem frequency (hk : 2 ≤ k) (hp : 0 < p.μ k) :
    0 < (trialMass p d k).toReal / 3 ∧
    ∀ᵐ X ∂inputLaw p d, Tendsto (fun N : ℕ ↦ hitsBlock (successes (event p hd k)) N X / N)
      atTop (𝓝 ((trialMass p d k).toReal / 3)) := by
  simpa only [probability,hitsBlock] using positive_density (trials p hd k hk hp)

def contactCost (n : ℕ) (Z : MarkedInput d) :=
  if freeRayStep hd Z n then (2 * blockContactCount n Z.1)⁻¹ else 0

theorem measurable_contactCost (n : ℕ) : Measurable (contactCost hd n) :=
  Measurable.ite (measurable_free_step hd n)
    (measurable_const.mul ((measurable_contacts n).comp measurable_fst)).inv measurable_const

theorem projected (h6 : 6 ≤ d) :
    ∀ᵐ Z ∂markedInputLaw p hd, ∑' n, contactCost hd n Z = ⊤ := by
  obtain ⟨j,hj,hp⟩ := Colonies.exists_bud_offspring_count p
  have hf : MeasurePreserving Prod.fst (inputLaw p d) (spatialLaw p d) := measurePreserving_fst
  have hcost := contact_costs_diverge h6 p hf (trials p hd j hj hp)
  have hm : Measurable (fun Z ↦ ∑' n, contactCost hd n Z) :=
    Measurable.tsum (measurable_contactCost hd)
  have ho := output_preserving p hd
  rw [← ho.map_eq,ae_map_iff ho.measurable.aemeasurable (measurableSet_eq_fun hm measurable_const)]
  filter_upwards [hcost] with X hX
  refine top_unique (hX.ge.trans (ENNReal.tsum_le_tsum fun n ↦ ?_))
  by_cases hn : X ∈ successes (event p hd j) n
  · rw [cost,Set.indicator_of_mem hn,contactCost,ite_eq_left (free p hd j hn)]
    exact le_rfl
  · rw [cost,Set.indicator_of_notMem hn]
    exact zero_le

theorem diverges (h6 : 6 ≤ d) :
    ∀ᵐ Z ∂markedInputLaw p hd, ∑' n, boundaryCost hd Z n = ⊤ := by
  filter_upwards [projected p hd h6,boundary_le_contacts_ae p (show 4 < d by omega)] with Z hZ h
  refine top_unique (hZ.ge.trans (ENNReal.tsum_le_tsum fun n ↦ ?_))
  unfold contactCost boundaryCost
  split
  next hn => exact ENNReal.inv_le_inv.mpr (h n hn.1)
  · exact le_rfl

end BRW.Merged.Uniform
