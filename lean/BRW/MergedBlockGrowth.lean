module

public import BRW.MergedSuccessBlock
import all BRW.MergedDivergence

@[expose] public section

/-! Dec23 §8.3, growth of the whole block, before using tightness.
The event and the series in the conclusion live on the original
marked law. The independent uniform variables are used in the proof. -/

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal Classical Topology
namespace BRW.Merged.Uniform
open Simplified Simplified.Dimer Recurrence
open private convergence_forces_large_blocks from BRW.MergedDivergence
variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d)

def mass (N : ℕ) (ω : SpatialSample d) :=
  ∑ j : Fin N, blockContactCount (N+j.val) ω

def grows (ω : SpatialSample d) :=
  Tendsto (fun N : ℕ ↦ (mass N ω).toReal / (N:ℝ)^2) atTop atTop

omit [NeZero d] in
theorem measurable_mass (N : ℕ) : Measurable (mass (d := d) N) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_contacts _

omit [NeZero d] in
theorem measurable_grows : MeasurableSet {ω : SpatialSample d | grows ω} :=
  measurableSet_tendsto (f := fun N ω ↦ (mass N ω).toReal / (N:ℝ)^2)
    atTop fun N ↦ (measurable_mass N).ennreal_toReal.div_const _

/-- The trials force growth on the convergence event, with no use of the
height cutoff or any upper bound for the block tail probabilities. -/
theorem contact_growth (h5 : 4 < d) :
    ∀ᵐ Z ∂markedInputLaw p hd, (∑' n, contactCost hd n Z) = ⊤ ∨ grows Z.1 := by
  obtain ⟨k,hk,hp⟩ := Colonies.exists_bud_offspring_count p
  have ho := output_preserving p hd
  have hm : MeasurableSet {Z | (∑' n, contactCost hd n Z) = ⊤} :=
    measurableSet_eq_fun (Measurable.tsum (measurable_contactCost hd)) measurable_const
  have hu : MeasurableSet {Z : MarkedInput d | (∑' n, contactCost hd n Z) = ⊤ ∨ grows Z.1} :=
    hm.union (measurable_fst measurable_grows)
  rw [← ho.map_eq]
  apply (ae_map_iff ho.measurable.aemeasurable hu).mpr
  let E := successes (event p hd k)
  let P (n : ℕ) (X : Input d) := blockContactCount n X.1
  have hf : MeasurePreserving Prod.fst (inputLaw p d) (spatialLaw p d) := measurePreserving_fst
  obtain ⟨ha,hdens⟩ := frequency p hd k hk hp
  filter_upwards [hdens,hf.quasiMeasurePreserving.ae (contacts_finite_ae h5 p)] with X hX h
  refine or_iff_not_imp_left.mpr fun hfin ↦ ?_
  have hc : (∑' n, cost E P n X) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun n ↦ ?_)
    by_cases hn : X ∈ E n
    · rw [cost,Set.indicator_of_mem hn,contactCost,ite_eq_left (free p hd k hn)]
      exact le_rfl
    · rw [cost,Set.indicator_of_notMem hn]
      exact zero_le
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨K,hK⟩ := exists_nat_gt b
  filter_upwards [eventually_gt_atTop (0:ℕ),
    convergence_forces_large_blocks E P X K ha hX hc] with N hN hn
  have he : contactsBlock P N X = mass N X.1 := by
    rw [mass,Fin.sum_univ_eq_sum_range (fun j ↦ blockContactCount (N+j) X.1) N]
    rfl
  rw [he] at hn
  have ht : mass N X.1 ≠ ⊤ := ENNReal.sum_ne_top.mpr fun j _ ↦ (h (N+j.val)).2.ne
  have hl := ENNReal.toReal_mono ht hn.le
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow] at hl
  exact hK.le.trans ((le_div_iff₀ (by positivity : 0 < (N:ℝ)^2)).mpr hl)

theorem convergence_growth (h5 : 4 < d) :
    ∀ᵐ Z ∂markedInputLaw p hd, (∑' n, boundaryCost hd Z n) ≠ ⊤ → grows Z.1 := by
  filter_upwards [contact_growth p hd h5,boundary_le_contacts_ae p h5] with Z hZ h hfin
  refine hZ.resolve_left (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun n ↦ ?_))
  unfold contactCost boundaryCost
  split
  next hn => exact ENNReal.inv_le_inv.mpr (h n hn.1)
  · exact le_rfl

end BRW.Merged.Uniform
