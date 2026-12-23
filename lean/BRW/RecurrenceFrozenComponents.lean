module

public import BRW.RecurrenceKestenEnds
public import BRW.RecurrenceBlockGeometry
public import BRW.RecurrenceColonyMarks
public import Mathlib.Probability.BorelCantelli

@[expose] public section

/-! Every frozen component is finite. Arbitrarily distant transverse blocks
provide free physical spine bonds. The root side of each such bond is finite,
and a frozen path starting on this side cannot cross the bond. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter LatticeProb
open scoped ENNReal Classical

namespace BRW.Recurrence
open Colonies

variable {d : ℕ} [NeZero d]

theorem blockEvent_unbounded_ae (p : CriticalOffspring) (a : Dir d) (t : Name)
    (ht : 0 < (t : ℝ)) :
    ∀ᵐ z ∂markedLaw p d, ∀ N : ℕ, ∃ b ≥ N, z ∈ blockEvent p a t b := by
  have hm := measurableSet_blockEvent p a t
  have hi : iIndepSet (blockEvent p a t) (markedLaw p d) := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    intro F
    simp [blockEvent_inter_mass, blockEvent_mass]
  have hp := (successfulBlocks_blockEvent p a t ht).positive
  rw [blockEvent_mass] at hp
  have hs : (∑' b, markedLaw p d (blockEvent p a t b)) = ∞ := by
    simp only [blockEvent_mass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  have hlim := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr
    (measure_limsup_eq_one hm hi hs)
  filter_upwards [hlim] with z hz
  exact frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hz)

/-- A successful transverse block has two singleton colonies and both of
their sampled fixed sets are empty. -/
theorem block_empty_pair {p : CriticalOffspring} (W : BudWeights p d) {a : Dir d}
    (ha : dirVec a (0 : Fin d) = 0) {z : MarkedSample d} {b : ℕ}
    (hb : z ∈ blockEvent p a (blockThreshold W (blockK p + 1)) b)
    (hfin : ∀ C : Colony 0 z.1 (marking p z),
      {u : Particle z.1.1 | colonyOf 0 z.1 (marking p z) u = C}.Finite) :
    ∀ r : Bool, fixedAt W z (spineColony z.1 (marking p z) (blockLevel b r)) = ∅ := by
  intro r
  let C := spineColony z.1 (marking p z) (blockLevel b r)
  let _ := finite_incidences (hfin C)
  apply fixedAt_empty_of_lt W z C (blockK p + 1) (block_incidence_card_le hb ha r)
  have he := block_singleton hb ha r _ (selectedParticle_colony z.1 (marking p z) C)
  have haddr := congrArg Subtype.val he
  change selectedAddress z.1 (marking p z) C = spine z.1.1 (blockLevel b r) at haddr
  rw [haddr]
  exact hb.2.2 r

theorem finite_frozen_components_ae (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    (W : BudWeights p d) : ∀ᵐ z ∂markedLaw p d, ∀ C : Colony 0 z.1 (marking p z),
    {D | Relation.ReflTransGen (FrozenStep (fixedAt W z)) C D}.Finite := by
  let i : Fin d := ⟨1, by omega⟩
  let a : Dir d := (i, true)
  have hi : (0 : Fin d) ≠ i := by
    intro h
    have := congrArg Fin.val h
    simp [i] at this
  have ha : dirVec a (0 : Fin d) = 0 := by simp [a, dirVec_eq_unit, unit, Pi.single_eq_of_ne hi]
  have hπ : MeasurePreserving Prod.fst (markedLaw p d) (spatialLaw p d) := measurePreserving_fst
  have hblocks := blockEvent_unbounded_ae p a _ (blockThreshold_pos W (blockK p + 1))
  filter_upwards [hblocks, hπ.quasiMeasurePreserving.ae
    (finite_colonies_ae (0 : Site d) p (show 4 < d by omega)),
    hπ.quasiMeasurePreserving.ae (spatial_spine_root_sides_finite_ae p d)]
      with z hsuccess hfin hside C
  obtain ⟨b, hb, hs⟩ := hsuccess (selectedAddress z.1 (marking p z) C).length
  let n := 3*b + 1
  have hdif : spineColony z.1 (marking p z) n ≠ spineColony z.1 (marking p z) (n+1) :=
    block_spineColonies_ne hs ha
  have hempty := block_empty_pair W ha hs (hfin (marking p z))
  have hfree : ¬ FrozenStep (fixedAt W z) (spineColony z.1 (marking p z) n)
      (spineColony z.1 (marking p z) (n+1)) :=
    FreeTreeRealization.not_frozenStep_of_empty (hempty false) (hempty true)
  have hstart : ¬ belowColony hdif C := by
    rw [← selectedParticle_colony z.1 (marking p z) C]
    change ¬ spine z.1.1 (n+1) <+: selectedAddress z.1 (marking p z) C
    intro h
    have hh := h.length_le
    rw [length_spine] at hh
    dsimp [n] at hh
    omega
  apply ((hside n).preimage (selectedAddress_injective z.1 (marking p z)).injOn).subset
  intro D hD
  refine ⟨(selectedParticle z.1 (marking p z) D).property, ?_⟩
  have h := hstart ∘ (FreeTreeRealization.below_agrees_on_frozen_reach hdif hfree hD).mpr
  rw [← selectedParticle_colony z.1 (marking p z) D] at h
  exact h

end BRW.Recurrence
