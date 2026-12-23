module

public import BRW.RecurrenceTrace
public import BRW.RecurrenceProjectedSpine
public import BRW.RecurrenceBlockGeometry
public import BRW.RecurrenceMeasurableObservation
public import BRW.RecurrenceMeasurableIncidences
public import BRW.RecurrenceWiredConstruction

@[expose] public section

/-! The high-dimensional conjunct of Theorem 1.6 on the spatial Kesten law.
The extra product coordinates provide fair particle coins and independent
uniform fields for the choice of fixed incidences and for colony names. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped ENNReal

namespace BRW.Recurrence

/-- Joint measurability on the original product, including on exceptional samples. -/
theorem measurable_observe {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d) :
    Measurable (fun z : MarkedSample d => observe z W) :=
  measurable_observe_of_addresses (p := p) (measurableSet_representsAddress p) W
    (measurableSet_directedFixed W) (measurableSet_rootFixed W)

variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (D : RecurrenceRayData (MarkedSample d))
    (S : ℕ → Set (MarkedSample d))

/-- On a successful block, a ray label decodes to the two colonies of the
prescribed physical spine edge. Its cut sides and its uniqueness are deduced. -/
def RealizesSuccessfulCuts (z : MarkedSample d) : Prop :=
  ∃ R : Colonies.FreeTreeRealization D z z.1 (marking p z), R.IdentifiesSuccesses S

theorem reciprocalSum_top_ae
    (hBlocks : SuccessfulBlocks (markedLaw p d) S)
    (hGeom : ∀ᵐ z ∂markedLaw p d, RealizesSuccessfulCuts p D S z)
    (hContacts : ContactsGrowLinearly (spatialLaw p d) contactCount) :
    ∀ᵐ z ∂markedLaw p d, D.reciprocalSum z = ∞ := by
  let P (n : ℕ) (z : MarkedSample d) := contactCount n z.1
  have hπ : MeasurePreserving Prod.fst (markedLaw p d) (spatialLaw p d) :=
    measurePreserving_fst
  have hdiv := successfulContactSum_top_ae (markedLaw p d) S P hBlocks
    (fun n => (measurable_contactCount n).comp measurable_fst)
    (hContacts.pullback measurable_contactCount hπ)
  filter_upwards [hGeom, hdiv] with z hz htop
  obtain ⟨R, hj⟩ := hz
  apply top_unique
  rw [← htop]
  exact successfulContactSum_le_cutSum S P z (D.cutSize z) (R.successfulEmbedding S hj)
    (R.successful_size_le S hj)

end BRW.Recurrence

namespace BRW
open Recurrence

/-- Theorem 1.6 for d ≥ 6, conditional on the marked-network construction,
its successful blocks, the finite wired electrical data, Proposition 5.6,
and the tightness assertion of Lemma 5.9. -/
theorem recurrence_conditional_of_blocks (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    (D : RecurrenceRayData (MarkedSample d)) (S : ℕ → Set (MarkedSample d))
    (mD : MeasurableSpace (MarkedSample d)) (hm : mD ≤ markedSpace d)
    (W : D.WiredExhaustion (markedSpace d) mD)
    (hExchange : D.UniformExchange (mΩ := markedSpace d) (markedLaw p d) mD)
    (hBlocks : @SuccessfulBlocks _ (markedSpace d) (markedLaw p d) S)
    (hGeom : ∀ᵐ z ∂markedLaw p d, RealizesSuccessfulCuts p D S z)
    (hContacts : ContactsGrowLinearly (spatialLaw p d) contactCount) :
    ∀ᵐ ω ∂spatialLaw p d, traceReturnProb 0 ω = 1 := by
  have hsum := reciprocalSum_top_ae p D S hBlocks hGeom hContacts
  have hres := D.resistance_top_of_divergence (mΩ := markedSpace d) (markedLaw p d) mD hm W hExchange hsum
  have hinf := infinite_sites_ae p (show 4 < d by omega) (0 : Site d)
  have hdraw : ∀ᵐ z ∂markedLaw p d, Infinite (visitedSites 0 z.1) → traceReturnProb 0 z.1 = 1 := by
    filter_upwards [hGeom, hres] with z hG hR hV
    obtain ⟨R, _⟩ := hG
    exact traceReturnProb_one_of_resistance_top D z 0 z.1 R.toCandidateRealization.traceProjection hR
  filter_upwards [hinf, Measure.ae_ae_of_ae_prod hdraw] with ω hV hω
  exact hω.exists.choose_spec hV

/-- The explicit transverse three-step blocks yield distinct free-ray cuts
on every realization agreeing with the sampled colors, almost surely. -/
theorem Recurrence.exists_successful_free_cuts (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    (W : BudWeights p d) (D : RecurrenceRayData (MarkedSample d))
    (hRealize : ∀ᵐ z ∂markedLaw p d,
      ∃ R : Colonies.FreeTreeRealization D z z.1 (marking p z), R.fixed = fixedAt W z) :
    ∃ S, SuccessfulBlocks (markedLaw p d) S ∧
      ∀ᵐ z ∂markedLaw p d, RealizesSuccessfulCuts p D S z := by
  let i : Fin d := ⟨1, by omega⟩
  let a : Dir d := (i, true)
  have hi : (0 : Fin d) ≠ i := by
    intro he
    have := congrArg Fin.val he
    simp [i] at this
  have ha : dirVec a (0 : Fin d) = 0 := by simp [a, dirVec_eq_unit, unit, Pi.single_eq_of_ne hi]
  let L := blockK p + 1
  let S := blockEvent p a (blockThreshold W L)
  have hB := successfulBlocks_blockEvent p a _ (blockThreshold_pos W L)
  have hπ : MeasurePreserving Prod.fst (markedLaw p d) (spatialLaw p d) := measurePreserving_fst
  have hf := hπ.quasiMeasurePreserving.ae
    (Colonies.finite_colonies_ae (0 : Site d) p (show 4 < d by omega))
  have hG : ∀ᵐ z ∂markedLaw p d, RealizesSuccessfulCuts p D S z := by
    filter_upwards [hRealize, hf] with z hr hfin
    obtain ⟨R, hfixed⟩ := hr
    refine ⟨R, R.identifiesSuccesses_of_empty_fixed S (hfin (marking p z)) ?_⟩
    intro b hb
    have hempty (r : Bool) :
        R.fixed (Colonies.spineColony z.1 (marking p z) (blockLevel b r)) = ∅ := by
      let C := Colonies.spineColony z.1 (marking p z) (blockLevel b r)
      let _ := Colonies.finite_incidences (hfin (marking p z) C)
      rw [hfixed]
      apply fixedAt_empty_of_lt W z C L (block_incidence_card_le hb ha r)
      have he := block_singleton hb ha r _ (selectedParticle_colony z.1 (marking p z) C)
      have haddr := congrArg Subtype.val he
      change selectedAddress z.1 (marking p z) C = spine z.1.1 (blockLevel b r) at haddr
      rw [haddr]
      exact hb.2.2 r
    exact ⟨block_spineColonies_ne hb ha, hempty false, hempty true⟩
  exact ⟨S,hB,hG⟩

/-- The actual free-ray reciprocal cut sum diverges under the marked law. -/
theorem Recurrence.freeRay_reciprocalSum_top_ae (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    (W : BudWeights p d) (D : RecurrenceRayData (MarkedSample d))
    (hRealize : ∀ᵐ z ∂markedLaw p d,
      ∃ R : Colonies.FreeTreeRealization D z z.1 (marking p z), R.fixed = fixedAt W z)
    (hContacts : ContactsGrowLinearly (spatialLaw p d) contactCount) :
    ∀ᵐ z ∂markedLaw p d, D.reciprocalSum z = ∞ := by
  obtain ⟨S,hB,hG⟩ := Recurrence.exists_successful_free_cuts p d hd W D hRealize
  exact reciprocalSum_top_ae p D S hB hG hContacts

/-- The d ≥ 6 conjunct of Theorem 1.6. The sampled realization must agree
with the actual fixed-incidence draw. The successful blocks, their law,
their free-ray cuts, all wired voltages, and the SRW conclusion are derived. -/
theorem recurrence_conditional_of_realization (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    (W : BudWeights p d) (D : RecurrenceRayData (MarkedSample d))
    (hNetwork : D.Observable (markedSpace d) (observedSpace W))
    (hRealize : ∀ᵐ z ∂markedLaw p d,
      ∃ R : Colonies.FreeTreeRealization D z z.1 (marking p z), R.fixed = fixedAt W z)
    (hExchange : D.UniformExchange (mΩ := markedSpace d) (markedLaw p d) (observedSpace W))
    (hContacts : ContactsGrowLinearly (spatialLaw p d) contactCount) :
    ∀ᵐ ω ∂spatialLaw p d, traceReturnProb 0 ω = 1 := by
  obtain ⟨S,hB,hG⟩ := Recurrence.exists_successful_free_cuts p d hd W D hRealize
  have hm := observedSpace_le W (measurable_observe W)
  exact recurrence_conditional_of_blocks p d hd D S (observedSpace W) hm
    (D.wiredExhaustion_of_observable hm hNetwork) hExchange hB hG hContacts

end BRW
