module

public import BRW.RecurrencePublicCandidates
public import BRW.RecurrenceQuotientEnds
public import BRW.RecurrenceFrozenComponents

@[expose] public section

/-! The observed site/rank coding is locally finite and contains arbitrarily
long simple paths from its root, almost surely. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical

namespace BRW.Recurrence
open Colonies

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} {z : MarkedSample d}

namespace SampleNames

variable (H : SampleNames p z) (W : BudWeights p d)
    (hf : ∀ C : MarkedColony p z, {D | Relation.ReflTransGen (FrozenStep (fixedAt W z)) C D}.Finite)

def forestCoding : SampleForestCoding z.1 (marking p z)
    (fun e ↦ (rawEnds (z := z) W e).1) (fun e ↦ (rawEnds (z := z) W e).2) (PublicData.rootCode (observe z W)) where
  toCandidateRealization := H.realization W hf
  fixed := fixedAt W z
  components_iff := H.components_iff W
  decode := H.decode W
  unused := H.unused W
  duplicate_free := H.duplicate_free W

include H hf in
theorem viable (hcol : ∀ C : MarkedColony p z,
    {u : Particle z.1.1 | colonyOf 0 z.1 (marking p z) u = C}.Finite) :
    PublicData.viable (observe z W) := by
  refine ⟨?_, H.locally_finite W hf⟩
  intro n
  let R := H.forestCoding W hf
  obtain ⟨l, hv, hl⟩ := R.arbitrarily_long_free_paths hcol n
  refine ⟨l, ⟨hv.1, hv.2.1, hv.2.2.imp ?_⟩, hl⟩
  rintro a b ⟨e, _, _, he⟩
  refine ⟨e, ?_⟩
  rcases Sym2.eq_iff.mp he with h | h
  · exact Or.inl (Prod.ext h.1 h.2)
  · exact Or.inr (Prod.ext h.1 h.2)

end SampleNames

theorem viable_ae (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d) (W : BudWeights p d) :
    ∀ᵐ z ∂markedLaw p d, PublicData.viable (observe z W) := by
  have hπ : MeasurePreserving Prod.fst (markedLaw p d) (spatialLaw p d) := measurePreserving_fst
  filter_upwards [sampleNames_ae p (show 4 < d by omega), finite_frozen_components_ae p d hd W,
    hπ.quasiMeasurePreserving.ae (finite_colonies_ae (0 : Site d) p (show 4 < d by omega))]
    with z hnames hf hcol
  exact hnames.viable W hf (hcol (marking p z))

end BRW.Recurrence
