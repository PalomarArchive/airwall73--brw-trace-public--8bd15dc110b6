module

public import BRW.RecurrenceColonyGeometry
public import BRW.RecurrenceContacts

@[expose] public section

/-! Each edge of a successful free-ray cut gives a different particle contact
across the corresponding spine cut, as in §5.4. -/

noncomputable section

namespace BRW.Colonies

open LatticeProb
open scoped ENNReal

variable {d : ℕ} [NeZero d] {ω : SpatialSample d} {m : BudMarking}
variable {tail head : ℕ → ℕ} {o : ℕ}

/-- Geometric data of a successful cut. `A` is the root-side set of fixed
components and `B` its boundary of labelled candidate edges. Distinct
boundary edges retain their original colony pairs, including after contraction. -/
structure SuccessfulCut (G : CandidateRealization (0 : Site d) ω m tail head o)
    (n : ℕ) (A B : Finset ℕ) : Prop where
  original_injective : Set.InjOn G.originalPair (B : Set ℕ)
  boundary_pair : ∀ e ∈ B, ∃ C D,
    G.originalPair e = some s(C,D) ∧ G.component C ∈ A ∧ G.component D ∉ A ∧
    (lattice d).Adj (colonySite 0 ω m C) (colonySite 0 ω m D)
  side_iff : ∀ u : Particle ω.1, G.component (colonyOf 0 ω m u) ∈ A ↔
    ¬ (spine ω.1 (n+1) <+: u.val)

namespace SuccessfulCut

variable {G : CandidateRealization (0 : Site d) ω m tail head o} {n : ℕ} {A B : Finset ℕ}
variable (h : SuccessfulCut G n A B)
include h

theorem contact_exists (e : B) :
    ∃ u : Particle ω.1 × Particle ω.1,
      Recurrence.IsSpineContact n ω (u.1.val, u.2.val) ∧
      G.originalPair e = some s(colonyOf 0 ω m u.1, colonyOf 0 ω m u.2) := by
  obtain ⟨C, D, hp, hin, hout, hadj⟩ := h.boundary_pair e.val e.property
  obtain ⟨u, hu, rfl⟩ := exists_core_in_colony 0 ω m C
  obtain ⟨v, hv, rfl⟩ := exists_core_in_colony 0 ω m D
  refine ⟨(u, v), ⟨u.property, v.property, (h.side_iff u).mp hin, ?_, ?_⟩, hp⟩
  · by_contra hpre
    exact hout ((h.side_iff v).mpr hpre)
  · simpa only [colonySite_core 0 ω m hu, colonySite_core 0 ω m hv] using hadj

def pair (e : B) : List ℕ × List ℕ :=
  ((h.contact_exists e).choose.1.val, (h.contact_exists e).choose.2.val)

theorem pair_injective : Function.Injective h.pair := by
  intro e f hef
  have h₁ : (h.contact_exists e).choose.1 = (h.contact_exists f).choose.1 :=
    Subtype.ext (congrArg Prod.fst hef)
  have h₂ : (h.contact_exists e).choose.2 = (h.contact_exists f).choose.2 :=
    Subtype.ext (congrArg Prod.snd hef)
  apply Subtype.ext (h.original_injective e.property f.property _)
  rw [(h.contact_exists e).choose_spec.2, (h.contact_exists f).choose_spec.2, h₁, h₂]

/-- The finite cut can be enumerated arbitrarily. Its assigned contact pairs
are injective because the original unordered pair can be read from the two
particle addresses. -/
def contactEmbedding : Fin B.card ↪ List ℕ × List ℕ :=
  (B.orderIsoOfFin rfl).toEquiv.toEmbedding.trans ⟨h.pair, h.pair_injective⟩

theorem isContact (i : Fin B.card) : Recurrence.IsSpineContact n ω (h.contactEmbedding i) :=
  (h.contact_exists ((B.orderIsoOfFin rfl) i)).choose_spec.1

theorem size_le_contactCount : (B.card : ℝ≥0∞) ≤ Recurrence.contactCount n ω :=
  Recurrence.cutSize_le_contactCount_of_embedding n ω B.card h.contactEmbedding h.isContact

end SuccessfulCut

end BRW.Colonies
