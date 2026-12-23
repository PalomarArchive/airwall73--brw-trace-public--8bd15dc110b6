module

public import BRW.RecurrenceColonyCuts
public import BRW.RecurrenceExchange

@[expose] public section

/-! The samplewise representation of the fixed forest, its contraction, the
free spanning tree, and the actual root component cut by a free-ray edge.
Original unordered pairs of colonies distinguish parallel candidate edges. -/

noncomputable section

namespace BRW.Colonies

open LatticeProb

variable {d : ℕ} [NeZero d] {Ω : Type*}
variable (ω : SpatialSample d) (m : BudMarking)

/-- A tree edge between two different colonies, oriented only to identify its
two incidences. Reversing the orientation exchanges the incidences. -/
structure ColonyTreeBond where
  near : Particle ω.1
  far : Particle ω.1
  adjacent : ParticleAdj near far
  apart : colonyOf 0 ω m near ≠ colonyOf 0 ω m far

namespace ColonyTreeBond

variable {ω m} (b : ColonyTreeBond ω m)

def nearIncidence : Incidence 0 ω m (colonyOf 0 ω m b.near) :=
  .edge b.near b.far b.adjacent rfl b.apart.symm

def farIncidence : Incidence 0 ω m (colonyOf 0 ω m b.far) :=
  .edge b.far b.near b.adjacent.symm rfl b.apart

def pair : Sym2 (Colony 0 ω m) := s(colonyOf 0 ω m b.near, colonyOf 0 ω m b.far)

end ColonyTreeBond

/-- The subsets `J` of the incidences actually present at each colony. The
formal root incidence may be marked and never serves as a tree bond. -/
abbrev FixedIncidences := ∀ C : Colony 0 ω m, Set (Incidence 0 ω m C)

variable {ω m}

def ColonyTreeBond.frozen (b : ColonyTreeBond ω m) (J : FixedIncidences ω m) : Prop :=
  b.nearIncidence ∈ J _ ∨ b.farIncidence ∈ J _

def FrozenStep (J : FixedIncidences ω m) (C C' : Colony 0 ω m) : Prop :=
  ∃ b : ColonyTreeBond ω m, b.frozen J ∧ b.pair = s(C,C')

variable {tail head : ℕ → ℕ} {o : ℕ}

/-- The surviving candidate label is a tree label precisely when its original
colony pair is an actual bond with two free incidences. -/
def IsFreeLabel (G : CandidateRealization 0 ω m tail head o)
    (J : FixedIncidences ω m) (e : ℕ) : Prop :=
  ∃ b : ColonyTreeBond ω m, ¬ b.frozen J ∧ G.originalPair e = some b.pair

/-- Walk one step along a retained free label. `keep` can exclude just one
label, so deleting an edge retains its parallel candidates. -/
def FreeStep (G : CandidateRealization 0 ω m tail head o)
    (J : FixedIncidences ω m) (keep : Set ℕ) (v w : ℕ) : Prop :=
  ∃ e ∈ keep, IsFreeLabel G J e ∧ s(tail e, head e) = s(v,w)

/-- Geometric realization on a marked sample. Labels not coding a vertex may
be left isolated. The bridge condition uses edge labels, so a pair of parallel
free edges would be detected as a cycle. Ray uniqueness is stated only from
the root of the connected spanning tree. -/
structure FreeTreeRealization (D : RecurrenceRayData Ω) (z : Ω)
    (ω : SpatialSample d) (m : BudMarking) extends
    CandidateRealization 0 ω m (D.tail z) (D.head z) (D.root z) where
  fixed : FixedIncidences ω m
  components_iff : ∀ C C', component C = component C' ↔
    Relation.ReflTransGen (FrozenStep fixed) C C'
  /-- Every nonloop label decodes to original colonies in endpoint order. -/
  decode : ∀ e, D.tail z e ≠ D.head z e → ∃ C C',
    originalPair e = some s(C,C') ∧
    (lattice d).Adj (colonySite 0 ω m C) (colonySite 0 ω m C') ∧
    component C = D.tail z e ∧ component C' = D.head z e
  unused : ∀ e, D.tail z e = D.head z e → originalPair e = none
  duplicate_free : Set.InjOn originalPair {e | D.tail z e ≠ D.head z e}
  spanning : ∀ C, Relation.ReflTransGen (FreeStep toCandidateRealization fixed Set.univ)
    (D.root z) (component C)
  bridges : ∀ e, IsFreeLabel toCandidateRealization fixed e →
    ¬ Relation.ReflTransGen (FreeStep toCandidateRealization fixed {j | j ≠ e})
      (D.tail z e) (D.head z e)
  ray_free : ∀ n, IsFreeLabel toCandidateRealization fixed (D.rayEdge z n)
  unique_ray : ∀ v : ℕ → ℕ, v 0 = D.root z → Function.Injective v →
    (∀ n, FreeStep toCandidateRealization fixed Set.univ (v n) (v (n+1))) → v = D.rayVertex z
  side_iff_reachable : ∀ n v, v ∈ D.side z n ↔ Relation.ReflTransGen
    (FreeStep toCandidateRealization fixed {j | j ≠ D.rayEdge z n}) (D.root z) v

namespace FreeTreeRealization

variable {D : RecurrenceRayData Ω} {z : Ω} (R : FreeTreeRealization D z ω m)

private theorem boundary_nonloop {A : Finset ℕ} {e : ℕ} (he : e ∈ D.boundary z A) :
    D.tail z e ≠ D.head z e := by
  rcases (D.mem_boundary z A e).mp he with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · exact fun h ↦ ho (h ▸ hi)
  · exact fun h ↦ ho (h.symm ▸ hi)

/-- The original colony pair is recoverable and distinct on every network
cut. To use a successful free edge only its agreement with the particle
spine cut still needs to be supplied. -/
theorem successfulCut (n i : ℕ)
    (hs : ∀ u : Particle ω.1, R.component (colonyOf 0 ω m u) ∈ D.side z i ↔
      ¬ (spine ω.1 (n+1) <+: u.val)) :
    SuccessfulCut R.toCandidateRealization n (D.side z i) (D.boundary z (D.side z i)) where
  original_injective := fun _ he _ hf hh ↦
    R.duplicate_free (boundary_nonloop he) (boundary_nonloop hf) hh
  boundary_pair := by
    intro e he
    obtain ⟨C, C', hpair, hadj, ht, hh⟩ := R.decode e (boundary_nonloop he)
    rcases (D.mem_boundary ..).mp he with h | h
    · exact ⟨C, C', hpair, by simpa only [ht] using h.1, by simpa only [hh] using h.2, hadj⟩
    · exact ⟨C', C, hpair.trans (congrArg some Sym2.eq_swap), by simpa only [hh] using h.1,
          by simpa only [ht] using h.2, hadj.symm⟩
  side_iff := hs

end FreeTreeRealization

end BRW.Colonies
