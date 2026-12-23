module

public import BRW.SimplifiedDimerWeight
import all BRW.RecurrenceColonyWeights

@[expose] public section

/-! Incidences and the named observation of §6.2 on the actual dimer
contraction. Edge ends on the same physical bond remain distinct. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical
namespace BRW.Simplified.Dimer
open Colonies (Particle ParticleAdj root)
open private finite_particle_neighbors from BRW.RecurrenceColonyWeights
variable {d : ℕ} [NeZero d]

/-- An external edge end at this dimer colony, or the separate formal root incidence. -/
inductive Incidence (ω : SpatialSample d) (C : Colony (0 : Site d) ω)
  | external (u v : Particle ω.1) (adj : ParticleAdj u v) (inside : colonyOf 0 ω u = C) (outside : colonyOf 0 ω v ≠ C)
  | formal (atRoot : colonyOf 0 ω (root ω.1) = C)

/-- Addresses distinguish external incidences before their names are observed. -/
def Incidence.key {ω : SpatialSample d} {C} : Incidence ω C → Option (List ℕ × List ℕ)
  | .external u v _ _ _ => some (u.val,v.val)
  | .formal _ => none

/-- The formal incidence has its own key, and both genealogical ends are recoverable from an external key. -/
theorem Incidence.key_injective {ω : SpatialSample d} {C} : Function.Injective (@Incidence.key d _ ω C) := by
  intro i j h
  cases i with
  | formal => cases j <;> cases h; rfl
  | external u v ha hu hv =>
    cases j with
    | formal => cases h
    | external w t hb hw ht =>
      obtain ⟨he,he'⟩ := Prod.mk.inj (Option.some.inj h)
      obtain rfl := Subtype.ext he
      obtain rfl := Subtype.ext he'
      rfl

/-- There are finitely many incidences, including the formal port, whenever the colony is finite. -/
theorem finite_incidences {ω : SpatialSample d} {C} (h : {u : Particle ω.1 | colonyOf 0 ω u = C}.Finite) :
    Finite (Incidence ω C) := by
  let S := ⋃ u ∈ {u : Particle ω.1 | colonyOf 0 ω u=C}, (fun v : Particle ω.1 ↦ (u.val,v.val)) '' {v | ParticleAdj u v}
  have hs : S.Finite := h.biUnion fun u _ ↦ (finite_particle_neighbors u).image _
  have hf := ((hs.image Option.some).insert none).preimage (Incidence.key_injective (ω := ω) (C := C)).injOn
  apply Set.finite_univ_iff.mp (hf.subset ?_)
  rintro (⟨u,v,ha,hu,_⟩ | ⟨_⟩) _
  · exact Or.inr ⟨_,Set.mem_biUnion hu ⟨v,ha,rfl⟩,rfl⟩
  · exact Or.inl rfl

/-- The root dimer has left endpoint zero. -/
theorem root_base (ω : SpatialSample d) : colonyBase 0 ω (colonyOf 0 ω (root ω.1)) = 0 := by
  change base (position 0 ω.2 []) = 0
  ext i
  by_cases hi : i=0 <;> simp [base,hi,Function.update_of_ne]

/-- The prescribed incidence is its actual outward lattice bond. The formal
port is the second coordinate step at zero, outside the network of intercolony edges. -/
def Incidence.port (hd : 2 ≤ d) {ω : SpatialSample d} {C} (i : Incidence ω C) : Port (colonyBase 0 ω C) := by
  cases i with
  | formal hc => rw [← hc,root_base]; exact formalRootPort hd
  | external u v ha hu hv =>
    have hn : colonyOf 0 ω u ≠ colonyOf 0 ω v := fun he ↦ hv (he.symm.trans hu)
    exact hu ▸ portOfBond (tree_join ha hn)

/-- Names lie in the same unit interval as the manuscript's independent names. -/
abbrev ColonyName := Set.Icc (0 : ℝ) 1

/-- The public data record the dimers and root, plus physical bonds and both
mark flags along fixed tree edges (in both orientations). -/
structure MarkedObservation (d : ℕ) where
  dimers : Set (ColonyName × Site d)
  rootName : ColonyName
  rootMarked : Bool
  fixed : Set (ColonyName × ColonyName × Site d × Site d × Bool × Bool)

/-- Build the observation from the actual contracted genealogy and its named, marked incidences. -/
def markedObservation (ω : SpatialSample d) (name : Colony (0 : Site d) ω → ColonyName)
    (mark : ∀ C, Incidence ω C → Bool) : MarkedObservation d where
  dimers := Set.range fun C ↦ (name C,colonyBase 0 ω C)
  rootName := name (colonyOf 0 ω (root ω.1))
  rootMarked := mark _ (.formal rfl)
  fixed := {t | ∃ (u v : Particle ω.1) (ha : ParticleAdj u v) (hn : colonyOf 0 ω u ≠ colonyOf 0 ω v),
    let l := mark _ (.external u v ha rfl hn.symm)
    let r := mark _ (.external v u ha.symm rfl hn)
    (l || r) = true ∧ t = (name (colonyOf 0 ω u),name (colonyOf 0 ω v),position 0 ω.2 u.val,position 0 ω.2 v.val,l,r)}

/-- Recover the candidate network with each physical lattice bond counted separately, using only the observation. -/
def MarkedObservation.hasBond (D : MarkedObservation d) (u v : ColonyName) (xy : Site d × Site d) : Prop :=
  ∃ a b : Site d, (u,a) ∈ D.dimers ∧ (v,b) ∈ D.dimers ∧ xy ∈ bonds a b

/-- With distinct colony names the observed network agrees on every named
bond with the actual network of dimer colonies, for every marking. -/
theorem observed_bond_iff (ω : SpatialSample d) (name : Colony (0 : Site d) ω → ColonyName)
    (hinj : Function.Injective name) (mark : ∀ C, Incidence ω C → Bool) (C D : Colony 0 ω) (xy : Site d × Site d) :
    (markedObservation ω name mark).hasBond (name C) (name D) xy ↔ xy ∈ joiningBonds C D := by
  constructor
  · rintro ⟨a,b,⟨U,hu⟩,⟨V,hv⟩,h⟩
    obtain ⟨he,rfl⟩ := Prod.mk.inj hu
    obtain ⟨he',rfl⟩ := Prod.mk.inj hv
    simpa only [joiningBonds,hinj he,hinj he'] using h
  · intro h; exact ⟨_,_,⟨C,rfl⟩,⟨D,rfl⟩,h⟩

end BRW.Simplified.Dimer

