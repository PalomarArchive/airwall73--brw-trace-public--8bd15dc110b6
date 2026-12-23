module

public import BRW.MeanOccupation

@[expose] public section

/-! Particle colonies and their labelled weights in §5 of `critical_brw.tex`. -/

noncomputable section

namespace BRW.Colonies

open MeasureTheory LatticeProb
open scoped ENNReal

variable {d : ℕ} [NeZero d]

/-- The arguments about a single marked tree work for every realization of the coins. -/
structure BudMarking where
  k : ℕ
  heads : List ℕ → Bool

/-- The paper chooses the offspring count once, on the positive support of the law. -/
def BudMarking.Admissible (m : BudMarking) (p : CriticalOffspring) : Prop :=
  2 ≤ m.k ∧ 0 < p.μ m.k

abbrev Particle (ω : KestenSample) := {w : List ℕ // w ∈ kestenTree ω}

def root (ω : KestenSample) : Particle ω := ⟨[], root_mem_ordinaryTree _⟩

def ParticleAdj {ω : KestenSample} (u v : Particle ω) : Prop :=
  (∃ j : ℕ, v.val = u.val ++ [j]) ∨ (∃ j : ℕ, u.val = v.val ++ [j])

theorem ParticleAdj.symm {ω : KestenSample} {u v : Particle ω} (h : ParticleAdj u v) :
    ParticleAdj v u := Or.symm h

variable (y : Site d) (ω : SpatialSample d) (m : BudMarking)

/-- A nonroot particle has one parent, hence degree `k+1` iff it has `k` children. -/
def IsBud (u : Particle ω.1) : Prop :=
  u.val ≠ [] ∧ m.heads u.val = true ∧ kestenDegree ω.1 u.val = m.k ∧
    ∀ v : Particle ω.1, ParticleAdj u v →
      position y ω.2 v.val = position y ω.2 u.val - unit (0 : Fin d)

def IsCore (u : Particle ω.1) : Prop := ¬ IsBud y ω m u

theorem root_isCore : IsCore y ω m (root ω.1) := fun h ↦ h.1 rfl

theorem adjacent_not_both_buds {u v : Particle ω.1} (huv : ParticleAdj u v)
    (hu : IsBud y ω m u) : IsCore y ω m v := by
  intro hv
  have h₁ := congrFun (hu.2.2.2 v huv) (0 : Fin d)
  have h₂ := congrFun (hv.2.2.2 u huv.symm) (0 : Fin d)
  simp only [Pi.sub_apply, unit, Pi.single_eq_same] at h₁ h₂
  omega

/-- Precisely the edges contracted in §5.1. -/
def ContractedEdge (u v : Particle ω.1) : Prop :=
  ParticleAdj u v ∧ (IsBud y ω m u ∨ IsBud y ω m v)

def Colony := Quot (ContractedEdge y ω m)

def colonyOf (u : Particle ω.1) : Colony y ω m := Quot.mk _ u

/-- A bud at `x+e₁` receives the site `x` of its core neighbours. -/
def contractedSite (u : Particle ω.1) : Site d := by
  classical
  exact if IsBud y ω m u then position y ω.2 u.val - unit (0 : Fin d)
    else position y ω.2 u.val

theorem contractedSite_eq {u v : Particle ω.1} (h : ContractedEdge y ω m u v) :
    contractedSite y ω m u = contractedSite y ω m v := by
  classical
  rcases h with ⟨he, hu | hv⟩
  · have hv := adjacent_not_both_buds y ω m he hu
    simpa only [contractedSite, ite_eq_left hu, ite_eq_right hv] using (hu.2.2.2 v he).symm
  · have hu := adjacent_not_both_buds y ω m he.symm hv
    simpa only [contractedSite, ite_eq_left hv, ite_eq_right hu] using hv.2.2.2 u he.symm

def colonySite : Colony y ω m → Site d :=
  Quot.lift (contractedSite y ω m) (fun _ _ h ↦ contractedSite_eq y ω m h)

theorem colonySite_core {u : Particle ω.1} (hu : IsCore y ω m u) :
    colonySite y ω m (colonyOf y ω m u) = position y ω.2 u.val := by
  classical
  change contractedSite y ω m u = _
  exact ite_eq_right hu

theorem colonySite_bud {u : Particle ω.1} (hu : IsBud y ω m u) :
    colonySite y ω m (colonyOf y ω m u) = position y ω.2 u.val - unit (0 : Fin d) := by
  classical
  change contractedSite y ω m u = _
  exact ite_eq_left hu

theorem exists_core_in_colony (C : Colony y ω m) :
    ∃ u : Particle ω.1, IsCore y ω m u ∧ colonyOf y ω m u = C := by
  induction C using Quot.inductionOn with
  | _ u =>
    by_cases h : IsBud y ω m u
    · have hv : u.val.dropLast ++ [u.val.getLast h.1] ∈ kestenTree ω.1 := by
        rw [List.dropLast_append_getLast h.1]
        exact u.property
      let v : Particle ω.1 := ⟨u.val.dropLast, ((child_mem_ordinaryTree _ _ _).mp hv).1⟩
      have he : ParticleAdj v u := Or.inl ⟨_, (List.dropLast_append_getLast h.1).symm⟩
      exact ⟨v, adjacent_not_both_buds y ω m he.symm h, Quot.sound ⟨he, Or.inr h⟩⟩
    · exact ⟨u, h, rfl⟩

/-- Every colony has core particles and the set of their sites is a singleton. -/
theorem unique_core_site (C : Colony y ω m) :
    ∃! x : Site d, ∃ u : Particle ω.1,
      IsCore y ω m u ∧ colonyOf y ω m u = C ∧ position y ω.2 u.val = x := by
  obtain ⟨u, hu, hC⟩ := exists_core_in_colony y ω m C
  refine ⟨colonySite y ω m C, ⟨u, hu, hC, ?_⟩, ?_⟩
  · rw [← hC, colonySite_core y ω m hu]
  · rintro x ⟨v, hv, hvC, rfl⟩
    rw [← hvC, colonySite_core y ω m hv]

/-- A single event from Lemma 2.1 gives finiteness simultaneously for all markings
and colonies. A class is contained in the union of two finite site fibres. -/
theorem finite_colonies_ae (p : CriticalOffspring) (hd : 4 < d) :
    ∀ᵐ ω ∂spatialLaw p d, ∀ (m : BudMarking) (C : Colony y ω m),
      {u : Particle ω.1 | colonyOf y ω m u = C}.Finite := by
  apply (finite_particles_at_all_sites p hd y).mono
  intro ω hω m C
  let x := colonySite y ω m C
  have hfin (z : Site d) : {u : Particle ω.1 | position y ω.2 u.val = z}.Finite := by
    apply ((hω z).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    exact fun u hu ↦ ⟨u.property, hu⟩
  apply ((hfin x).union (hfin (x + unit (0 : Fin d)))).subset
  intro u hu
  change colonyOf y ω m u = C at hu
  by_cases hb : IsBud y ω m u
  · right
    change position y ω.2 u.val = colonySite y ω m C + unit (0 : Fin d)
    rw [← hu, colonySite_bud y ω m hb, sub_add_cancel]
  · left
    change position y ω.2 u.val = colonySite y ω m C
    rw [← hu, colonySite_core y ω m hb]

/-- A boundary edge directed out of the colony, or the root's formal edge. -/
inductive Incidence (C : Colony y ω m) where
  | edge (inside outside : Particle ω.1) (adj : ParticleAdj inside outside)
      (mem : colonyOf y ω m inside = C) (nonmem : colonyOf y ω m outside ≠ C)
  | formalRoot (mem : colonyOf y ω m (root ω.1) = C)

def Incidence.carrier {C : Colony y ω m} : Incidence y ω m C → Particle ω.1
  | .edge u _ _ _ _ => u
  | .formalRoot _ => root ω.1

/-- Directions are viewed from the endpoint inside the colony. -/
def Incidence.direction {C : Colony y ω m} : Incidence y ω m C → Dir d
  | .edge u v _ _ _ =>
    if v.val.dropLast = u.val ∧ v.val ≠ [] then ω.2 v.val
    else ((ω.2 u.val).1, !(ω.2 u.val).2)
  | .formalRoot _ => (0, true)

theorem Incidence.carrier_isCore {C : Colony y ω m} (i : Incidence y ω m C) :
    IsCore y ω m (i.carrier y ω m) := by
  cases i with
  | formalRoot _ => exact root_isCore y ω m
  | edge u v he hmem hn =>
    intro hb
    have heq : colonyOf y ω m u = colonyOf y ω m v := Quot.sound ⟨he, Or.inl hb⟩
    exact hn (heq.symm.trans hmem)

end BRW.Colonies
