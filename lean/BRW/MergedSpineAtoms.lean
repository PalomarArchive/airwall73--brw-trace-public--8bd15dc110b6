module

public import BRW.MergedStarEvents

@[expose] public section

/-! Countable support for the conditional counting measure. Sides are
sets of names, with no spatial identification of different particles.
Each finite side has only finitely many crossing pairs. -/

noncomputable section
open LatticeProb MeasureTheory Filter
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five
variable [ambientStar : StarDimension]

def subsets (D : Observations starDim) : Set (Set Name) :=
  {A | A.Finite ∧ A ⊆ Prod.fst '' D.stars}

def atoms (D : Observations starDim) : Set CutMark :=
  {m | m.rootSide ∈ subsets D ∧ m.edge ∈ crossing D m.rootSide}

theorem subsets_countable (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, (subsets D).Countable := by
  filter_upwards [selections p] with D h
  exact (Set.countable_range (side D)).mono fun A ha ↦ h.1 A ha.1 ha.2

variable {p : CriticalOffspring} {D : Observations starDim}

theorem Geometry.crossing_finite (h : Geometry D) {A : Set Name} (ha : A.Finite) :
    (crossing D A).Finite := by
  refine ((ha.biUnion fun u _ ↦ h.inc u).image Subtype.val).subset ?_
  intro e he
  refine ⟨⟨e,he.1⟩,?_,rfl⟩
  rcases he.2 with h|h
  · exact Set.mem_biUnion h.1 (Or.inl rfl)
  · exact Set.mem_biUnion h.1 (Or.inr rfl)

theorem measurable_atom {A : Set Name} (ha : A.Finite) (e : NamedEdge starDim) :
    MeasurableSet {m : CutMark | m.rootSide = A ∧ m.edge = e} :=
  (measurable_mark_side ha).inter (measurable_mark_edge e)

theorem measurable_atoms (hg : Geometry D) (hc : (subsets D).Countable) : MeasurableSet (atoms D) := by
  let _ := hc.to_subtype
  have he : atoms D = ⋃ A : subsets D, ⋃ e : crossing D A.val,
      {m : CutMark | m.rootSide = A.val ∧ m.edge = e.val} := by
    ext m
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨m.rootSide,h.1⟩,⟨m.edge,h.2⟩,rfl,rfl⟩
    · rintro ⟨A,e,hA,he⟩
      change m.rootSide ∈ subsets D ∧ m.edge ∈ crossing D m.rootSide
      rw [hA,he]
      exact ⟨A.property,e.property⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro A
  let _ := (hg.crossing_finite A.property.1).to_subtype
  exact MeasurableSet.iUnion fun _ ↦ measurable_atom A.property.1 _

theorem Regular.atoms (r : Regular p D) (hc : (subsets D).Countable)
    (hb : ∀ᵐ x ∂posterior p D, ∀ n, ∀ᶠ t : ℝ in atTop, ¬ beyond D (sideAt x n) t) :
    ∀ᵐ m ∂intensity p D, m ∈ atoms D := by
  rw [r.dis,Measure.ae_sum_iff]
  intro n
  apply (ae_map_iff (measurable_mark n).aemeasurable (measurable_atoms r.geom hc)).mpr
  filter_upwards [r.path,hb] with x hx ht
  obtain ⟨t,hu,h⟩ := ((eventually_ge_atTop (0 : ℝ)).and (ht n)).exists
  exact ⟨⟨(box r.loc t).finite_toSet.subset (inside_box r.loc hu (hx.stars n) h),
    hx.stars n⟩,hx.cross n⟩

end BRW.Merged.Star
