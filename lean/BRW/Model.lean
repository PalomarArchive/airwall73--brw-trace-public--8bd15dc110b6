module

public import BRW.Tree
public import BRW.Spatial

@[expose] public section

/-! The spatial Kesten tree of §§1–2, on the independent product of its
genealogical and spatial randomness. The starting site is a parameter. -/

noncomputable section

open LatticeProb MeasureTheory
open scoped ENNReal

namespace BRW

abbrev SpatialSample (d : ℕ) := KestenSample × StepField d

def spatialLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] : Measure (SpatialSample d) :=
  (kestenLaw p).prod (edgeStepLaw d)

instance (p : CriticalOffspring) (d : ℕ) [NeZero d] : IsProbabilityMeasure (spatialLaw p d) := by
  unfold spatialLaw
  infer_instance

variable {d : ℕ}

def spatialSpine (y : Site d) (ω : SpatialSample d) (n : ℕ) : Site d :=
  position y ω.2 (spine ω.1 n)

def particleLocalTime (y : Site d) (ω : SpatialSample d) (v : Site d) : ℝ≥0∞ :=
  localTime (kestenTree ω.1 : Set (List ℕ)) (position y ω.2) v

abbrev visitedSites (y : Site d) (ω : SpatialSample d) : Set (Site d) :=
  traceSites (kestenTree ω.1 : Set (List ℕ)) (position y ω.2)

/-- The paper's graph H, with one vertex for each visited site. -/
def spatialTrace (y : Site d) (ω : SpatialSample d) : SimpleGraph (visitedSites y ω) :=
  traceGraph (kestenTree ω.1 : Set (List ℕ)) (position y ω.2)

theorem mem_visitedSites_iff (y : Site d) (ω : SpatialSample d) (v : Site d) :
    v ∈ visitedSites y ω ↔ 0 < particleLocalTime y ω v :=
  (localTime_pos_iff _ _ _).symm

def traceRoot (y : Site d) (ω : SpatialSample d) : visitedSites y ω :=
  ⟨y, [], root_mem_ordinaryTree _, position_nil _ _⟩

section

-- All tests on a single finite address are measurable.
local instance : MeasurableSpace (List ℕ) := ⊤
local instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ ↦ trivial⟩

private theorem measurable_spine (n : ℕ) :
    Measurable (fun ω : KestenSample ↦ spine ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (f := fun a : List ℕ × MarkedFamily ↦
      a.1 ++ [a.2.2.val])).comp (ih.prodMk ((measurable_pi_apply n).comp measurable_fst))

theorem measurableSet_eq_spine (w : List ℕ) (n : ℕ) :
    MeasurableSet {ω : KestenSample | w = spine ω n} :=
  measurableSet_eq_fun measurable_const (measurable_spine n)

theorem measurable_kestenDegree (w : List ℕ) :
    Measurable (fun ω : KestenSample ↦ kestenDegree ω w) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_const (measurable_spine w.length))
  · exact (measurable_of_countable (f := fun m : MarkedFamily ↦ m.1)).comp
      ((measurable_pi_apply w.length).comp measurable_fst)
  · exact (measurable_pi_apply w).comp measurable_snd

theorem measurableSet_mem_kestenTree (w : List ℕ) :
    MeasurableSet {ω : KestenSample | w ∈ kestenTree ω} := by
  change MeasurableSet {ω : KestenSample | ∀ i : Fin w.length, w[i] < kestenDegree ω (w.take i)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_kestenDegree _)

end

theorem measurable_particleLocalTime (y v : Site d) :
    Measurable (fun ω : SpatialSample d ↦ particleLocalTime y ω v) := by
  classical
  unfold particleLocalTime localTime
  apply Measurable.tsum
  intro w
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurable_fst (measurableSet_mem_kestenTree w)).inter
    (measurableSet_eq_fun ((measurable_position y w).comp measurable_snd) measurable_const)

end BRW
