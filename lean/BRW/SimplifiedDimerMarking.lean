module

public import BRW.SimplifiedDimerObservation
public import BRW.SimplifiedDimerCoefficients

@[expose] public section

/-! Sampling marks on the incidence fibre of a realized dimer tree in §6.2.
The local kernel uses the positive expansion of the actual stopped weights.
A finite set of observed bonds may use the same physical port more than once. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal NNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A finite labelling of the actual incidences at one colony, including the root's formal port. -/
structure Inventory (ω : SpatialSample d) (C : Colony (0 : Site d) ω) where
  labels : Finset ℕ
  incidence : ↥labels ≃ Incidence ω C

/-- Almost every spatial Kesten tree admits finite inventories at all its dimer colonies. -/
theorem inventories_ae (p : CriticalOffspring) (hd : 4<d) :
    ∀ᵐ ω ∂spatialLaw p d, ∀ C : Colony 0 ω, Nonempty (Inventory ω C) := by
  filter_upwards [finite_dimer_fibres p hd (0 : Site d)] with ω h
  intro C
  let _ := finite_incidences (h.1 C)
  let _ := Fintype.ofFinite (Incidence ω C)
  let n := Fintype.card (Incidence ω C)
  exact ⟨⟨range n,Fintype.equivOfCardEq (by simp [n])⟩⟩

/-- A default outward port for labels outside the inventory. -/
def defaultPort (hd : 2≤d) (a : Site d) : Port a := by
  let j : Fin d := ⟨1,by omega⟩
  have hj : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
  refine ⟨a,a+unit j,mem_insert_self ..,?_,⟨j,Or.inl rfl⟩⟩
  intro h
  rcases mem_insert.mp h with he | he
  · have hh := congrFun he j
    simp [unit] at hh
  · have hh := congrFun (mem_singleton.mp he) j
    simp [unit,Pi.single_eq_of_ne hj] at hh

/-- The actual prescribed bond of each incidence label. -/
def Inventory.portAt {ω : SpatialSample d} {C} (L : Inventory ω C) (hd : 2≤d) (i : ℕ) : Port (colonyBase 0 ω C) :=
  if hi : i ∈ L.labels then (L.incidence ⟨i,hi⟩).port hd else defaultPort hd _

/-- Unnormalized mass of a marked subset at a dimer. -/
def markMass (ε : ℝ≥0) (B : Finset ℕ → ℝ≥0) (I J : Finset ℕ) : ℝ≥0∞ :=
  (B J : ℝ≥0∞)*(ε:ℝ≥0∞)^(I.card-J.card)

/-- Conditional mark probabilities for positive coefficients of the expansion at this actual inventory. -/
def Inventory.markLaw {ω : SpatialSample d} {C} (L : Inventory ω C) (hd : 2≤d) (p : CriticalOffspring)
    (ε : ℝ≥0) (B : Finset ℕ → ℝ≥0) (hB : 0 < B L.labels)
    (h : weight p (L.portAt hd) L.labels = ∑ J ∈ L.labels.powerset, markMass ε B L.labels J) :
    PMF L.labels.powerset := by
  have hpos : 0 < weight p (L.portAt hd) L.labels := by
    rw [h]
    apply (show 0 < markMass ε B L.labels L.labels by simpa [markMass] using hB).trans_le
    exact single_le_sum (fun _ _ ↦ zero_le) (mem_powerset.mpr Finset.Subset.rfl)
  refine PMF.ofFintype (fun J ↦ markMass ε B L.labels J.val / weight p (L.portAt hd) L.labels) ?_
  simp only [div_eq_mul_inv,← sum_mul,sum_coe_sort,← h]
  exact ENNReal.mul_inv_cancel hpos.ne' (weight_ne_top p (L.portAt hd) L.labels)

/-- Multiplying the local mark probability by the actual stopped-tree weight
cancels the normalizing denominator, leaving the specified density factor. -/
theorem Inventory.mark_density {ω : SpatialSample d} {C} (L : Inventory ω C) (hd : 2≤d) (p : CriticalOffspring)
    (ε : ℝ≥0) (B : Finset ℕ → ℝ≥0) (hB : 0 < B L.labels)
    (h : weight p (L.portAt hd) L.labels = ∑ J ∈ L.labels.powerset, markMass ε B L.labels J) (J : L.labels.powerset) :
    L.markLaw hd p ε B hB h J * weight p (L.portAt hd) L.labels = markMass ε B L.labels J.val := by
  have hp : 0 < weight p (L.portAt hd) L.labels := by
    rw [h]
    apply (show 0 < markMass ε B L.labels L.labels by simpa [markMass] using hB).trans_le
    exact single_le_sum (fun _ _ ↦ zero_le) (mem_powerset.mpr Finset.Subset.rfl)
  change (_ / weight p (L.portAt hd) L.labels) * _ = _
  rw [div_eq_mul_inv,mul_assoc,ENNReal.inv_mul_cancel hp.ne' (weight_ne_top p (L.portAt hd) L.labels),mul_one]

/-- Independent marking on all finite incidence sets, conditional on the realized tree and labelling. -/
def markExperiment {ω : SpatialSample d} (L : ∀ C, Inventory ω C) (law : ∀ C, PMF (L C).labels.powerset) :=
  Measure.infinitePi fun C ↦ (law C).toMeasure

/-- The joint probability of any finitely specified marking is the product of its local probabilities. -/
theorem markExperiment_cylinder {ω : SpatialSample d} (L : ∀ C, Inventory ω C) (law : ∀ C, PMF (L C).labels.powerset)
    (S : Finset (Colony 0 ω)) (J : ∀ C, ↥(L C).labels.powerset) :
    markExperiment L law (Set.pi (S : Set _) (fun C ↦ {J C})) = ∏ C ∈ S, law C (J C) := by
  rw [markExperiment,Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  exact prod_congr rfl fun C _ ↦ PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

/-- The public marked observation built from a sample of the product experiment. -/
def observeMarks {ω : SpatialSample d} (L : ∀ C, Inventory ω C) (name : Colony (0 : Site d) ω → ColonyName)
    (J : ∀ C, ↥(L C).labels.powerset) : MarkedObservation d :=
  markedObservation ω name fun C i ↦ decide (((L C).incidence.symm i).val ∈ (J C).val)

end BRW.Simplified.Dimer

