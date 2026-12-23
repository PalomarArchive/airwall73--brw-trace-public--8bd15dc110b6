module

public import BRW.SimplifiedFiniteSpine
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! The entire increment sequence, jointly with the genealogy.
Fixing the genealogy only selects an injective subsequence of the
independent step field. -/

noncomputable section
open MeasureTheory LatticeProb

namespace BRW.Merged
variable {d : ℕ} [NeZero d]

def spineDirections (ω : SpatialSample d) (n : ℕ) : Dir d := ω.2 (spine ω.1 (n+1))

theorem measurable_spineDirections : Measurable (spineDirections (d := d)) := by
  apply measurable_pi_iff.mpr
  intro n S hS
  have e : {ω : SpatialSample d | spineDirections ω n ∈ S} =
      ⋃ w, {g : KestenSample | w = spine g (n+1)} ×ˢ {δ : StepField d | δ w ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_prod]
    exact ⟨fun h ↦ ⟨_,rfl,h⟩,fun ⟨_,rfl,h⟩ ↦ h⟩
  change MeasurableSet {ω : SpatialSample d | spineDirections ω n ∈ S}
  rw [e]
  exact MeasurableSet.iUnion fun w ↦
    (measurableSet_eq_spine w (n+1)).prod ((measurable_pi_apply w) hS)

theorem spine_directions_law (p : CriticalOffspring) :
    MeasurePreserving (fun ω : SpatialSample d ↦ (ω.1,spineDirections ω))
      (spatialLaw p d) ((kestenLaw p).prod (Measure.infinitePi fun _ : ℕ ↦ stepLaw d)) := by
  unfold spatialLaw
  refine (MeasurePreserving.id _).skew_product
    (g := fun g δ ↦ spineDirections (d := d) (g,δ)) measurable_spineDirections
    (ae_of_all _ fun g ↦ ?_)
  apply Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ stepLaw d)
    (f := fun n : ℕ ↦ spine g (n+1))
  intro i j h
  simpa using congrArg List.length h

theorem spine_increment (x : Site d) (ω : SpatialSample d) (n : ℕ) :
    spatialSpine x ω (n+1) = spatialSpine x ω n + dirVec (spineDirections ω n) :=
  position_child _ _ _ _

open private endpoint_mass from BRW.SimplifiedFiniteSpine in
theorem spine_marginal (p : CriticalOffspring) (n : ℕ) (z : Site d) :
    spatialLaw p d {ω | spatialSpine 0 ω n = z} = srwMass n 0 z :=
  endpoint_mass p n z

end BRW.Merged
