module

public import BRW.MergedAnnularPrefix
public import BRW.SimplifiedEndpointPairLaw
import all BRW.SimplifiedFiniteSpine
import all BRW.ProofGluingReconstruction

@[expose] public section

/-! A chart for an edge in an endpoint sample is an early event.
The steps use the two ordered prefixes, including the unobserved
direction into the final vacant slot. One extra spine level suffices
for all those steps. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Annular
open Simplified Cut
open private measurable_particle from BRW.SimplifiedFiniteSpine
open private directionVector_injective from BRW.ProofGluingReconstruction

def visible (g : KestenSample) (i : ℕ) (w : List ℕ) :=
  w ∈ kestenTree g ∧ ¬spine g (i+1) <+: w

theorem step_event {d : ℕ} {g : KestenSample} {i : ℕ} {w : List ℕ}
    (hw : visible g i w) (hn : w ≠ []) (a : Dir d) :
    MeasurableSet[sectionSpace g i] {δ : StepField d | δ w = a} := by
  induction w using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton v j _ =>
    have hv : visible g i v :=
      ⟨Descriptive.Tree.mem_of_append hw.1,fun he ↦ hw.2 (he.trans (List.prefix_append ..))⟩
    let E (u : List ℕ) (x : Site d) := {r : SpineRecord d | r.particles u = Sum.inr x}
    have hm (u x) : MeasurableSet (E u x) :=
      measurable_particle u (show MeasurableSet ({Sum.inr x} : Set (Unit ⊕ Site d)) from by
        simpa only [Set.image_singleton] using (show MeasurableSet
          ((Sum.inr : Site d → Unit ⊕ Site d) '' {x}) from (measurableSet_singleton x).inr_image))
    refine ⟨⋃ x, E v x ∩ E (v++[j]) (x+dirVec a),.iUnion fun x ↦ (hm ..).inter (hm ..),?_⟩
    ext δ
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,E,Set.mem_setOf_eq,
      truncateSpine,ite_eq_left (show v ∈ kestenTree g ∧ ¬spine g (i+1) <+: v from hv),
      ite_eq_left (show v++[j] ∈ kestenTree g ∧ ¬spine g (i+1) <+: v++[j] from hw),Sum.inr.injEq]
    constructor
    · rintro ⟨x,rfl,h⟩
      rw [position_child] at h
      exact directionVector_injective (add_left_cancel h)
    · intro h
      exact ⟨_,rfl,by rw [position_child,h]⟩

variable [ambientStar : StarDimension] {c b : SpatialCutPrefix} {ω : SpatialSample starDim}

theorem visible_parent (h : ω ∈ jointCut c b) {w : List ℕ} (hw : w ∈ endpointParticles c b) :
    visible ω.1 (endpointDepth c b + 1) w := by
  obtain ⟨ht,hn⟩ := (jointCut_particles h w).mp hw
  have he : spine ω.1 (endpointDepth c b+1) = c.1.exitWord ++ b.1.exitWord := jointCut_slot h
  exact ⟨ht,fun hp ↦ hn (he ▸ (spine_prefix ω.1 (Nat.le_succ _)).trans hp)⟩

theorem visible_last (h : ω ∈ jointCut c b) :
    visible ω.1 (endpointDepth c b + 1) (c.1.exitWord ++ b.1.exitWord) := by
  have he : spine ω.1 (endpointDepth c b+1) = c.1.exitWord ++ b.1.exitWord := jointCut_slot h
  rw [← he]
  exact ⟨spine_mem_kestenTree _ _,fun hp ↦ by simpa using hp.length_le⟩

theorem visible_near (h : ω ∈ jointCut c b) {w : List ℕ} (hw : w ∈ c.1.steps) :
    visible ω.1 (endpointDepth c b + 1) w ∧ w ≠ [] := by
  rcases mem_insert.mp hw with rfl|hm
  · have hb : [] ∈ b.1.parents := (b.1.rootSide _).mpr
      ⟨root_mem_ordinaryTree _,by simpa using b.1.exit_nonempty⟩
    exact ⟨visible_parent h (.inr ⟨[],hb,List.append_nil _⟩),c.1.exit_nonempty⟩
  · exact ⟨visible_parent h (.inl (mem_erase.mp hm).2),(mem_erase.mp hm).1⟩

theorem visible_far (h : ω ∈ jointCut c b) {w : List ℕ} (hw : w ∈ b.1.steps) :
    visible ω.1 (endpointDepth c b + 1) (c.1.exitWord ++ w) ∧ w ≠ [] := by
  rcases mem_insert.mp hw with rfl|hm
  · exact ⟨visible_last h,b.1.exit_nonempty⟩
  · exact ⟨visible_parent h (.inr ⟨w,(mem_erase.mp hm).2,rfl⟩),(mem_erase.mp hm).1⟩

theorem chart_section (c b : SpatialCutPrefix) (g : KestenSample) :
    MeasurableSet[sectionSpace g (endpointDepth c b+1)] (Prod.mk g ⁻¹' jointCut c b) := by
  by_cases hh : (Prod.mk g ⁻¹' jointCut c b).Nonempty
  · obtain ⟨δ,h⟩ := hh
    change (g,δ) ∈ jointCut c b at h
    have he : (Prod.mk g ⁻¹' jointCut c b) =
        (⋂ v : ↥b.1.steps, {η : StepField starDim | η (c.1.exitWord ++ v.val) = b.directions v.val}) ∩
        (⋂ w : ↥c.1.steps, {η : StepField starDim | η w.val = c.directions w.val}) := by
      ext η
      simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]
      constructor
      · intro hh
        change (g,η) ∈ jointCut c b at hh
        refine ⟨fun v ↦ ?_,fun w ↦ c.steps_agree hh.2 w.property⟩
        have ht := b.steps_agree hh.1 v.property
        simpa [SpatialCutPrefix.continuation,(visible_far h v.property).2] using ht
      · rintro ⟨hb,hc⟩
        refine ⟨⟨h.1.1,?_⟩,⟨h.2.1,fun w hw ↦ hc ⟨w,hw⟩⟩⟩
        intro v hv
        change η (if v = [] then [] else c.1.exitWord ++ v) = b.directions v
        rw [ite_eq_right (visible_far h hv).2]
        exact hb ⟨v,hv⟩
    rw [he]
    exact (MeasurableSet.iInter fun v ↦ step_event (visible_far h v.property).1
        (by simp [(visible_far h v.property).2]) _).inter
      (.iInter fun w ↦ step_event (visible_near h w.property).1 (visible_near h w.property).2 _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hh]
    exact @MeasurableSet.empty _ (sectionSpace g (endpointDepth c b+1))

end BRW.Merged.Annular
