module

public import BRW.MergedUniformMark
public import BRW.MergedSuccessEvent

@[expose] public section

/-! One independent uniform variable at every particle, independent
of the tree and the names. The remaining table coordinates extend the
probability space to the seed representation used for exchange. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical
namespace BRW.Merged.Uniform
open Simplified.Dimer

abbrev Seeds (d : ℕ) [NeZero d] := List ℕ × Table d
abbrev Input (d : ℕ) [NeZero d] :=
  SpatialSample d × (List ℕ → Name) × (Seeds d → Name)

variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d)

def inputLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] : Measure (Input d) :=
  (spatialLaw p d).prod ((nameLaw (List ℕ)).prod (nameLaw (Seeds d)))

instance : IsProbabilityMeasure (inputLaw p d) := by unfold inputLaw; infer_instance

def seeds (W : Seeds d → Name) (q : Seeds d) := draw (tableMarkMeasure p hd q.2) (W q)

def output (X : Input d) : MarkedInput d := (X.1,X.2.1,seeds p hd X.2.2)

theorem seed_preserving :
    MeasurePreserving (seeds p hd) (nameLaw (Seeds d)) (seedLaw p hd) := by
  let f (q : Seeds d) := draw (tableMarkMeasure p hd q.2)
  have hm : ∀ q, Measurable (f q) := fun q ↦ measurable_draw _
  refine ⟨Measurable.of_eval fun q ↦ (hm q).comp (measurable_pi_apply q),?_⟩
  unfold nameLaw BranchingProcess.fieldMeasure seeds seedLaw
  rw [Measure.infinitePi_map_pi _ hm]
  exact congrArg Measure.infinitePi (funext fun q ↦ (law _).map_eq)

theorem output_preserving :
    MeasurePreserving (output p hd) (inputLaw p d) (markedInputLaw p hd) :=
  (MeasurePreserving.id (spatialLaw p d)).prod
    ((MeasurePreserving.id (nameLaw (List ℕ))).prod (seed_preserving p hd))

def coordinate (ω : SpatialSample d) (w : List ℕ) : Seeds d := (w,readTable hd ω w)

def uniforms (X : Input d) (w : List ℕ) := X.2.2 (coordinate hd X.1 w)

theorem measurable_uniforms : Measurable (uniforms hd) := by
  apply Measurable.of_eval
  intro w
  exact (measurable_from_prod_countable_right (f := fun t : Table d × (Seeds d → Name) ↦
      t.2 (w,t.1)) (fun T ↦ measurable_pi_apply (w,T))).comp
    (((measurable_readTable hd w).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

theorem conditional (ω : SpatialSample d) :
    MeasurePreserving (fun W : Seeds d → Name ↦ fun w ↦ W (coordinate hd ω w))
      (nameLaw (Seeds d)) (nameLaw (List ℕ)) := by
  refine ⟨Measurable.of_eval fun w ↦ measurable_pi_apply _,?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Seeds d ↦ (volume : Measure Name))
    (f := coordinate hd ω) (fun _ _ h ↦ congrArg Prod.fst h)

theorem joint :
    MeasurePreserving (fun X : Input d ↦ (X.1,X.2.1,uniforms hd X)) (inputLaw p d)
      ((spatialLaw p d).prod ((nameLaw (List ℕ)).prod (nameLaw (List ℕ)))) := by
  exact (MeasurePreserving.id (spatialLaw p d)).skew_product
    (g := fun ω (X : (List ℕ → Name) × (Seeds d → Name)) ↦ (X.1,uniforms hd (ω,X)))
    ((measurable_fst.comp measurable_snd).prodMk (measurable_uniforms hd))
    (ae_of_all _ fun ω ↦ ((MeasurePreserving.id (nameLaw (List ℕ))).prod (conditional hd ω)).map_eq)

theorem at_entrance (X : Input d) (w : List ℕ) :
    sampleMarks hd X.1 (output p hd X).2.2 w =
      draw (tableMarkMeasure p hd (readTable hd X.1 w)) (uniforms hd X w) := rfl

theorem empty (X : Input d) (w : List ℕ) (k : ℕ)
    (hp : successBound p d k ≤ emptyMass p hd (readTable hd X.1 w))
    (h : uniforms hd X w < successLevel p hd k) :
    sampleMarks hd X.1 (output p hd X).2.2 w = ∅ := by
  rw [at_entrance]
  exact empty_first _ (lt_of_lt_of_le (show (uniforms hd X w : ℝ) <
    (successBound p d k).toReal from h) (ENNReal.toReal_mono (measure_ne_top _ _) hp))

end BRW.Merged.Uniform
