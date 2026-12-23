module

public import BRW.MergedFreeRay
public import BRW.MergedSuccessEvent
import all BRW.RecurrenceBlocks

@[expose] public section

/-! For a specified finite set of names, occurrence as the root side of
a free cut can be tested by countably many measurable statements on
the original genealogical sample. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer Recurrence
open private spine_measurable eval_at from BRW.RecurrenceBlocks
variable {d : ℕ} [NeZero d] (hd : 2 ≤ d)

def occurs (B : Set Name) : Set (MarkedInput d) :=
  {W | ∃ n, freeRayStep hd W n ∧ rayRootNames W n = B}

theorem measurable_free_step (n : ℕ) :
    MeasurableSet {W : MarkedInput d | freeRayStep hd W n} := by
  let v (i : ℕ) (W : MarkedInput d) := spine W.1.1 i
  have hv (i) : Measurable (v i) := (spine_measurable i).comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun W : MarkedInput d ↦ position 0 W.1.2) :=
    .of_eval fun u ↦ (measurable_position 0 u).comp (measurable_snd.comp measurable_fst)
  have hs (i) : Measurable (fun W : MarkedInput d ↦ base (spatialSpine 0 W.1 i)) :=
    (measurable_of_countable base).comp (eval_at (v i) _ (hv i) hx)
  have hm (i j : ℕ) : Measurable (fun W : MarkedInput d ↦
      wordMark hd W (v i W) (some (v i W,v j W))) := by
    apply (measurable_from_prod_countable_right
      (f := fun q : (List ℕ × List ℕ) × MarkedInput d ↦ wordMark hd q.2 q.1.1 (some q.1))
        (fun q ↦ measurable_wordMark hd q.1 (some q))).comp
      (((hv i).prodMk (hv j)).prodMk measurable_id)
  exact (measurableSet_eq_fun (hs n) (hs (n+1))).compl.inter
    ((measurableSet_eq_fun (hm n (n+1)) measurable_const).inter
      (measurableSet_eq_fun (hm (n+1) n) measurable_const))

def rootWord (n : ℕ) (u : List ℕ) : Set (MarkedInput d) :=
  {W | u ∈ kestenTree W.1.1 ∧ ¬spine W.1.1 (n+1) <+: u}

theorem measurable_rootWord (n : ℕ) (u : List ℕ) : MeasurableSet (rootWord (d := d) n u) := by
  have ht : Measurable (fun W : MarkedInput d ↦ W.1.1) := measurable_fst.comp measurable_fst
  exact (ht (measurableSet_mem_kestenTree u)).inter
    (((spine_measurable (n+1)).comp ht) (Set.to_countable {w | ¬w <+: u}).measurableSet)

theorem ray_name_mem (W : MarkedInput d) (n : ℕ) (a : Name) :
    a ∈ rayRootNames W n ↔ ∃ u, W ∈ rootWord n u ∧ wordName W u = a := by
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,rfl⟩

theorem measurable_side {B : Set Name} (hB : B.Finite) (n : ℕ) :
    MeasurableSet {W : MarkedInput d | rayRootNames W n = B} := by
  let _ := hB.fintype
  have he : {W : MarkedInput d | rayRootNames W n = B} =
      {W | ∀ u, W ∉ rootWord n u ∨ wordName W u ∈ B} ∩
        {W | ∀ a : B, ∃ u, W ∈ rootWord n u ∧ wordName W u = a.val} := by
    ext W
    constructor
    · intro h
      change rayRootNames W n = B at h
      exact ⟨fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ h ▸
          (ray_name_mem W n _).mpr ⟨u,not_not.mp hu,rfl⟩,
        fun a ↦ (ray_name_mem W n _).mp (h.symm ▸ a.property)⟩
    · rintro ⟨hl,hr⟩
      apply Set.Subset.antisymm
      · intro a ha
        obtain ⟨u,hu,rfl⟩ := (ray_name_mem W n a).mp ha
        exact (hl u).resolve_left (not_not.mpr hu)
      · exact fun a ha ↦ (ray_name_mem W n a).mpr (hr ⟨a,ha⟩)
  rw [he]
  simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_or]
  exact (MeasurableSet.iInter fun u ↦ (measurable_rootWord (d := d) n u).compl.union
      (measurable_wordName u hB.measurableSet)).inter
    (.iInter fun a ↦ .iUnion fun u ↦ (measurable_rootWord n u).inter
      (measurableSet_eq_fun (measurable_wordName u) measurable_const))

theorem measurable_occurs {B : Set Name} (hB : B.Finite) :
    MeasurableSet (occurs hd B) := by
  simp only [occurs,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun n ↦ (measurable_free_step hd n).inter (measurable_side hB n)

end BRW.Merged
