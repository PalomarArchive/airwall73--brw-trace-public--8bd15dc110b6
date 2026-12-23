module

public import BRW.MergedCapacityGreen
import all BRW.OrdinaryPoint
import all BRW.ProofOrdinaryRadiusTail

@[expose] public section

/-! Hitting an arbitrary finite set. The root is counted at time zero.
Splitting into child trees keeps the incoming step of every child. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Capacity
open BRW.Ord
open BRW.Ord (childSample Branches branches)
open private hit_measurable position_cons from BRW.OrdinaryPoint
open private mem_ordinaryTree_cons from BRW.ProofOrdinaryRadiusTail

variable {d : ℕ} (Q : Finset (Site d))

def visitsSet (x : Site d) : Set (Sample d) :=
  {t | ∃ w ∈ ordinaryTree t.1, position x t.2 w ∈ Q}

theorem union_visits (x : Site d) :
    visitsSet Q x = ⋃ y ∈ Q, {t | 0 < visits x y t} := by
  ext t
  simp only [visitsSet,Set.mem_ofPred_eq,Set.mem_iUnion,visits,localTime_pos_iff]
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨_,h,w,hw,rfl⟩
  · rintro ⟨y,hy,w,hw,rfl⟩
    exact ⟨w,hw,hy⟩

theorem measurable_visitsSet (x : Site d) : MeasurableSet (visitsSet Q x) := by
  rw [union_visits]
  exact MeasurableSet.biUnion Q.countable_toSet fun y _ ↦ hit_measurable x y

def success (x : Site d) (t : Sample d) : ℝ≥0∞ := if t ∈ visitsSet Q x then 1 else 0

theorem measurable_success (x : Site d) : Measurable (success Q x) :=
  Measurable.ite (measurable_visitsSet Q x) measurable_const measurable_const

def enters (x : Site d) (t : Sample d) := success Q (x + dirVec (t.2 [])) t

theorem measurable_shift (F : Site d → Sample d → ℝ≥0∞) (hf : ∀ y, Measurable (F y))
    (x : Site d) : Measurable (fun t : Sample d ↦ F (x+dirVec (t.2 [])) t) := by
  have he : Measurable (fun t : Sample d ↦ (t.2 [],t)) :=
    ((measurable_pi_apply []).comp (measurable_snd : Measurable (Prod.snd : Sample d → StepField d))).prodMk
      measurable_id
  exact (measurable_from_prod_countable_right (f := fun u : Dir d × Sample d ↦
    F (x+dirVec u.1) u.2) (fun a ↦ hf (x+dirVec a))).comp he

theorem measurable_enters (x : Site d) : Measurable (enters Q x) :=
  measurable_shift (success Q) (measurable_success Q) x

theorem children (x : Site d) (t : Sample d) :
    t ∈ visitsSet Q x ↔ x ∈ Q ∨ ∃ j ∈ range (t.1 []),
      childSample t j ∈ visitsSet Q (x+dirVec ((childSample t j).2 [])) := by
  constructor
  · rintro ⟨(_|⟨j,w⟩),hw,h⟩
    · exact Or.inl (by simpa using h)
    obtain ⟨hj,hw⟩ := (mem_ordinaryTree_cons ..).mp hw
    rw [position_cons] at h
    exact Or.inr ⟨j,mem_range.mpr hj,w,hw,h⟩
  · rintro (h|⟨j,hj,w,hw,h⟩)
    · exact ⟨[],root_mem_ordinaryTree _,by simpa using h⟩
    exact ⟨j::w,(mem_ordinaryTree_cons ..).mpr ⟨mem_range.mp hj,hw⟩,by rw [position_cons]; exact h⟩

variable [NeZero d] (p : CriticalOffspring)

def hitE (x : Site d) := law p d (visitsSet Q x)

def hit (x : Site d) := (hitE Q p x).toReal

theorem hit_nonneg (x : Site d) : 0 ≤ hit Q p x := ENNReal.toReal_nonneg

theorem hit_finite (x : Site d) : hitE Q p x ≠ ∞ := measure_ne_top _ _

theorem hit_mean (x : Site d) : (∫⁻ t, success Q x t ∂law p d) = hitE Q p x := by
  simpa only [success,hitE,Set.indicator_apply,Pi.one_apply] using
    lintegral_indicator_one (μ := law p d) (measurable_visitsSet Q x)

end BRW.Merged.Capacity
