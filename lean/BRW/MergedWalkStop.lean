module

public import BRW.OrdinaryPoint
import all BRW.OrdinaryStopping
import all BRW.OrdinaryPoint

@[expose] public section

/-! The actual infinite uniform increment space and bounded stopping.
All word lengths, including zero, are projections of one probability law. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Walk
open Ord
open BRW.Ord (stop extendWord walkSegment)
open private stop_spec stop_mem pos_extend stop_extend stopped_sqNorm_mean from BRW.OrdinaryStopping
open BRW.Ord (stoppedGreen)
open private walk_lintegral_extend green_split from BRW.OrdinaryPoint

variable {d : ℕ} [NeZero d]

abbrev Stream (d : ℕ) := ℕ → Dir d
def law (d : ℕ) [NeZero d] := Measure.infinitePi fun _ : ℕ ↦ stepLaw d

instance : IsProbabilityMeasure (law d) := by unfold law; infer_instance

def prefixWord (n : ℕ) (w : Stream d) (i : Fin n) := w i

theorem prefix_law (n : ℕ) :
    MeasurePreserving (prefixWord n) (law d) (LatticeProb.walkLaw d n) := by
  rw [walkLaw_eq_pi,← Measure.infinitePi_eq_pi]
  exact ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ stepLaw d) Fin.val_injective⟩

def atTime (x : Site d) (w : Stream d) (n : ℕ) := x + pos (prefixWord n w) n

theorem word_position (w : Stream d) (x : Site d) {m n : ℕ} (h : n ≤ m) :
    x + pos (prefixWord m w) n = atTime x w n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [← pos_init (prefixWord (m+1) w) h]
    exact ih

theorem increment (x : Site d) (w : Stream d) (n : ℕ) :
    atTime x w (n+1) = atTime x w n + dirVec (w n) := by
  change x + pos (prefixWord (n+1) w) (n+1) = _
  rw [pos_succ _ _ (Nat.lt_succ_self n),← add_assoc,word_position w _ (Nat.le_succ n)]
  rfl

theorem time_law (x : Site d) (n : ℕ) :
    MeasurePreserving (fun w : Stream d ↦ walkSegment x (prefixWord n w))
      (law d) (walkPathLaw x n) :=
  (show MeasurePreserving (walkSegment x) (LatticeProb.walkLaw d n) (walkPathLaw x n)
    from ⟨measurable_of_countable _,rfl⟩).comp (prefix_law n)

theorem measurable_time (x : Site d) (n : ℕ) :
    Measurable (fun w ↦ atTime x w n) :=
  (measurable_pi_apply (Fin.last n)).comp (time_law x n).measurable

theorem at_time_mass (x y : Site d) (n : ℕ) :
    law d {w | atTime x w n = y} = srwMass n x y :=
  ((time_law x n).measure_preimage
    (Set.to_countable {γ : Segment d n | γ (Fin.last n) = y}).measurableSet.nullMeasurableSet).trans
      (walkPathLaw_last x y n)

def capped (A : Set (Site d)) (w : Stream d) (m : ℕ) := stop A (prefixWord m w)

theorem capped_mean (A : Set (Site d)) (m : ℕ) :
    (∫ w, sqNorm (atTime 0 w (capped A w m)) ∂law d) =
      ∫ w, (capped A w m : ℝ) ∂law d := by
  have he (w : Stream d) : atTime 0 w (capped A w m) =
      pos (prefixWord m w) (stop A (prefixWord m w)) := by
    simpa [capped] using (word_position w 0 (stop_spec A (prefixWord m w)).1).symm
  simp_rw [he,capped]
  have pull (f : (Fin m → Dir d) → ℝ) :
      (∫ w, f (prefixWord m w) ∂law d) = ∫ u, f u ∂LatticeProb.walkLaw d m := by
    rw [← (prefix_law m).map_eq,integral_map_of_stronglyMeasurable (prefix_law m).measurable
      (measurable_of_countable f).stronglyMeasurable]
  exact (pull (fun u ↦ sqNorm (pos u (stop A u)))).trans
    ((stopped_sqNorm_mean A m).trans (pull fun u ↦ (stop A u : ℝ)).symm)

theorem green_step (x y : Site d) :
    srwGreen x y = (if x = y then 1 else 0) + ∑' v, srwStep x v * srwGreen v y :=
  green_split x y

theorem harmonic (x y : Site d) (h : x ≠ y) :
    (∫⁻ a, srwGreen (x + dirVec a) y ∂stepLaw d) = srwGreen x y := by
  let V (a : Dir d) := x + dirVec a
  rw [green_step x y,ite_eq_right h,zero_add,
    ← lintegral_map (measurable_of_countable (fun v ↦ srwGreen v y)) (measurable_of_countable V),
    lintegral_countable']
  refine tsum_congr fun v ↦ ?_
  rw [Measure.map_apply (measurable_of_countable V) (measurableSet_singleton v),mul_comm]
  rfl

/-- Stop when the displacement enters A. Before that time the target is absent. -/
theorem capped_green (x y : Site d) (A : Set (Site d)) (ha : y-x ∈ A) (m : ℕ) :
    (∫⁻ w, srwGreen (atTime x w (capped A w m)) y ∂law d) = srwGreen x y := by
  have he (w : Stream d) : srwGreen (atTime x w (capped A w m)) y =
      stoppedGreen x y A (prefixWord m w) := by
    rw [stoppedGreen,word_position w _ (stop_spec A (prefixWord m w)).1]
    rfl
  simp_rw [he]
  refine ((prefix_law m).lintegral_comp (measurable_of_countable (stoppedGreen x y A))).trans ?_
  clear he
  induction m with
  | zero =>
    have h0 (u : Fin 0 → Dir d) : stoppedGreen x y A u = srwGreen x y := by
      simp [stoppedGreen,Nat.eq_zero_of_le_zero (stop_spec A u).1,pos_zero]
    simp [h0]
  | succ m ih =>
    rw [walk_lintegral_extend]
    refine (lintegral_congr fun u ↦ ?_).trans ih
    obtain ⟨hu,he',_⟩ := stop_spec A u
    by_cases h : pos u (stop A u) ∈ A
    · simp only [stoppedGreen,stop_extend,h,ite_true,pos_extend u _ hu,
        lintegral_const,measure_univ,mul_one]
    have hstep (a : Dir d) : pos (extendWord u a) (m+1) = pos u m + dirVec a := by
      rw [pos_succ _ _ (Nat.lt_succ_self m),pos_extend u a le_rfl]
      change _ + dirVec (extendWord u a (Fin.last m)) = _
      rw [extendWord,Fin.snoc_last]
    simp only [stoppedGreen,stop_extend,ite_eq_right h,hstep,← add_assoc]
    rw [he'.resolve_right h]
    apply harmonic
    intro e
    rw [he'.resolve_right h] at h
    exact h (by simpa [← e] using ha)

end BRW.Merged.Walk
