module

public import BRW.ProofContactsGrowLinearly
public import BRW.RecurrenceKestenEnds

@[expose] public section

/-! Ordinary spatial Galton–Watson trees and the survival estimate of §2.2. -/

noncomputable section

open LatticeProb MeasureTheory
open scoped ENNReal BigOperators Classical

namespace BRW

/-- The probability that generation `n` is nonempty, including generation zero. -/
theorem ordinarySurvival_le (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ordinaryLaw p (ordinaryReachesHeight n) ≤
      ENNReal.ofReal (C / (1 + (n : ℝ))) := by
  obtain ⟨A, hA, htail⟩ := athreyaNeyHeightTail_proved p
  let C : ℝ := max 1 (2 * A.toReal)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hC, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst n
    exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hC)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  calc
    _ ≤ A / (n : ℝ≥0∞) := htail n (Nat.pos_of_ne_zero hn)
    _ = ENNReal.ofReal (A.toReal / (n : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hn₀, ENNReal.ofReal_toReal hA.ne, ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_div_iff₀ hn₀ (by positivity)).2
      calc
        A.toReal * (1 + (n : ℝ)) ≤ A.toReal * (2 * n) :=
          mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
        _ = (2 * A.toReal) * n := by ring
        _ ≤ C * n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn₀.le

namespace Ord

abbrev Sample (d : ℕ) := OffspringField × StepField d

/-- Independent ordinary offspring and edge directions. The starting site is a parameter of `position`. -/
def law (p : CriticalOffspring) (d : ℕ) [NeZero d] : Measure (Sample d) :=
  (ordinaryLaw p).prod (edgeStepLaw d)

instance instIsProbabilityMeasureLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (law p d) := by
  unfold law
  infer_instance

variable {d : ℕ}

/-- Number of particles at `y` in the ordinary tree started at `x`. -/
def visits (x y : Site d) (t : Sample d) : ℝ≥0∞ :=
  localTime (ordinaryTree t.1) (position x t.2) y

theorem measurable_visits (x y : Site d) : Measurable (visits x y) := by
  unfold visits localTime
  refine Measurable.tsum fun w ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_fst (measurableSet_mem_ordinaryTree w)).inter
    (measurableSet_eq_fun ((measurable_position x w).comp measurable_snd) measurable_const)

/-- Supremum of the displacements of the actual vertices from the root. -/
def radius (t : Sample d) : ℝ≥0∞ :=
  ⨆ w : List ℕ, if w ∈ ordinaryTree t.1 then
    ENNReal.ofReal (dist (position 0 t.2 w) 0) else 0

theorem measurable_radius : Measurable (radius (d := d)) := by
  unfold radius
  refine Measurable.iSup fun w ↦ Measurable.ite (measurable_fst (measurableSet_mem_ordinaryTree w))
    ?_ measurable_const
  exact (measurable_of_countable (fun x : Site d ↦ ENNReal.ofReal (dist x 0))).comp
    ((measurable_position 0 w).comp measurable_snd)

/-- Least integer radius containing the tree, with value zero for an unbounded tree. -/
def radiusNat (t : Sample d) : ℕ :=
  if h : ∃ n : ℕ, radius t ≤ (n : ℝ≥0∞) then Nat.find h else 0

theorem measurable_radiusNat : Measurable (radiusNat (d := d)) := by
  let B : Set (Sample d) := {t | ∃ n : ℕ, radius t ≤ (n : ℝ≥0∞)}
  have hm (n : ℕ) : MeasurableSet {t : Sample d | radius t ≤ (n : ℝ≥0∞)} :=
    measurableSet_le measurable_radius measurable_const
  have hB : MeasurableSet B := by
    change MeasurableSet {t : Sample d | ∃ n : ℕ, radius t ≤ (n : ℝ≥0∞)}
    rw [Set.ofPred_exists]
    exact .iUnion hm
  have hfind : Measurable (fun t : B ↦ Nat.find t.property) :=
    measurable_find (p := fun t : B ↦ fun n ↦ radius t.1 ≤ (n : ℝ≥0∞))
      (fun t ↦ t.property) (fun n ↦ measurable_subtype_coe (hm n))
  exact hfind.dite (g := fun _ ↦ 0) measurable_const hB

/-- On each finite genealogy the farthest vertex attains an integer lattice distance. -/
theorem radiusNat_spec_of_finite (t : Sample d) (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) :
    (radiusNat t : ℝ≥0∞) = radius t := by
  let R (w : List ℕ) := ENNReal.ofReal (dist (position 0 t.2 w) 0)
  obtain ⟨w, hw, hmax⟩ := ht.toFinset.exists_max_image R
    ⟨[], ht.mem_toFinset.mpr (root_mem_ordinaryTree t.1)⟩
  have hwTree : w ∈ ordinaryTree t.1 := ht.mem_toFinset.mp hw
  have hr : radius t = R w := by
    change (⨆ v, if v ∈ ordinaryTree t.1 then R v else 0) = R w
    apply le_antisymm
    · refine iSup_le fun v ↦ ?_
      split_ifs with hv
      · exact hmax v (ht.mem_toFinset.mpr hv)
      · exact bot_le
    · simpa only [ite_eq_left hwTree] using
        (le_iSup (fun v ↦ if v ∈ ordinaryTree t.1 then R v else 0) w)
  let x := position 0 t.2 w
  let n := Finset.univ.sup fun i : Fin d ↦ (x i).natAbs
  have hn : radius t = (n : ℝ≥0∞) := by
    rw [hr]
    change ENNReal.ofReal (dist x 0) = ((Finset.univ.sup fun i : Fin d ↦ (x i).natAbs : ℕ) : ℝ≥0∞)
    rw [← edist_dist, edist_pi_def, Finset.apply_sup_eq_sup_comp_of_linearOrder
      (fun k : ℕ ↦ (k : ℝ≥0∞)) Nat.mono_cast (by simp)]
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, edist_dist, Pi.zero_apply, Int.dist_eq', sub_zero,
      Int.abs_eq_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]
  have hb : ∃ k : ℕ, radius t ≤ (k : ℝ≥0∞) := ⟨n, hn.le⟩
  rw [radiusNat, dite_eq_left hb]
  exact le_antisymm ((Nat.mono_cast (Nat.find_min' hb hn.le)).trans hn.ge) (Nat.find_spec hb)

theorem radiusNat_spec [NeZero d] (p : CriticalOffspring) :
    ∀ᵐ t ∂law p d, (radiusNat t : ℝ≥0∞) = radius t := by
  have hfinite : ∀ᵐ t ∂law p d, (ordinaryTree t.1 : Set (List ℕ)).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  exact hfinite.mono fun t ht ↦ radiusNat_spec_of_finite t ht

end Ord
end BRW
