module

public import BRW.MergedStoppingLine
import all BRW.OrdinaryStopping
import all BRW.OrdinaryPoint

@[expose] public section

/-! The exact stopping rule on the radius-2r cube in the proof of
the hitting estimate. At an integral radius there is no overshoot. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Walk
open BRW.Ord
open private dist_le_of_lt_succ step_dist from BRW.OrdinaryStopping
open private green_on_outer_cube green_symm hit_upper from BRW.OrdinaryPoint

def reachesCube {d : ℕ} (z : Site d) (r : ℝ) :=
  {t : Sample d | ∃ v ∈ ordinaryTree t.1, dist (position z t.2 v) 0 ≤ r}

theorem measurable_cube {d : ℕ} (z : Site d) (r : ℝ) : MeasurableSet (reachesCube z r) := by
  simp only [reachesCube,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun w ↦ ?_
  exact (measurable_fst (measurableSet_mem_ordinaryTree w)).inter
    (measurableSet_le (((measurable_position z w).comp measurable_snd).dist measurable_const)
      measurable_const)

theorem integer_radius {d : ℕ} (z : Site d) (r : ℝ) :
    reachesCube z r ⊆ reachesCube z ⌊r⌋₊ := by
  rintro t ⟨v,hv,hh⟩
  exact ⟨v,hv,dist_le_of_lt_succ _ _ (hh.trans_lt (Nat.lt_floor_add_one _))⟩

theorem small_cube (p : CriticalOffspring) (z : Site 5) {r : ℝ} (hr : r < 1) :
    Ord.law p 5 (reachesCube z r) ≤ srwGreen 0 z := by
  rw [green_symm]
  refine le_trans (measure_mono ?_) (hit_upper p z 0)
  rintro t ⟨v,hv,hh⟩
  apply (localTime_pos_iff ..).mpr
  refine ⟨v,hv,dist_le_zero.mp ?_⟩
  simpa using dist_le_of_lt_succ (position z t.2 v) 0 (by simpa using hh.trans_lt hr)

theorem cube_first {d : ℕ} (z : Site d) (r : ℕ) (hz : 2*(r : ℝ) < dist z 0)
    (t : Sample d) (ht : t ∈ reachesCube z r) :
    ∃ k, ∃ w : Generation k, t ∈ entrance z (Metric.closedBall 0 (2*(r : ℝ))) w ∧
      dist (position z t.2 w.val) 0 = 2*(r : ℝ) ∧ ENNReal.ofReal r ≤ radius (subtree w.val t) := by
  obtain ⟨v,hv,hh⟩ := ht
  let D (i : ℕ) := dist (position z t.2 (v.take i)) 0
  have hend : D v.length ≤ 2*(r : ℝ) := by simpa [D] using
    (show dist (position z t.2 v) 0 ≤ 2*(r : ℝ) by linarith)
  have hex : ∃ i, D i ≤ 2*(r : ℝ) := ⟨_,hend⟩
  let k := Nat.find hex
  have hk : k ≤ v.length := Nat.find_min' hex hend
  have hfirst : D k ≤ 2*(r : ℝ) := Nat.find_spec hex
  have hprev (i : ℕ) (hi : i < k) : 2*(r : ℝ) < D i := lt_of_not_ge (Nat.find_min hex hi)
  have hdist : D k = 2*(r : ℝ) := by
    have hne : k ≠ 0 := by
      intro he
      rw [he] at hfirst
      simp only [D,List.take_zero,position_nil] at hfirst
      exact hz.not_ge hfirst
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hil : i < v.length := by omega
    have hone : dist (position z t.2 (v.take i)) (position z t.2 (v.take k)) ≤ 1 := by
      rw [hi,List.take_succ_eq_append_getElem hil,position_child]
      exact step_dist _ _
    have htri : D i ≤ 1 + D k :=
      (dist_triangle _ (position z t.2 (v.take k)) _).trans (add_le_add hone le_rfl)
    refine le_antisymm hfirst (le_of_not_gt fun hl ↦ (hprev i (by omega)).not_ge ?_)
    have hle := dist_le_of_lt_succ (position z t.2 (v.take i)) (2*r)
      (by push_cast; change D i < _; linarith only [hl,htri])
    simpa [D] using hle
  let w : Generation k := ⟨v.take k,by rw [List.length_take,Nat.min_eq_left hk]⟩
  have he : v.take k ++ v.drop k ∈ ordinaryTree t.1 := by simpa using hv
  refine ⟨k,w,⟨Descriptive.Tree.mem_of_append he,?_,?_⟩,hdist,?_⟩
  · rw [linePath_last]
    exact hfirst
  · intro i
    change ¬ dist (position z t.2 ((v.take k).take i)) 0 ≤ 2*(r : ℝ)
    rw [List.take_take,Nat.min_eq_left i.isLt.le]
    exact (hprev _ i.isLt).not_ge
  · let u := position z t.2 (v.take k)
    let a := position 0 (subtree (v.take k) t).2 (v.drop k)
    have hu : dist (u + a) 0 ≤ r := by
      unfold u a
      rw [← position_subtree,List.take_append_drop]
      exact hh
    have htri : D k ≤ dist a 0 + r := by
      refine (dist_triangle u (u+a) 0).trans (add_le_add ?_ hu)
      rw [dist_self_add_right,dist_zero_right]
    unfold radius
    refine le_iSup_of_le (v.drop k) ?_
    rw [ite_eq_left ((mem_subtree t _ _).mp he).2]
    exact ENNReal.ofReal_le_ofReal (show (r : ℝ) ≤ dist a 0 by linarith only [hdist,htri])

theorem stopped_cube :
    ∃ b : ℝ, 0 < b ∧ ∀ z : Site 5, ∀ r : ℝ, 1 ≤ r →
    law 5 {w | hit z (Metric.closedBall 0 (2*r)) w} * ENNReal.ofReal (b / r^3) ≤ srwGreen 0 z := by
  obtain ⟨b,hb,hg⟩ := green_on_outer_cube
  refine ⟨b,hb,fun z r hr ↦ ?_⟩
  rw [green_symm]
  apply hit_bound (by decide) z 0 _ (Metric.mem_closedBall_self (by linarith))
  simpa only [show 1+(r-1) = r by ring] using hg (r-1) (by linarith)

theorem integer_cube_bound (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Site 5) (r : ℕ), 0 < r → 2*(r : ℝ) < dist z 0 →
      Ord.law p 5 (reachesCube z r) ≤ ENNReal.ofReal (C*r) * srwGreen 0 z := by
  obtain ⟨a,ha,_,ht⟩ := survival_radius (d := 5) p
  obtain ⟨b,hb,hg⟩ := stopped_cube
  refine ⟨a/b,by positivity,fun z r hr hz ↦ ?_⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hB : MeasurableSet {t : Sample 5 | ENNReal.ofReal r ≤ radius t} :=
    measurableSet_le measurable_const measurable_radius
  have h := descendant_bound p z (Metric.closedBall 0 (2*(r : ℝ))) hB (measurable_cube z r)
    (fun t h ↦ by
      obtain ⟨k,w,hw,_,h'⟩ := cube_first z r hz t h
      exact ⟨k,w,hw,h'⟩)
  have hscale : a / (r : ℝ)^2 = b / (r : ℝ)^3 * (a/b*r) := by field_simp
  refine h.trans ((mul_le_mul_right (ht _ hr') _).trans ?_)
  rw [hscale,ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ (ENNReal.ofReal _)]
  exact mul_le_mul_right (hg z _ hr') _

end BRW.Merged.Walk
