module

public import BRW.SimplifiedRouteLaw

@[expose] public section

/-! Pointwise geometry behind the displacement kernel of §6.1.
Each coordinate contributes a half-open interval of distinct positive
bond labels. Its two ends agree with the adjacent corners. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified Five

section Heights
variable [shiftPower : ShiftExponent]

theorem height_lipschitz (D : Observations 5) (x y : Site 5) :
    |(shiftHeight D x : ℝ) - shiftHeight D y| ≤ dist x y := by
  let k := ⌊dist x y⌋₊
  have hk : dist x y ≤ k := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have h := Nat.floor_mono (dist_le_pi_dist x y i)
    rw [Int.dist_eq',Int.abs_eq_natAbs,Int.cast_natCast,Nat.floor_natCast] at h
    rw [Int.dist_eq',Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast h
  have h₁ : (shiftHeight D x : ℝ) ≤ shiftHeight D y + (k : ℝ) := by
    exact_mod_cast height_le_add_dist D k hk
  have h₂ : (shiftHeight D y : ℝ) ≤ shiftHeight D x + (k : ℝ) := by
    exact_mod_cast height_le_add_dist D (x := y) (y := x) k (by rwa [dist_comm])
  exact (abs_le.mpr ⟨by linarith,by linarith⟩ : |(shiftHeight D x : ℝ) - shiftHeight D y| ≤
    (k : ℝ)).trans (Nat.floor_le dist_nonneg)

theorem height_comparable (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ j, Z j ∈ Set.Ico 0 1)
    {x y z : Site 5} {i : Fin 5} (hd : dist x y ≤ 1)
    (hu : routedCrossing (shiftedSite D Z x) (shiftedSite D Z y) z i ≠ 0) :
    shiftScale D x ≤ 3 * shiftScale D z ∧ shiftScale D z ≤ 3 * shiftScale D x := by
  have h := routedCrossing_near D hZ hd hu
  have hh := abs_le.mp (height_lipschitz D x z)
  unfold shiftScale
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (shiftHeight D z),
    Nat.cast_nonneg (α := ℝ) (shiftHeight D x)]

end Heights

section Axis
variable (u v : Site 5) (i : Fin 5)

def axis (k : ℤ) := Function.update (routeCorner u v i.val) i k

theorem axis_at (k : ℤ) : axis u v i k i = k := by simp [axis]

theorem axis_start : axis u v i (u i) = routeCorner u v i.val := by
  ext j
  by_cases h : j = i
  · subst j; simp [axis,routeCorner]
  · simp [axis,h]

theorem axis_finish : axis u v i (v i) = routeCorner u v (i.val+1) := by
  ext j
  by_cases h : j = i
  · subst j; simp [axis,routeCorner]
  · have he : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [axis,h,routeCorner,he]

theorem axis_step (k : ℤ) : axis u v i (k+1) = axis u v i k + unit i := by
  ext j
  by_cases h : j = i
  · subst j; simp [axis,unit]
  · simp [axis,h,unit,Pi.single_eq_of_ne h]

def axisBonds := (Ico (min (u i) (v i)) (max (u i) (v i))).image (axis u v i)

theorem axis_card :
    (axisBonds u v i).card = (max (u i) (v i) - min (u i) (v i)).toNat := by
  have hinj : Function.Injective (axis u v i) := fun a b h ↦ by
    simpa only [axis_at] using congrFun h i
  rw [axisBonds,card_image_of_injective _ hinj,Int.card_Ico]

theorem uses_axis (z : Site 5) :
    routedCrossing u v z i ≠ 0 ↔ z ∈ axisBonds u v i := by
  rw [axisBonds,mem_image]
  constructor
  · intro h
    refine ⟨z i,mem_Ico.mpr ?_,?_⟩
    · unfold routedCrossing at h
      split_ifs at h <;> first | exact (h rfl).elim | omega
    · unfold routedCrossing at h
      split at h
      · rename_i ha
        ext j
        rcases lt_trichotomy j i with hj|rfl|hj
        · simp [axis,routeCorner,hj.ne,show j.val < i.val from hj,ha.1 j hj]
        · simp [axis]
        · simp [axis,routeCorner,hj.ne',show ¬ j.val < i.val from hj.le.not_gt,ha.2 j hj]
      · exact (h rfl).elim
  · rintro ⟨k,hk,rfl⟩
    have hh : (∀ j < i, axis u v i k j = v j) ∧ (∀ j > i, axis u v i k j = u j) := by
      constructor
      · intro j hj
        simp [axis,routeCorner,hj.ne,show j.val < i.val from hj]
      · intro j hj
        simp [axis,routeCorner,hj.ne',show ¬ j.val < i.val from hj.le.not_gt]
    rw [routedCrossing,if_pos hh,axis_at]
    rw [mem_Ico] at hk
    split_ifs <;> first | norm_num | omega
    omega

end Axis

def routeLength (u v : Site 5) := ∑ i : Fin 5, (axisBonds u v i).card

theorem route_length [shiftPower : ShiftExponent] (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ j, Z j ∈ Set.Ico 0 1)
    (x : Site 5) (j : Fin 5) :
    routeLength (shiftedSite D Z x) (shiftedSite D Z (x+unit j)) ≤ 6 := by
  have hd : dist x (x+unit j) ≤ 1 := by
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    by_cases h : i = j
    · subst i; simp [Int.dist_eq',unit]
    · simp [unit,Pi.single_eq_of_ne h]
  calc
    _ ≤ ∑ i : Fin 5, (1 + if i = j then 1 else 0 : ℕ) := by
      apply sum_le_sum
      intro i _
      rw [axis_card]
      have h₁ := offset_le_add_one D hd (hZ i)
      have h₂ := offset_le_add_one D (x := x+unit j) (y := x) (by rwa [dist_comm]) (hZ i)
      by_cases h : i = j
      · subst i
        have hx : (x + unit j) j = x j + 1 := by simp [unit]
        simp only [shiftedSite,hx,ite_true,min_def,max_def]
        split_ifs <;> omega
      · have hx : (x + unit j) i = x i := by simp [unit,Pi.single_eq_of_ne h]
        simp only [shiftedSite,hx,ite_eq_right h,add_zero,min_def,max_def]
        split_ifs <;> omega
    _ = 6 := by simp [sum_add_distrib]

end BRW.Merged
