module

public import BRW.SimplifiedShiftKernel
import all BRW.ProofShellEstimate

@[expose] public section

/-! Signed and unsigned route probabilities under the same displacement vector,
including the six-edge row estimate of §5.3. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five
open private bondEnds_forward bondEnds_dist_le_one from BRW.ProofShellEstimate

/-- The common-vector route on an input in its canonical orientation. -/
def routeValue (D : Observations 5) (Z : Fin 5 → ℝ) (b : Bond) (z : Site 5) (i : Fin 5) :=
  routedCrossing (shiftedSite D Z (bondEnds b).1) (shiftedSite D Z (bondEnds b).2) z i

/-- A canonical routed crossing is jointly measurable in the observation and shift. -/
theorem measurable_routeValue (b : Bond) (z : Site 5) (i : Fin 5) :
    Measurable (fun q : Observations 5 × (Fin 5 → ℝ) ↦ routeValue q.1 q.2 b z i) := by
  have hm (x : Site 5) : Measurable (fun q : Observations 5 × (Fin 5 → ℝ) ↦ shiftedSite q.1 q.2 x) := by
    apply measurable_pi_iff.mpr
    intro j
    have hh : Measurable (fun q : Observations 5 × (Fin 5 → ℝ) ↦ (shiftHeight q.1 x : ℝ)) :=
      (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp ((measurable_shiftHeight x).comp measurable_fst)
    exact measurable_const.add ((hh.mul ((measurable_pi_apply j).comp measurable_snd)).div_const 4 |>.floor)
  exact (measurable_of_countable (fun q : Site 5 × Site 5 ↦ routedCrossing q.1 q.2 z i)).comp ((hm _).prodMk (hm _))

/-- A coordinate route uses a given positive output bond at most once. -/
theorem norm_routeValue_le (D : Observations 5) (Z : Fin 5 → ℝ) (b : Bond) (z : Site 5) (i : Fin 5) :
    ‖routeValue D Z b z i‖ ≤ 1 := by unfold routeValue routedCrossing; split_ifs <;> simp

/-- The signed crossing on each bond is integrable with respect to the common shift. -/
theorem integrable_routeValue (D : Observations 5) (b : Bond) (z : Site 5) (i : Fin 5) :
    Integrable (fun Z ↦ routeValue D Z b z i) shiftLaw :=
  (integrable_const (μ := shiftLaw) (1:ℝ)).mono' ((measurable_routeValue b z i).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun Z ↦ norm_routeValue_le D Z b z i)

/-- The mean signed crossing is measurable in the observed network. -/
theorem measurable_meanRoutedCrossing (b : Bond) (z : Site 5) (i : Fin 5) :
    Measurable (fun D ↦ meanRoutedCrossing D b z i) :=
  (measurable_routeValue b z i).stronglyMeasurable.integral_prod_right'.measurable

/-- The routed signed coefficient is uniformly bounded by one. -/
theorem norm_meanRoutedCrossing_le (D : Observations 5) (b : Bond) (z : Site 5) (i : Fin 5) :
    ‖meanRoutedCrossing D b z i‖ ≤ 1 := by
  simpa [meanRoutedCrossing,routeValue,Measure.real] using norm_integral_le_of_norm_le_const
    (ae_of_all shiftLaw (fun Z ↦ norm_routeValue_le D Z b z i))

/-- T(f,b') is the mean absolute crossing, retaining the orientation in the signed mean. -/
theorem routeUse_eq_lintegral (D : Observations 5) (b : Bond) (z : Site 5) (i : Fin 5) :
    routeUse D b z i = ∫⁻ Z, ‖routeValue D Z b z i‖ₑ ∂shiftLaw := by
  let A := {Z | routeValue D Z b z i ≠ 0}
  have hm : MeasurableSet A := (measurableSet_eq_fun ((measurable_routeValue b z i).comp measurable_prodMk_left) measurable_const).compl
  change shiftLaw A = _
  rw [← lintegral_indicator_one hm]
  apply lintegral_congr
  intro Z
  by_cases h : routeValue D Z b z i = 0
  · simp [Set.indicator_of_notMem (show Z ∉ A from fun hn ↦ hn h),h]
  · rw [Set.indicator_of_mem (show Z ∈ A from h)]
    unfold routeValue routedCrossing at h ⊢
    split_ifs at h ⊢ <;> simp_all

/-- The absolute mean signed crossing is bounded by the probability of using the bond. -/
theorem meanRoutedCrossing_le_use (D : Observations 5) (b : Bond) (z : Site 5) (i : Fin 5) :
    ‖meanRoutedCrossing D b z i‖ₑ ≤ routeUse D b z i :=
  (enorm_integral_le_lintegral_enorm _).trans_eq (routeUse_eq_lintegral D b z i).symm

/-- The range of a coordinate segment contains at most its integer length many output bonds. -/
theorem routedCrossing_coord_sum (u v : Site 5) (i : Fin 5) :
    (∑' z, ‖routedCrossing u v z i‖ₑ) ≤ ((max (u i) (v i) - min (u i) (v i)).toNat : ℝ≥0∞) := by
  let I := Ico (min (u i) (v i)) (max (u i) (v i))
  let U := I.image (fun k ↦ Function.update (routeCorner u v i.val) i k)
  have hs (z : Site 5) (hn : routedCrossing u v z i ≠ 0) : z ∈ U := by
    unfold routedCrossing at hn
    split at hn
    next h =>
      have hk : z i ∈ I := by
        apply mem_Ico.mpr
        split at hn
        next h₁ => exact ⟨(min_le_left _ _).trans h₁.1,h₁.2.trans_le (le_max_right _ _)⟩
        next => split at hn
                next h₂ => exact ⟨(min_le_right _ _).trans h₂.1,h₂.2.trans_le (le_max_left _ _)⟩
                next => exact (hn rfl).elim
      apply mem_image.mpr
      refine ⟨z i,hk,funext fun j ↦ ?_⟩
      rcases lt_trichotomy j i with hj | rfl | hj
      · simp [Function.update_of_ne hj.ne,routeCorner,show j.val < i.val from hj,h.1 j hj]
      · simp
      · simp [Function.update_of_ne hj.ne',routeCorner,show ¬ j.val < i.val from hj.le.not_gt,h.2 j hj]
    next => exact (hn rfl).elim
  rw [tsum_eq_sum (s := U) (fun z hz ↦ by rw [not_ne_iff.mp (fun h ↦ hz (hs z h)),enorm_zero])]
  calc
    _ ≤ ∑ _z ∈ U, (1 : ℝ≥0∞) := sum_le_sum fun z _ ↦ by unfold routedCrossing; split_ifs <;> simp
    _ = U.card := by simp
    _ ≤ (I.card : ℝ≥0∞) := by exact_mod_cast card_image_le (f := fun k ↦ Function.update (routeCorner u v i.val) i k) (s := I)
    _ = _ := by simp [I,Int.card_Ico]

/-- The row sum of the shared-vector transition kernel is at most six for
every nearest-neighbour input on the five-dimensional lattice. -/
theorem routeUse_row (D : Observations 5) (b : Bond) (hb : (lattice 5).Adj (bondEnds b).1 (bondEnds b).2) :
    (∑ i : Fin 5, ∑' z, routeUse D b z i) ≤ 6 := by
  let x := (bondEnds b).1
  let y := (bondEnds b).2
  obtain ⟨j,hj⟩ : ∃ j, y=x+unit j := bondEnds_forward hb
  have hd := bondEnds_dist_le_one hb
  have row (Z : Fin 5 → ℝ) (hZ : ∀ k, Z k ∈ Set.Ico 0 1) (i : Fin 5) :
      (∑' z, ‖routeValue D Z b z i‖ₑ) ≤ 1 + (if i=j then 1 else 0) := by
    apply (routedCrossing_coord_sum _ _ _).trans
    have hab := offset_le_add_one D hd (hZ i)
    have hba := offset_le_add_one D (x := y) (y := x) (dist_comm x y ▸ hd : dist y x ≤ 1) (hZ i)
    change ⌊(shiftHeight D x : ℝ)*Z i/4⌋ ≤ ⌊(shiftHeight D y : ℝ)*Z i/4⌋+1 at hab
    change (((max (shiftedSite D Z x i) (shiftedSite D Z y i) - min (shiftedSite D Z x i) (shiftedSite D Z y i)).toNat : ℕ) : ℝ≥0∞) ≤ _
    by_cases he : i=j
    · subst i
      have hcoord : y j = x j + 1 := by rw [hj]; simp [unit]
      norm_num only [ite_true,one_add_one_eq_two]
      exact_mod_cast (show (max (shiftedSite D Z x j) (shiftedSite D Z y j) - min (shiftedSite D Z x j) (shiftedSite D Z y j)).toNat ≤ 2 by
        unfold shiftedSite; omega)
    · have hcoord : y i = x i := by rw [hj]; simp [unit,Pi.single_eq_of_ne he]
      simp only [he,ite_false,add_zero]
      exact_mod_cast (show (max (shiftedSite D Z x i) (shiftedSite D Z y i) - min (shiftedSite D Z x i) (shiftedSite D Z y i)).toNat ≤ 1 by
        unfold shiftedSite; omega)
  have hrow (i : Fin 5) : (∑' z, routeUse D b z i) ≤ 1 + (if i=j then 1 else 0) := by
    simp_rw [routeUse_eq_lintegral]
    rw [← lintegral_tsum (f := fun z Z ↦ ‖routeValue D Z b z i‖ₑ)
      (fun z ↦ ((measurable_routeValue b z i).comp measurable_prodMk_left).enorm.aemeasurable)]
    exact (lintegral_mono_ae (shiftLaw_mem_cube.mono fun Z hZ ↦ row Z hZ i)).trans_eq (by simp)
  convert (sum_le_sum (s := (univ : Finset (Fin 5))) fun i _ ↦ hrow i) using 1
  norm_num [sum_add_distrib]

end BRW.Simplified
