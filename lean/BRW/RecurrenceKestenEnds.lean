module

public import BRW.Bush
public import BRW.RecurrenceColonyWeights
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

/-! Extinction for the actual unbounded offspring field and the finite root
sides of physical spine cuts. The mean-one argument counts infinite children. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical

namespace BRW.Recurrence

private def living : Set OffspringField := {c | (ordinaryTree c : Set (List ℕ)).Infinite}

private theorem measurable_mem_tree (w : List ℕ) :
    MeasurableSet {c : OffspringField | w ∈ ordinaryTree c} := by
  change MeasurableSet {c : OffspringField | ∀ i : Fin w.length, w[i] < c (w.take i)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply _)

private theorem measurable_living : MeasurableSet living := by
  have he : living = ⋂ F : Finset (List ℕ), ⋃ w : List ℕ, ⋃ (_ : w ∉ F),
      {c : OffspringField | w ∈ ordinaryTree c} := by
    ext c
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h F
      obtain ⟨w, hw, hn⟩ := Set.Infinite.exists_notMem_finset h F
      exact ⟨w, hn, hw⟩
    · intro h hf
      obtain ⟨w, hn, hw⟩ := h hf.toFinset
      exact hn (hf.mem_toFinset.mpr hw)
  rw [he]
  exact .iInter fun F => .iUnion fun w => .iUnion fun _ => measurable_mem_tree w

private theorem cons_mem_tree (c : OffspringField) (j : ℕ) (w : List ℕ) :
    j :: w ∈ ordinaryTree c ↔ j < c [] ∧ w ∈ ordinaryTree (fun t => c (j :: t)) := by
  induction w using List.reverseRecOn with
  | nil => simpa using child_mem_ordinaryTree c [] j
  | append_singleton w i ih =>
    change (j :: w) ++ [i] ∈ ordinaryTree c ↔ _
    rw [child_mem_ordinaryTree, child_mem_ordinaryTree, ih]
    tauto

private theorem live_child (c : OffspringField) (h : c ∈ living) :
    ∃ j < c [], (fun w => c (j :: w)) ∈ living := by
  by_contra! hn
  have hf (j : ℕ) (hj : j ∈ Finset.range (c [])) :
      (ordinaryTree (fun w => c (j :: w)) : Set (List ℕ)).Finite :=
    Set.not_infinite.mp (hn j (Finset.mem_range.mp hj))
  let U := ⋃ j ∈ Finset.range (c []), List.cons j '' (ordinaryTree (fun w => c (j :: w)) : Set (List ℕ))
  have hu : U.Finite := (Finset.range (c [])).finite_toSet.biUnion fun j hj =>
    (hf j hj).image (List.cons j)
  apply h ((hu.insert []).subset ?_)
  intro w hw
  cases w with
  | nil => exact Or.inl rfl
  | cons j t =>
    obtain ⟨hj, ht⟩ := (cons_mem_tree c j t).mp hw
    exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨t, ht, rfl⟩)

private abbrev Forest := ℕ → OffspringField
private def forestLaw (p : CriticalOffspring) : Measure Forest :=
  BranchingProcess.fieldMeasure (ordinaryLaw p)
private instance (p : CriticalOffspring) : IsProbabilityMeasure (forestLaw p) :=
  inferInstanceAs (IsProbabilityMeasure (BranchingProcess.fieldMeasure (ordinaryLaw p)))

private def splitAddress : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | j :: w => (j+1, w)

private def assemble (X : Forest) (w : List ℕ) := X (splitAddress w).1 (splitAddress w).2

private theorem assemble_preserving (p : CriticalOffspring) :
    MeasurePreserving assemble (forestLaw p) (ordinaryLaw p) := by
  let M : Measure (ℕ × List ℕ → ℕ) := BranchingProcess.fieldMeasure p.μ.toMeasure
  let e := MeasurableEquiv.curry ℕ (List ℕ) ℕ
  have hc : MeasurePreserving e M (forestLaw p) :=
    ⟨e.measurable, Measure.infinitePi_map_curry (fun _ _ => p.μ.toMeasure)⟩
  have ha : Function.Injective splitAddress := by
    intro a b h
    cases a <;> cases b <;> simp_all [splitAddress]
  have hr : MeasurePreserving (fun F : ℕ × List ℕ → ℕ => fun w => F (splitAddress w))
      M (ordinaryLaw p) :=
    ⟨Measurable.of_eval (fun w => measurable_pi_apply _), Measure.map_infinitePi_infinitePi_of_inj ha⟩
  exact hr.comp (hc.symm e)

private def childrenEvent (j : ℕ) : Set Forest :=
  {X | j < X 0 [] ∧ X (j+1) ∈ living}

private theorem measurable_eval_living (j : ℕ) : MeasurableSet {X : Forest | X j ∈ living} :=
  (show Measurable (fun X : Forest => X j) from measurable_pi_apply j) measurable_living

private theorem measurable_childrenEvent (j : ℕ) : MeasurableSet (childrenEvent j) := by
  have h : MeasurableSet {X : Forest | j < X 0 []} :=
    measurableSet_lt measurable_const ((measurable_pi_apply []).comp (measurable_pi_apply 0))
  exact h.inter (measurable_eval_living _)

private theorem child_mass (p : CriticalOffspring) (j : ℕ) :
    forestLaw p (childrenEvent j) = ordinaryLaw p {c | j < c []} * ordinaryLaw p living := by
  let A := {c : OffspringField | j < c []}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_pi_apply [])
  have hi := (BranchingProcess.coord_iIndepFun (ι := ℕ) (ordinaryLaw p)).indepFun
    (i := 0) (j := j+1) (Nat.zero_ne_add_one j)
  rw [show childrenEvent j = (BranchingProcess.coord 0 ⁻¹' A ∩ BranchingProcess.coord (j+1) ⁻¹' living)
    from rfl]
  exact (hi.measure_inter_preimage_eq_mul A living hA measurable_living).trans
    (by rw [BranchingProcess.coord_law _ _ hA, BranchingProcess.coord_law _ _ measurable_living])

private theorem tail_sum (p : CriticalOffspring) : (∑' j : ℕ, ordinaryLaw p {c | j < c []}) = 1 := by
  have hm (j : ℕ) : MeasurableSet {c : OffspringField | j < c []} :=
    measurableSet_lt measurable_const (measurable_pi_apply [])
  have hsum (c : OffspringField) :
      (∑' j : ℕ, ({b : OffspringField | j < b []}).indicator (1 : OffspringField → ℝ≥0∞) c) = c [] := by
    rw [tsum_eq_sum (s := Finset.range (c [])) (fun j hj => by
      simp [Set.indicator, Finset.mem_range.not.mp hj])]
    calc
      _ = ∑ _j ∈ Finset.range (c []), (1 : ℝ≥0∞) := Finset.sum_congr rfl fun j hj => by
        simp [Set.indicator, Finset.mem_range.mp hj]
      _ = _ := by simp
  have hr : MeasurePreserving (fun c : OffspringField => c []) (ordinaryLaw p) p.μ.toMeasure :=
    ⟨measurable_pi_apply _, ordinaryLaw_coord _ _⟩
  calc
    _ = ∫⁻ c, (∑' j : ℕ, ({b : OffspringField | j < b []}).indicator (1 : OffspringField → ℝ≥0∞) c)
        ∂ordinaryLaw p := by
      rw [lintegral_tsum (fun j => (measurable_one.indicator (hm j)).aemeasurable)]
      simp_rw [lintegral_indicator_one (hm _)]
    _ = ∫⁻ c, (c [] : ℝ≥0∞) ∂ordinaryLaw p := lintegral_congr hsum
    _ = ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂p.μ.toMeasure :=
      hr.lintegral_comp (measurable_of_countable _)
    _ = 1 := by
      rw [lintegral_countable']
      simpa only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)] using p.critical

private def good (k : ℕ) : Set Forest := {X | X 0 [] = k ∧ X 1 ∈ living ∧ X 2 ∈ living}

private theorem measurable_good (k : ℕ) : MeasurableSet (good k) :=
  (measurableSet_eq_fun ((measurable_pi_apply []).comp (measurable_pi_apply 0)) measurable_const).inter
    ((measurable_eval_living 1).inter (measurable_eval_living 2))

private theorem good_mass (p : CriticalOffspring) (k : ℕ) :
    forestLaw p (good k) = p.μ k * (ordinaryLaw p living)^2 := by
  let A := {c : OffspringField | c [] = k}
  let t (i : ℕ) := if i = 0 then A else living
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hgood : good k = Set.pi (↑({0,1,2} : Finset ℕ)) t := by
    ext X
    simp [good, t, A]
  rw [hgood, forestLaw, BranchingProcess.fieldMeasure, Measure.infinitePi_pi]
  · have ha : ordinaryLaw p A = p.μ k := (BranchingProcess.coord_law p.μ.toMeasure []
      (measurableSet_singleton k)).trans (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _))
    simp [t, ha, pow_two]
  · intro i _
    by_cases hi : i = 0 <;> simp [t, hi, hA, measurable_living]

private theorem living_mass_zero (p : CriticalOffspring) : ordinaryLaw p living = 0 := by
  let S := assemble ⁻¹' living
  have hS : MeasurableSet S := (assemble_preserving p).measurable measurable_living
  let I (A : Set Forest) := A.indicator (1 : Forest → ℝ≥0∞)
  obtain ⟨k, hk, hmass⟩ := Colonies.exists_bud_offspring_count p
  have hineq (X : Forest) : I S X + I (good k) X ≤ ∑' j, I (childrenEvent j) X := by
    by_cases hg : X ∈ good k
    · obtain ⟨hdeg, h₁, h₂⟩ := (show X 0 [] = k ∧ X 1 ∈ living ∧ X 2 ∈ living from hg)
      have h₀ : X ∈ childrenEvent 0 := ⟨by omega, h₁⟩
      have h₁' : X ∈ childrenEvent 1 := ⟨by omega, h₂⟩
      calc
        _ ≤ 1 + 1 := add_le_add (by by_cases h : X ∈ S <;> simp [I, h])
            (by simp [I, hg])
        _ = ∑ j ∈ ({0,1} : Finset ℕ), I (childrenEvent j) X := by simp [I, h₀, h₁']
        _ ≤ _ := ENNReal.sum_le_tsum _
    · by_cases hs : X ∈ S
      · obtain ⟨j, hj, hb⟩ := live_child (assemble X) hs
        have h : X ∈ childrenEvent j := ⟨hj, hb⟩
        simpa [I, hg, hs, h] using ENNReal.le_tsum (f := fun j => I (childrenEvent j) X) j
      · simp [I, hg, hs]
  have hh := lintegral_mono (μ := forestLaw p) hineq
  change (∫⁻ X, I S X + I (good k) X ∂forestLaw p) ≤ _ at hh
  rw [lintegral_add_left (measurable_one.indicator hS),
      lintegral_tsum (fun j => (measurable_one.indicator (measurable_childrenEvent j)).aemeasurable)] at hh
  simp only [I, lintegral_indicator_one hS, lintegral_indicator_one (measurable_good _),
    lintegral_indicator_one (measurable_childrenEvent _), child_mass, ENNReal.tsum_mul_right,
    tail_sum, one_mul] at hh
  rw [show forestLaw p S = ordinaryLaw p living from
    (assemble_preserving p).measure_preimage measurable_living.nullMeasurableSet] at hh
  by_contra h
  have hpos : 0 < forestLaw p (good k) := by
    rw [good_mass]
    exact ENNReal.mul_pos_iff.mpr ⟨hmass, pos_iff_ne_zero.mpr (pow_ne_zero _ h)⟩
  have hlt := ENNReal.add_lt_add_left (measure_ne_top (ordinaryLaw p) living) hpos
  exact (not_lt_of_ge hh) (by simpa using hlt)

/-- Critical nonconstant offspring with unbounded support allowed gives a finite
ordinary genealogical tree almost surely. -/
theorem ordinaryTree_finite_ae (p : CriticalOffspring) :
    ∀ᵐ c ∂ordinaryLaw p, (ordinaryTree c : Set (List ℕ)).Finite := by
  rw [ae_iff]
  exact living_mass_zero p

private theorem finite_shifted_trees (p : CriticalOffspring) :
    ∀ᵐ c ∂ordinaryLaw p, ∀ u : List ℕ,
      (ordinaryTree (fun w => c (u ++ w)) : Set (List ℕ)).Finite := by
  rw [ae_all_iff]
  intro u
  have hm : MeasurePreserving (fun c : OffspringField => fun w => c (u ++ w))
      (ordinaryLaw p) (ordinaryLaw p) :=
    ⟨Measurable.of_eval (fun w => measurable_pi_apply _),
      Measure.map_infinitePi_infinitePi_of_inj (fun a b h => List.append_cancel_left h)⟩
  exact hm.quasiMeasurePreserving.ae (ordinaryTree_finite_ae p)

/-- Each bush on the Kesten spine is almost surely finite, simultaneously in
the spine depth. -/
theorem kesten_bushes_finite_ae (p : CriticalOffspring) :
    ∀ᵐ g ∂kestenLaw p, ∀ n, (bush g n).Finite := by
  have hf : ∀ᵐ g ∂kestenLaw p, ∀ u : List ℕ,
      (ordinaryTree (fun w => g.2 (u ++ w)) : Set (List ℕ)).Finite :=
    Measure.quasiMeasurePreserving_snd.ae (finite_shifted_trees p)
  filter_upwards [hf] with g h
  intro n
  let B (j : ℕ) := (fun t : List ℕ => spine g n ++ j :: t) ''
    (ordinaryTree (fun t => g.2 (spine g n ++ j :: t)) : Set (List ℕ))
  have hB (j : ℕ) : (B j).Finite :=
    (show (ordinaryTree (fun t => g.2 (spine g n ++ j :: t)) : Set (List ℕ)).Finite by
      simpa [List.append_assoc] using h (spine g n ++ [j])).image _
  apply (((Finset.range (g.1 n).1).finite_toSet.biUnion (fun j _ => hB j)).insert (spine g n)).subset
  intro w hw
  obtain ⟨t, rfl⟩ := hw.2.1
  cases t with
  | nil => exact Or.inl (by simp)
  | cons j t =>
    have he : (spine g n ++ [j]) ++ t ∈ kestenTree g := by simpa [List.append_assoc] using hw.1
    have hpar := Descriptive.Tree.mem_of_append he
    have hj : j < (g.1 n).1 := by
      simpa [kestenDegree] using ((child_mem_ordinaryTree _ _ _).mp hpar).2
    have hm : j ≠ (g.1 n).2.val := by
      rintro rfl
      apply hw.2.2
      exact ⟨t, by simp [spine, List.append_assoc]⟩
    exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hj)
      ⟨t, (side_child_ordinaryTree g n j hj hm t).mp hw.1, rfl⟩)

/-- The finite root side of every physical spine bond, under the spatial BRW
law. The opposite side is the subtree rooted at the continuing child. -/
theorem spatial_spine_root_sides_finite_ae (p : CriticalOffspring) (d : ℕ) [NeZero d] :
    ∀ᵐ ω ∂spatialLaw p d, ∀ n : ℕ,
      {w : List ℕ | w ∈ kestenTree ω.1 ∧ ¬ (spine ω.1 (n+1) <+: w)}.Finite := by
  have hb : ∀ᵐ ω ∂spatialLaw p d, ∀ n, (bush ω.1 n).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (kesten_bushes_finite_ae p)
  filter_upwards [hb] with ω h
  intro n
  apply ((Finset.range (n+1)).finite_toSet.biUnion (fun i _ => h i)).subset
  intro w hw
  obtain ⟨i, hi, _⟩ := existsUnique_bush ω.1 hw.1
  have hlt : i < n+1 := lt_of_not_ge fun hge =>
    hw.2 ((spine_prefix ω.1 hge).trans hi.2.1)
  exact Set.mem_biUnion (Finset.mem_range.mpr hlt) hi

end BRW.Recurrence
