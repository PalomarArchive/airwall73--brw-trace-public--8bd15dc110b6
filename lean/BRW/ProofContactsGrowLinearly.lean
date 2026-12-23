module

public import BRW.RecurrenceContacts
public import BRW.RecurrenceColonyWeights
public import BRW.Bush
public import BRW.Generation
public import BRW.PositionLaw
public import BRW.OccupationHeat
public import LatticeProb.Walk.SimpleRandomWalkKernels.SRWSup

@[expose] public section

/-! Lemma 5.9 of `critical_brw.tex`. The count is truncated only on the root
side. Its expectation uses ordinary generation means, independence of distinct
bushes, and the heat kernel along the path connecting the two particles. -/

noncomputable section

open MeasureTheory ProbabilityTheory LatticeProb
open scoped ENNReal BigOperators Classical

namespace BRW
open Recurrence

private abbrev MarkField := ℕ → MarkedFamily

private abbrev SideSlot (m : MarkedFamily) := {j : Fin m.1 // j.val ≠ m.2.val}

private theorem sideSlot_card (m : MarkedFamily) : Fintype.card (SideSlot m) = m.1 - 1 := by
  classical
  simp [SideSlot, Fintype.card_subtype_compl, Fin.val_inj]

private theorem readField_preserving {I J A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (a : I → J) (ha : Function.Injective a) :
    MeasurePreserving (fun X : J → A ↦ fun i ↦ X (a i))
      (BranchingProcess.fieldMeasure μ) (BranchingProcess.fieldMeasure μ) :=
  ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _, Measure.map_infinitePi_infinitePi_of_inj ha⟩

private theorem lintegral_coord {I A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (i : I) (f : A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X : I → A, f (X i) ∂BranchingProcess.fieldMeasure μ) = ∫⁻ x, f x ∂μ :=
  (⟨measurable_pi_apply i, BranchingProcess.map_coord μ i⟩ :
    MeasurePreserving (BranchingProcess.coord i) (BranchingProcess.fieldMeasure μ) μ).lintegral_comp hf

private theorem lintegral_two_coords {I A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {i j : I} (hij : i ≠ j)
    {f g : A → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ X : I → A, f (X i) * g (X j) ∂BranchingProcess.fieldMeasure μ) =
      (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) := by
  have hind := ((BranchingProcess.coord_iIndepFun (ι := I) μ).indepFun hij).comp hf hg
  calc
    _ = (∫⁻ X : I → A, f (X i) ∂BranchingProcess.fieldMeasure μ) *
        (∫⁻ X : I → A, g (X j) ∂BranchingProcess.fieldMeasure μ) :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hf.comp (measurable_pi_apply i)) (hg.comp (measurable_pi_apply j)) hind
    _ = _ := by rw [lintegral_coord μ i f hf, lintegral_coord μ j g hg]

theorem measurableSet_mem_ordinaryTree (w : List ℕ) :
    MeasurableSet {c : OffspringField | w ∈ ordinaryTree c} := by
  change MeasurableSet {c : OffspringField | ∀ i : Fin w.length, w[i] < c (w.take i)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply _)

private theorem cons_mem_ordinary (c : OffspringField) (j : ℕ) (w : List ℕ) :
    j :: w ∈ ordinaryTree c ↔ j < c [] ∧ w ∈ ordinaryTree (fun t ↦ c (j :: t)) := by
  induction w using List.reverseRecOn with
  | nil => simpa [and_comm] using child_mem_ordinaryTree c [] j
  | append_singleton w k ih =>
    change (j :: w) ++ [k] ∈ ordinaryTree c ↔ _
    rw [child_mem_ordinaryTree, child_mem_ordinaryTree, ih]
    tauto

private abbrev OrdinaryForest := ℕ → OffspringField

private def assembleOrdinary (X : OrdinaryForest) : OffspringField
  | [] => X 0 []
  | j :: w => X (j+1) w

private theorem assembleOrdinary_preserving (p : CriticalOffspring) :
    MeasurePreserving assembleOrdinary (BranchingProcess.fieldMeasure (ordinaryLaw p)) (ordinaryLaw p) := by
  let a : List ℕ → ℕ × List ℕ
    | [] => (0, [])
    | j :: w => (j+1, w)
  have ha : Function.Injective a := by
    intro v w h
    cases v <;> cases w <;> simp_all [a]
  let e := MeasurableEquiv.curry ℕ (List ℕ) ℕ
  have he : MeasurePreserving e (BranchingProcess.fieldMeasure p.μ.toMeasure)
      (BranchingProcess.fieldMeasure (ordinaryLaw p)) :=
    ⟨e.measurable, Measure.infinitePi_map_curry (fun _ _ ↦ p.μ.toMeasure)⟩
  change MeasurePreserving assembleOrdinary _ (BranchingProcess.fieldMeasure p.μ.toMeasure)
  convert (readField_preserving p.μ.toMeasure a ha).comp (he.symm e) using 1
  funext X w
  cases w <;> rfl

private def degreeIndicator (j : ℕ) (c : OffspringField) : ℝ≥0∞ :=
  if j < c [] then 1 else 0

private theorem measurable_degreeIndicator (j : ℕ) : Measurable (degreeIndicator j) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply []))
    measurable_const measurable_const

private theorem lintegral_sum_degreeIndicators (p : CriticalOffspring) :
    (∑' j, ∫⁻ c, degreeIndicator j c ∂ordinaryLaw p) = 1 := by
  have hsum (c : OffspringField) : (∑' j, degreeIndicator j c) = (c [] : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range (c []))
      (fun j hj ↦ by simp [degreeIndicator, Finset.mem_range.not.mp hj])]
    calc
      _ = ∑ _j ∈ Finset.range (c []), (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [degreeIndicator, Finset.mem_range.mp hj]
      _ = _ := by simp
  rw [← lintegral_tsum (fun j ↦ (measurable_degreeIndicator j).aemeasurable)]
  simp_rw [hsum]
  change (∫⁻ c, ((c : List ℕ → ℕ) [] : ℝ≥0∞) ∂BranchingProcess.fieldMeasure p.μ.toMeasure) = _
  rw [lintegral_coord _ [] _ (measurable_of_countable _), lintegral_countable']
  simpa only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)] using p.critical

private def ordinarySize (h : ℕ) (c : OffspringField) : ℝ≥0∞ :=
  ∑' w : Generation h, if w.val ∈ ordinaryTree c then 1 else 0

private theorem measurable_ordinarySize (h : ℕ) : Measurable (ordinarySize h) :=
  Measurable.tsum fun w ↦ Measurable.ite (measurableSet_mem_ordinaryTree w.val) measurable_const measurable_const

private def consGeneration (h : ℕ) : ℕ × Generation h ≃ Generation (h+1) :=
  Equiv.ofBijective (fun ⟨j, w⟩ ↦ ⟨j :: w.val, by simp [w.property]⟩) (by
    constructor
    · rintro ⟨j, v⟩ ⟨k, w⟩ he
      have eq := congrArg Subtype.val he
      obtain ⟨rfl, ht⟩ := List.cons.inj eq
      cases Subtype.ext ht
      rfl
    · rintro ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | cons j w => exact ⟨(j, ⟨w, by simpa using hw⟩), rfl⟩)

private theorem ordinarySize_assemble_succ (h : ℕ) (X : OrdinaryForest) :
    ordinarySize (h+1) (assembleOrdinary X) =
      ∑' j, degreeIndicator j (X 0) * ordinarySize h (X (j+1)) := by
  unfold ordinarySize
  rw [← (consGeneration h).tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro j
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  change (if j :: w.val ∈ ordinaryTree (assembleOrdinary X) then (1 : ℝ≥0∞) else 0) = _
  rw [cons_mem_ordinary]
  by_cases hj : j < X 0 [] <;> simp [assembleOrdinary, degreeIndicator, hj]

private theorem ordinarySize_mean (p : CriticalOffspring) (h : ℕ) :
    (∫⁻ c, ordinarySize h c ∂ordinaryLaw p) = 1 := by
  induction h with
  | zero =>
    have hs (c : OffspringField) : ordinarySize 0 c = 1 := by
      rw [ordinarySize, tsum_eq_single (⟨[], rfl⟩ : Generation 0)]
      · simp
      · rintro ⟨w, hw⟩ hn
        exact (hn (Subtype.ext (List.length_eq_zero_iff.mp hw))).elim
    simp_rw [hs]
    simp
  | succ h ih =>
    rw [← (assembleOrdinary_preserving p).lintegral_comp (measurable_ordinarySize (h+1))]
    simp_rw [ordinarySize_assemble_succ]
    have hm (j : ℕ) : Measurable (fun X : OrdinaryForest ↦
        degreeIndicator j (X 0) * ordinarySize h (X (j+1))) :=
      ((measurable_degreeIndicator j).comp (measurable_pi_apply 0)).mul
        ((measurable_ordinarySize h).comp (measurable_pi_apply (j+1)))
    rw [lintegral_tsum (fun j ↦ (hm j).aemeasurable)]
    simp_rw [lintegral_two_coords (ordinaryLaw p) (Nat.zero_ne_add_one _)
      (measurable_degreeIndicator _) (measurable_ordinarySize h), ih, mul_one]
    exact lintegral_sum_degreeIndicators p

/-- Criticality gives mean one for the number of ordinary particles at each depth. -/
theorem ordinaryGenerationMean (p : CriticalOffspring) (n : ℕ) :
    (∫⁻ c, ∑' w : Generation n, if w.val ∈ ordinaryTree c then (1 : ℝ≥0∞)
      else 0 ∂ordinaryLaw p) = 1 :=
  ordinarySize_mean p n

private theorem measurableSet_spine_prefix (n : ℕ) (w : List ℕ) :
    MeasurableSet {g : KestenSample | spine g n <+: w} := by
  convert measurableSet_eq_spine (w.take n) n using 1
  ext g
  change spine g n <+: w ↔ w.take n = spine g n
  rw [List.prefix_iff_eq_take, length_spine, eq_comm]

private theorem measurableSet_bush (i : ℕ) (w : List ℕ) :
    MeasurableSet {g : KestenSample | w ∈ bush g i} :=
  (measurableSet_mem_kestenTree w).inter
    ((measurableSet_spine_prefix i w).inter (measurableSet_spine_prefix (i+1) w).compl)

def bushSize (i h : ℕ) (g : KestenSample) : ℝ≥0∞ :=
  ∑' w : Generation (i+h), if w.val ∈ bush g i then 1 else 0

private theorem measurable_bushSize (i h : ℕ) : Measurable (bushSize i h) :=
  Measurable.tsum fun w ↦ Measurable.ite (measurableSet_bush i w.val) measurable_const measurable_const

private theorem bushSize_zero (g : KestenSample) (i : ℕ) : bushSize i 0 g = 1 := by
  rw [bushSize, tsum_eq_single (⟨spine g i, by simp⟩ : Generation (i+0))]
  · simp
  · intro w hw
    apply ite_eq_right
    intro hb
    apply hw
    exact Subtype.ext (hb.2.1.eq_of_length_le (by simp [w.property])).symm

private theorem mem_bush_cons (g : KestenSample) (i j : ℕ) (w : List ℕ) :
    spine g i ++ j :: w ∈ bush g i ↔
      j < (g.1 i).1 ∧ j ≠ (g.1 i).2.val ∧
        w ∈ ordinaryTree (fun t ↦ g.2 (spine g i ++ j :: t)) := by
  have hmark : (¬ spine g (i+1) <+: spine g i ++ j :: w) ↔ j ≠ (g.1 i).2.val := by
    change (¬ spine g i ++ [(g.1 i).2.val] <+: spine g i ++ j :: w) ↔ _
    rw [List.prefix_append_right_inj, List.singleton_prefix_cons_iff, eq_comm]
  constructor
  · intro hw
    have hj := (child_mem_ordinaryTree (kestenDegree g) (spine g i) j).mp
      (Descriptive.Tree.mem_of_append
        (show (spine g i ++ [j]) ++ w ∈ kestenTree g by simpa [List.append_assoc] using hw.1))
    have hj' : j < (g.1 i).1 := by simpa [kestenDegree] using hj.2
    exact ⟨hj', hmark.mp hw.2.2, (side_child_ordinaryTree g i j hj' (hmark.mp hw.2.2) w).mp hw.1⟩
  · rintro ⟨hj, hm, hw⟩
    exact ⟨(side_child_ordinaryTree g i j hj hm w).mpr hw,
      List.prefix_append _ _, hmark.mpr hm⟩

private def sideWord (g : KestenSample) (i : ℕ) (j : SideSlot (g.1 i)) (w : List ℕ) : List ℕ :=
  spine g i ++ j.val.val :: w

private theorem bushSize_succ (g : KestenSample) (i h : ℕ) :
    bushSize i (h+1) g =
      ∑ j : SideSlot (g.1 i), ordinarySize h (fun w ↦ g.2 (sideWord g i j w)) := by
  let A := {w : Generation (i+(h+1)) | w.val ∈ bush g i}
  let D (j : SideSlot (g.1 i)) :=
    {w : Generation h | w.val ∈ ordinaryTree (fun t ↦ g.2 (sideWord g i j t))}
  let f (q : Σ j, D j) : A :=
    ⟨⟨sideWord g i q.1 q.2.val.val, by simp [sideWord, q.2.val.property]⟩,
      (mem_bush_cons g i _ _).mpr ⟨q.1.val.isLt, q.1.property, q.2.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨j, v⟩ ⟨k, w⟩ he
      have eq : sideWord g i j v.val.val = sideWord g i k w.val.val :=
        congrArg (fun u : A ↦ u.val.val) he
      obtain ⟨hs, ht⟩ := List.cons.inj (List.append_cancel_left eq)
      have hslot : j = k := Subtype.ext (Fin.ext hs)
      subst k
      have : v = w := Subtype.ext (Subtype.ext ht)
      simp [this]
    · rintro ⟨⟨w, hlen⟩, hb⟩
      obtain ⟨u, rfl⟩ := hb.2.1
      cases u with
      | nil => simp at hlen
      | cons j t =>
        obtain ⟨hj, hm, ht⟩ := (mem_bush_cons g i j t).mp hb
        have hdepth : t.length = h := by simpa [Nat.add_comm, Nat.add_left_comm] using hlen
        exact ⟨⟨⟨⟨j, hj⟩, hm⟩, ⟨⟨t, hdepth⟩, ht⟩⟩, rfl⟩
  have hleft : bushSize i (h+1) g = ∑' _ : A, (1 : ℝ≥0∞) := by
    rw [tsum_subtype A (fun _ ↦ (1 : ℝ≥0∞))]
    rfl
  have hright (j : SideSlot (g.1 i)) :
      ordinarySize h (fun w ↦ g.2 (sideWord g i j w)) = ∑' _ : D j, (1 : ℝ≥0∞) := by
    rw [tsum_subtype (D j) (fun _ ↦ (1 : ℝ≥0∞))]
    rfl
  simp_rw [hleft, hright]
  rw [← (Equiv.ofBijective f hf).tsum_eq, ENNReal.tsum_sigma', tsum_fintype]

private def markedTree (m : MarkField) : KestenSample := (m, fun _ ↦ 0)

private theorem spine_fixed_marks (m : MarkField) (c : OffspringField) (i : ℕ) :
    spine (m,c) i = spine (markedTree m) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [spine, ih, markedTree]

private def sideFields (m : MarkField) (c : OffspringField) (s : SideChild (markedTree m)) :
    OffspringField :=
  fun w ↦ c (sideWord (markedTree m) s.1 s.2 w)

private theorem sideFields_preserving (p : CriticalOffspring) (m : MarkField) :
    MeasurePreserving (sideFields m) (ordinaryLaw p)
      (BranchingProcess.fieldMeasure (ordinaryLaw p)) :=
  ⟨Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _,
    ordinaryLaw_sideFields p (markedTree m)⟩

private def forestSize (m : MarkField) (i : ℕ) :
    ℕ → (SideChild (markedTree m) → OffspringField) → ℝ≥0∞
  | 0, _ => 1
  | h+1, X => ∑ j : SideSlot (m i), ordinarySize h (X ⟨i, j⟩)

private theorem measurable_forestSize (m : MarkField) (i h : ℕ) :
    Measurable (forestSize m i h) := by
  cases h with
  | zero => exact measurable_const
  | succ h =>
    exact Finset.measurable_sum _ fun j _ ↦
      (measurable_ordinarySize h).comp (measurable_pi_apply (⟨i, j⟩ : SideChild (markedTree m)))

private theorem bushSize_eq_forestSize (m : MarkField) (c : OffspringField) (i h : ℕ) :
    bushSize i h (m,c) = forestSize m i h (sideFields m c) := by
  cases h with
  | zero => exact bushSize_zero (m,c) i
  | succ h =>
    rw [bushSize_succ, forestSize]
    apply Finset.sum_congr rfl
    intro j _
    change (ordinarySize h fun w ↦ c (spine (m,c) i ++ j.val.val :: w)) =
      (ordinarySize h fun w ↦ c (spine (markedTree m) i ++ j.val.val :: w))
    rw [spine_fixed_marks]

private def familyMean (h : ℕ) (m : MarkedFamily) : ℝ≥0∞ :=
  match h with
  | 0 => 1
  | _+1 => ((m.1 - 1 : ℕ) : ℝ≥0∞)

private theorem forestSize_mean (p : CriticalOffspring) (m : MarkField) (i h : ℕ) :
    (∫⁻ X, forestSize m i h X ∂BranchingProcess.fieldMeasure (ordinaryLaw p)) = familyMean h (m i) := by
  cases h with
  | zero => simp [forestSize, familyMean]
  | succ h =>
    simp only [forestSize, familyMean]
    have hm (j : SideSlot (m i)) : Measurable (fun X : SideChild (markedTree m) → OffspringField ↦
        ordinarySize h (X ⟨i, j⟩)) :=
      (measurable_ordinarySize h).comp (measurable_pi_apply (⟨i, j⟩ : SideChild (markedTree m)))
    rw [lintegral_finsetSum _ (fun j _ ↦ hm j)]
    simp only [lintegral_coord _ _ _ (measurable_ordinarySize h), ordinarySize_mean,
      Finset.sum_const, Finset.card_univ, sideSlot_card, nsmul_eq_mul, mul_one]

private theorem forestSize_pair_mean (p : CriticalOffspring) (m : MarkField) {i j : ℕ}
    (hij : i ≠ j) (h k : ℕ) :
    (∫⁻ X, forestSize m i h X * forestSize m j k X ∂BranchingProcess.fieldMeasure (ordinaryLaw p)) =
      familyMean h (m i) * familyMean k (m j) := by
  cases h with
  | zero => simpa [forestSize, familyMean] using forestSize_mean p m j k
  | succ h =>
    cases k with
    | zero => simpa [forestSize, familyMean] using forestSize_mean p m i (h+1)
    | succ k =>
      let f (u : SideSlot (m i)) (v : SideSlot (m j)) (X : SideChild (markedTree m) → OffspringField) :=
        ordinarySize h (X ⟨i, u⟩) * ordinarySize k (X ⟨j, v⟩)
      have hm (u : SideSlot (m i)) (v : SideSlot (m j)) : Measurable (f u v) :=
        ((measurable_ordinarySize h).comp (measurable_pi_apply (⟨i, u⟩ : SideChild (markedTree m)))).mul
          ((measurable_ordinarySize k).comp (measurable_pi_apply (⟨j, v⟩ : SideChild (markedTree m))))
      simp only [forestSize, familyMean, Finset.sum_mul_sum]
      change (∫⁻ X, (∑ u, ∑ v, f u v X) ∂BranchingProcess.fieldMeasure (ordinaryLaw p)) = _
      rw [lintegral_finsetSum _ (fun u _ ↦ Finset.measurable_sum _ fun v _ ↦ hm u v)]
      simp_rw [lintegral_finsetSum _ (fun v _ ↦ hm _ v)]
      have hf (u : SideSlot (m i)) (v : SideSlot (m j)) :
          (∫⁻ X, f u v X ∂BranchingProcess.fieldMeasure (ordinaryLaw p)) = 1 := by
        have hne : (⟨i, u⟩ : SideChild (markedTree m)) ≠ ⟨j, v⟩ :=
          fun he ↦ hij (congrArg Sigma.fst he)
        simpa [ordinarySize_mean] using
          lintegral_two_coords (ordinaryLaw p) hne (measurable_ordinarySize h) (measurable_ordinarySize k)
      simp only [hf, Finset.sum_const, Finset.card_univ, sideSlot_card, nsmul_eq_mul, mul_one]

def meanAtDepth (p : CriticalOffspring) : ℕ → ℝ≥0∞
  | 0 => 1
  | _+1 => p.variance

private theorem lintegral_familyMean (p : CriticalOffspring) (h : ℕ) :
    (∫⁻ m, familyMean h m ∂p.markedLaw.toMeasure) = meanAtDepth p h := by
  cases h with
  | zero => simp [familyMean, meanAtDepth]
  | succ h => exact p.mean_extraChildren

/-- Distinct bush generations have the product of their separate expected sizes. -/
private theorem bushSize_pair_mean (p : CriticalOffspring) {i j : ℕ} (hij : i ≠ j) (h k : ℕ) :
    (∫⁻ g, bushSize i h g * bushSize j k g ∂kestenLaw p) = meanAtDepth p h * meanAtDepth p k := by
  have hm : Measurable (fun g ↦ bushSize i h g * bushSize j k g) :=
    (measurable_bushSize i h).mul (measurable_bushSize j k)
  unfold kestenLaw
  rw [lintegral_prod _ hm.aemeasurable]
  have hfix (m : MarkField) :
      (∫⁻ c, bushSize i h (m,c) * bushSize j k (m,c) ∂ordinaryLaw p) =
        familyMean h (m i) * familyMean k (m j) := by
    simp_rw [bushSize_eq_forestSize]
    have hmeas : Measurable (fun X ↦ forestSize m i h X * forestSize m j k X) :=
      (measurable_forestSize m i h).mul (measurable_forestSize m j k)
    rw [(sideFields_preserving p m).lintegral_comp hmeas]
    exact forestSize_pair_mean p m hij h k
  simp_rw [hfix]
  rw [lintegral_two_coords p.markedLaw.toMeasure hij
    (measurable_of_countable (familyMean h)) (measurable_of_countable (familyMean k)),
    lintegral_familyMean, lintegral_familyMean]

/-! ### The spatial displacement of two particles -/

section Spatial

variable {d : ℕ}

def pathAddress (r w : List ℕ) (k : ℕ) : List ℕ :=
  r ++ w.take (k+1)

private theorem pathAddress_length (r w : List ℕ) (k : Fin w.length) :
    (pathAddress r w k).length = r.length + k.val + 1 := by
  simp [pathAddress, List.length_take, Nat.add_assoc]

private theorem pathAddress_injective (r w : List ℕ) :
    Function.Injective (fun k : Fin w.length ↦ pathAddress r w k) := by
  intro a b he
  have hl := congrArg List.length he
  rw [pathAddress_length r w a, pathAddress_length r w b] at hl
  exact Fin.ext (by omega)

private theorem position_append_sum (δ : StepField d) (r w : List ℕ) :
    position 0 δ (r ++ w) =
      position 0 δ r + ∑ k : Fin w.length, dirVec (δ (pathAddress r w k)) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ dirVec (δ (pathAddress r w k))) w.length]
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    have hsum : (∑ k ∈ Finset.range w.length, dirVec (δ (pathAddress r (w ++ [j]) k))) =
        ∑ k ∈ Finset.range w.length, dirVec (δ (pathAddress r w k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [pathAddress, List.take_append_of_le_length (Finset.mem_range.mp hk)]
    rw [← List.append_assoc, position_child, ih, List.length_append, List.length_singleton,
      Finset.sum_range_succ, hsum]
    have hlast : (w ++ [j]).take (w.length+1) = w ++ [j] :=
      List.take_of_length_le (by simp)
    simp [pathAddress, hlast, List.append_assoc, add_assoc]

private def reverseDir (a : Dir d) : Dir d := (a.1, !a.2)

private theorem reverseDir_involutive : Function.Involutive (reverseDir (d := d)) := by
  rintro ⟨i, b⟩
  cases b <;> rfl

private theorem dirVec_reverseDir (a : Dir d) : dirVec (reverseDir a) = -dirVec a := by
  obtain ⟨i, b⟩ := a
  cases b
  · simp [reverseDir, dirVec_neg]
  · exact dirVec_neg i

private theorem stepLaw_map_reverseDir [NeZero d] :
    (stepLaw d).map reverseDir = stepLaw d := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton a)]
  have he : reverseDir ⁻¹' {a} = {reverseDir a} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, reverseDir_involutive]
    · intro h
      rw [h, reverseDir_involutive]
  rw [he, stepLaw_singleton, stepLaw_singleton]

private theorem measurableSet_adj_positions (u v : List ℕ) :
    MeasurableSet {δ : StepField d | (lattice d).Adj (position 0 δ u) (position 0 δ v)} :=
  ((measurable_position 0 u).prodMk (measurable_position 0 v))
    (Set.to_countable {xy : Site d × Site d | (lattice d).Adj xy.1 xy.2}).measurableSet

/-- The disjoint paths after the shared prefix give one walk. Reversing the
signs on the first path preserves the step distribution. -/
private theorem displacement_mass [NeZero d] (r u v : List ℕ)
    (hdis : ∀ (a : Fin u.length) (b : Fin v.length), pathAddress r u a ≠ pathAddress r v b)
    (x : Site d) :
    edgeStepLaw d {δ | position 0 δ (r ++ v) - position 0 δ (r ++ u) = x} =
      srwMass (u.length + v.length) 0 x := by
  let I := Fin u.length ⊕ Fin v.length
  let a : I → List ℕ := Sum.elim (fun k : Fin u.length ↦ pathAddress r u k)
    (fun k : Fin v.length ↦ pathAddress r v k)
  have ha : Function.Injective a := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (pathAddress_injective r u h)
    · exact (hdis i j h).elim
    · exact (hdis j i h.symm).elim
    · exact congrArg Sum.inr (pathAddress_injective r v h)
  let s : I → Dir d → Dir d
    | .inl _ => reverseDir
    | .inr _ => id
  let M : Measure (I → Dir d) := BranchingProcess.fieldMeasure (stepLaw d)
  have hs : MeasurePreserving (fun X q ↦ s q (X q)) M M := by
    refine ⟨Measurable.of_eval fun q ↦ (measurable_of_countable (s q)).comp (measurable_pi_apply q), ?_⟩
    change (Measure.infinitePi fun _ : I ↦ stepLaw d).map _ = _
    rw [Measure.infinitePi_map_pi _ (fun q ↦ measurable_of_countable (s q))]
    congr 1
    funext q
    cases q with
    | inl k => exact stepLaw_map_reverseDir
    | inr k => exact Measure.map_id
  have hread : MeasurePreserving (fun δ : StepField d ↦ fun q ↦ s q (δ (a q)))
      (edgeStepLaw d) M := hs.comp (readField_preserving (stepLaw d) a ha)
  let path := List.replicate (u.length + v.length) (0 : ℕ)
  let e : I ≃ Fin path.length := finSumFinEquiv.trans (finCongr (by simp [path]))
  let b (q : I) := pathAddress [] path (e q)
  have hb : Function.Injective b := (pathAddress_injective [] path).comp e.injective
  have hcomp : MeasurePreserving (fun δ : StepField d ↦ fun q ↦ δ (b q)) (edgeStepLaw d) M :=
    readField_preserving (stepLaw d) b hb
  let T : Set (I → Dir d) := {X | (∑ q, dirVec (X q)) = x}
  have hT : MeasurableSet T := (Set.to_countable T).measurableSet
  have hleft : (fun δ : StepField d ↦ fun q ↦ s q (δ (a q))) ⁻¹' T =
      {δ | position 0 δ (r ++ v) - position 0 δ (r ++ u) = x} := by
    ext δ
    change (∑ q, dirVec (s q (δ (a q)))) = x ↔ _
    rw [Fintype.sum_sum_type]
    simp only [a, s, Sum.elim_inl, Sum.elim_inr, dirVec_reverseDir, id_eq, Finset.sum_neg_distrib,
      Set.mem_ofPred_eq, position_append_sum]
    abel_nf
  have hright : (fun δ : StepField d ↦ fun q ↦ δ (b q)) ⁻¹' T =
      {δ | position 0 δ path = x} := by
    ext δ
    change (∑ q, dirVec (δ (b q))) = x ↔ position 0 δ path = x
    rw [show position 0 δ path = ∑ k : Fin path.length, dirVec (δ (pathAddress [] path k)) by
      simpa using position_append_sum δ [] path]
    rw [show (∑ q, dirVec (δ (b q))) = ∑ k : Fin path.length, dirVec (δ (pathAddress [] path k)) from
      e.sum_comp (fun k ↦ dirVec (δ (pathAddress [] path k)))]
  rw [← hleft, hread.measure_preimage hT.nullMeasurableSet, ← hcomp.measure_preimage hT.nullMeasurableSet,
    hright, position_mass_eq]
  simp [path]

def heatConstant (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt 2 ^ d * greenConst d)

def cubic (s : ℕ) : ℝ≥0∞ := ((s : ℝ≥0∞) ^ 3)⁻¹

private theorem srwMass_le_cubic [NeZero d] (hd : 6 ≤ d) {s : ℕ} (hs : 1 ≤ s) (x : Site d) :
    srwMass s (0 : Site d) x ≤ heatConstant d * cubic s := by
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hpow : (s : ℝ) ^ (-(d : ℝ) / 2) ≤ ((s : ℝ) ^ 3)⁻¹ := by
    have hd' : (6 : ℝ) ≤ d := by exact_mod_cast hd
    simpa [Real.rpow_neg (by positivity : 0 ≤ (s : ℝ)), Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_le hs' (show -(d : ℝ) / 2 ≤ -(3 : ℝ) by linarith))
  have hC : 0 ≤ Real.sqrt 2 ^ d * greenConst d := mul_nonneg (by positivity) (greenConst_nonneg _)
  rw [srwMass_eq_srwHeat]
  apply (ENNReal.ofReal_le_ofReal
    ((srwHeat_sup_bound (by omega : 0 < d) hs (0 - x)).trans (mul_le_mul_of_nonneg_left hpow hC))).trans
  rw [heatConstant, cubic, ENNReal.ofReal_mul hC,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

private theorem contact_mass_le [NeZero d] (hd : 6 ≤ d) (g : KestenSample)
    {i j h k : ℕ} (hij : i < j) {w z : List ℕ} (hw : w ∈ bush g i) (hz : z ∈ bush g j)
    (hlenw : w.length = i+h) (hlenz : z.length = j+k) :
    edgeStepLaw d {δ | (lattice d).Adj (position 0 δ w) (position 0 δ z)} ≤
      (2 * (d : ℝ≥0∞) * heatConstant d) * cubic (h + (j-i) + k) := by
  have hp : spine g (i+1) <+: z := (spine_prefix g hij).trans hz.2.1
  obtain ⟨u, rfl⟩ := hw.2.1
  obtain ⟨v, rfl⟩ := (spine_prefix g hij.le).trans hz.2.1
  let r := spine g i
  have hdis (a : Fin u.length) (b : Fin v.length) : pathAddress r u a ≠ pathAddress r v b := by
    intro he
    have hv : pathAddress r v b <+: r ++ v :=
      (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
    have hprefix : spine g (i+1) <+: pathAddress r v b := by
      apply List.prefix_of_prefix_length_le hp hv
      rw [length_spine, pathAddress_length]
      simp [r]
    rw [← he] at hprefix
    apply hw.2.2
    exact hprefix.trans ((List.prefix_append_right_inj _).mpr (List.take_prefix _ _))
  have hlen : u.length + v.length = h + (j-i) + k := by
    simp only [List.length_append, length_spine] at hlenw hlenz
    omega
  let E (x : Site d) := {δ : StepField d | position 0 δ (r ++ v) - position 0 δ (r ++ u) = x}
  have hsub : {δ : StepField d | (lattice d).Adj (position 0 δ (r ++ u)) (position 0 δ (r ++ v))} ⊆
      ⋃ a : Dir d, E (dirVec a) := by
    intro δ hδ
    obtain ⟨a, ha | ha⟩ := hδ
    · exact Set.mem_iUnion.mpr ⟨(a, true), by simp [E, dirVec_eq_unit, ha]⟩
    · exact Set.mem_iUnion.mpr ⟨(a, false), by simp [E, dirVec_eq_neg_unit, ha]⟩
  calc
    _ ≤ edgeStepLaw d (⋃ a : Dir d, E (dirVec a)) := measure_mono hsub
    _ ≤ ∑ a : Dir d, edgeStepLaw d (E (dirVec a)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Dir d, heatConstant d * cubic (h + (j-i) + k) := by
      apply Finset.sum_le_sum
      intro a _
      exact (displacement_mass r u v hdis (dirVec a)).le.trans (hlen ▸ srwMass_le_cubic hd (by omega) _)
    _ = _ := by simp [Dir, Fintype.card_prod, nsmul_eq_mul, mul_comm (d : ℝ≥0∞) 2, mul_assoc]

end Spatial

/-! ### Summing the heat-kernel bound -/

private theorem tsum_telescoping_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hmono : ∀ n, f (n+1) ≤ f n) :
    (∑' n, ENNReal.ofReal (f n - f (n+1))) ≤ ENNReal.ofReal (f 0) := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ sub_nonneg.mpr (hmono n))]
  apply ENNReal.ofReal_le_ofReal
  have hs : (∑ n ∈ Finset.range N, (f n - f (n+1))) = f 0 - f N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hs]
  linarith [hf N]

private theorem cubic_le_difference {s : ℝ} (hs : 1 ≤ s) :
    (s^3)⁻¹ ≤ 3 / (s*(s+1)) - 3 / ((s+1)*(s+2)) := by
  have hs' : 0 < s := by linarith
  have h₁ : s+1 ≤ 2*s := by linarith
  have h₂ : s+2 ≤ 3*s := by linarith
  have hden : s*(s+1)*(s+2) ≤ 6*s^3 := by
    calc
      _ ≤ s*(2*s)*(3*s) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 6 / (s*(s+1)*(s+2)) := by
      rw [← one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa using hden
    _ = _ := by field_simp; ring

def inverseLinear (x : ℕ) : ℝ≥0∞ := ((x : ℝ≥0∞) + 1)⁻¹

private theorem cubic_tsum_le (x : ℕ) :
    (∑' b : ℕ, ∑' k : ℕ, cubic (x+b+k+1)) ≤ 3 * inverseLinear x := by
  let f (y : ℕ) : ℝ := 3 / (((y : ℝ)+1)*((y : ℝ)+2))
  let g (y : ℕ) : ℝ := 3 / ((y : ℝ)+1)
  have hreal (y : ℕ) : ((((y : ℝ)+1)^3)⁻¹) ≤ f y - f (y+1) := by
    have hy : (1 : ℝ) ≤ (y : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg y)
    simpa only [f, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
      show (1 : ℝ)+2 = 3 by norm_num] using cubic_le_difference hy
  have hstep (y : ℕ) : cubic (y+1) ≤ ENNReal.ofReal (f y - f (y+1)) := by
    have hcast : ENNReal.ofReal ((((y : ℝ)+1)^3)⁻¹) = cubic (y+1) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
      simp [cubic, ENNReal.ofReal_add, ENNReal.ofReal_natCast]
    rw [← hcast]
    exact ENNReal.ofReal_le_ofReal (hreal y)
  have hf (y : ℕ) : f (y+1) ≤ f y := by
    exact sub_nonneg.mp ((by positivity : 0 ≤ ((((y : ℝ)+1)^3)⁻¹)).trans (hreal y))
  have hfg (y : ℕ) : f y = g y - g (y+1) := by
    dsimp [f, g]
    push_cast
    have hy : 0 ≤ (y : ℝ) := by positivity
    field_simp; ring
  have hinner (b : ℕ) :
      (∑' k : ℕ, cubic (x+b+k+1)) ≤ ENNReal.ofReal (f (x+b)) := by
    calc
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (f (x+b+k) - f (x+b+(k+1))) := by
        exact ENNReal.tsum_le_tsum (fun k ↦ hstep (x+b+k))
      _ ≤ _ := by
        simpa using tsum_telescoping_le (fun k ↦ f (x+b+k)) (fun _ ↦ by dsimp [f]; positivity)
          (fun k ↦ hf (x+b+k))
  calc
    _ ≤ ∑' b : ℕ, ENNReal.ofReal (f (x+b)) := ENNReal.tsum_le_tsum hinner
    _ ≤ ENNReal.ofReal (g x) := by
      simp_rw [hfg]
      simpa only [Nat.add_zero, Nat.add_assoc] using
        tsum_telescoping_le (fun b ↦ g (x+b)) (fun _ ↦ by dsimp [g]; positivity)
        (fun b ↦ sub_nonneg.mp (by rw [← Nat.add_assoc, ← hfg]; dsimp [f]; positivity))
    _ = _ := by
      dsimp [g]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
      simp [inverseLinear, ENNReal.ofReal_add, ENNReal.ofReal_natCast]

private theorem inverseLinear_sum_le (n L : ℕ) :
    (∑' a : Fin (n+1), ∑' h : Fin (L+1), inverseLinear (a.val+h.val)) ≤
      ((n+L+1 : ℕ) : ℝ≥0∞) := by
  let f (q : Fin (n+1) × Fin (L+1)) : (m : Fin (n+L+1)) × Fin (m.val+1) :=
    ⟨⟨q.1.val+q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩,
      ⟨q.1.val, by change q.1.val < q.1.val + q.2.val + 1; omega⟩⟩
  have hf : Function.Injective f := by
    intro q r he
    have ht := congrArg (fun s : (m : Fin (n+L+1)) × Fin (m.val+1) ↦ s.1.val) he
    have ha := congrArg (fun s : (m : Fin (n+L+1)) × Fin (m.val+1) ↦ s.2.val) he
    change q.1.val + q.2.val = r.1.val + r.2.val at ht
    change q.1.val = r.1.val at ha
    exact Prod.ext (Fin.ext ha) (Fin.ext (by omega))
  rw [← ENNReal.tsum_prod]
  calc
    _ ≤ ∑' z : (m : Fin (n+L+1)) × Fin (m.val+1), inverseLinear z.1.val :=
      ENNReal.tsum_comp_le_tsum_of_injective hf _
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      have hm (m : Fin (n+L+1)) :
          (∑' _ : Fin (m.val+1), inverseLinear m.val) = 1 := by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inverseLinear, Nat.cast_succ]
        exact ENNReal.mul_inv_cancel (by positivity) (by simp)
      simp_rw [hm]
      simp [tsum_fintype]

/-! ### The truncated count and its expectation -/

def InBushAt (g : KestenSample) (i h : ℕ) (w : List ℕ) : Prop :=
  w.length = i+h ∧ w ∈ bush g i

private theorem measurable_const_event {Ω : Type*} [MeasurableSpace Ω] (P : Prop) :
    MeasurableSet {_ω : Ω | P} := by
  by_cases h : P
  · rw [show {_ω : Ω | P} = Set.univ from Set.eq_univ_of_forall fun _ ↦ h]
    exact MeasurableSet.univ
  · rw [show {_ω : Ω | P} = ∅ by ext ω; exact iff_false_intro h]
    exact MeasurableSet.empty

private theorem measurable_inBushAt (i h : ℕ) (w : List ℕ) :
    MeasurableSet {g : KestenSample | InBushAt g i h w} :=
  (measurable_const_event (w.length = i+h)).inter (measurableSet_bush i w)

private theorem bushSize_eq_tsum (g : KestenSample) (i h : ℕ) :
    bushSize i h g = ∑' w : List ℕ, if InBushAt g i h w then 1 else 0 := by
  let S : Set (List ℕ) := {w | w.length = i+h}
  calc
    _ = ∑' w : List ℕ, S.indicator (fun w ↦ if w ∈ bush g i then (1 : ℝ≥0∞) else 0) w :=
      _root_.tsum_subtype S _
    _ = _ := by
      apply tsum_congr
      intro w
      by_cases hw : w.length = i+h <;> simp [S, InBushAt, hw]

section Contacts

variable {d : ℕ}

def contactAt (i j h k : ℕ) (w : List ℕ × List ℕ) (ω : SpatialSample d) : ℝ≥0∞ :=
  if InBushAt ω.1 i h w.1 ∧ InBushAt ω.1 j k w.2 ∧
      (lattice d).Adj (position 0 ω.2 w.1) (position 0 ω.2 w.2) then 1 else 0

private theorem measurable_contactAt (i j h k : ℕ) (w : List ℕ × List ℕ) :
    Measurable (contactAt (d := d) i j h k w) :=
  Measurable.ite ((measurable_fst (measurable_inBushAt i h w.1)).inter
    ((measurable_fst (measurable_inBushAt j k w.2)).inter
      (measurable_snd (measurableSet_adj_positions w.1 w.2)))) measurable_const measurable_const

def contactsAtDepth (i j h k : ℕ) (ω : SpatialSample d) : ℝ≥0∞ :=
  ∑' w, contactAt i j h k w ω

private theorem measurable_contactsAtDepth (i j h k : ℕ) :
    Measurable (contactsAtDepth (d := d) i j h k) :=
  Measurable.tsum (measurable_contactAt i j h k)

private def adjacencyConstant (d : ℕ) : ℝ≥0∞ := 2 * (d : ℝ≥0∞) * heatConstant d

private theorem integrate_contacts_given_tree [NeZero d] (hd : 6 ≤ d) (g : KestenSample)
    {i j : ℕ} (hij : i < j) (h k : ℕ) :
    (∫⁻ δ, contactsAtDepth i j h k (g,δ) ∂edgeStepLaw d) ≤
      adjacencyConstant d * cubic (h+(j-i)+k) * (bushSize i h g * bushSize j k g) := by
  let B (i h : ℕ) (w : List ℕ) : ℝ≥0∞ := if InBushAt g i h w then 1 else 0
  let C := adjacencyConstant d * cubic (h+(j-i)+k)
  have hm (w : List ℕ × List ℕ) : Measurable (fun δ : StepField d ↦ contactAt i j h k w (g,δ)) :=
    (measurable_contactAt i j h k w).comp measurable_prodMk_left
  have hbound (w : List ℕ × List ℕ) :
      (∫⁻ δ, contactAt i j h k w (g,δ) ∂edgeStepLaw d) ≤ C * (B i h w.1 * B j k w.2) := by
    by_cases hw : InBushAt g i h w.1
    · by_cases hz : InBushAt g j k w.2
      · simp only [contactAt, B, hw, hz, true_and, ite_true, mul_one]
        have he := lintegral_indicator_one (μ := edgeStepLaw d) (measurableSet_adj_positions w.1 w.2)
        simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq] at he
        rw [he]
        exact contact_mass_le hd g hij hw.2 hz.2 hw.1 hz.1
      · simp [contactAt, B, hz]
    · simp [contactAt, B, hw]
  unfold contactsAtDepth
  rw [lintegral_tsum (fun w ↦ (hm w).aemeasurable), bushSize_eq_tsum g i h, bushSize_eq_tsum g j k]
  change _ ≤ C * ((∑' w, B i h w) * (∑' w, B j k w))
  calc
    _ ≤ ∑' w : List ℕ × List ℕ, C * (B i h w.1 * B j k w.2) := ENNReal.tsum_le_tsum hbound
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

def generationBound (p : CriticalOffspring) : ℝ≥0∞ := max 1 p.variance

private theorem meanAtDepth_le (p : CriticalOffspring) (h : ℕ) :
    meanAtDepth p h ≤ generationBound p := by
  cases h with
  | zero => exact le_max_left ..
  | succ h => exact le_max_right ..

private def contactConstant (p : CriticalOffspring) (d : ℕ) : ℝ≥0∞ :=
  adjacencyConstant d * (generationBound p * generationBound p)

/-- The expected number of contacts between the specified bush generations. -/
private theorem lintegral_contactsAtDepth (p : CriticalOffspring) [NeZero d] (hd : 6 ≤ d)
    {i j : ℕ} (hij : i < j) (h k : ℕ) :
    (∫⁻ ω, contactsAtDepth i j h k ω ∂spatialLaw p d) ≤ contactConstant p d * cubic (h+(j-i)+k) := by
  rw [spatialLaw, lintegral_prod _ (measurable_contactsAtDepth i j h k).aemeasurable]
  calc
    _ ≤ ∫⁻ g, (adjacencyConstant d * cubic (h+(j-i)+k)) *
        (bushSize i h g * bushSize j k g) ∂kestenLaw p :=
      lintegral_mono fun g ↦ integrate_contacts_given_tree hd g hij h k
    _ = (adjacencyConstant d * cubic (h+(j-i)+k)) *
        (meanAtDepth p h * meanAtDepth p k) := by
      have hm : Measurable (fun g ↦ bushSize i h g * bushSize j k g) :=
        (measurable_bushSize i h).mul (measurable_bushSize j k)
      rw [lintegral_const_mul _ hm, bushSize_pair_mean p hij.ne h k]
    _ ≤ (adjacencyConstant d * cubic (h+(j-i)+k)) * (generationBound p * generationBound p) := by
      gcongr
      · exact meanAtDepth_le p h
      · exact meanAtDepth_le p k
    _ = _ := by unfold contactConstant; ring

abbrev DepthIndices (n L : ℕ) := Fin (n+1) × Fin (L+1) × ℕ × ℕ

private def truncatedContacts (n L : ℕ) (ω : SpatialSample d) : ℝ≥0∞ :=
  ∑' a : DepthIndices n L, contactsAtDepth (n-a.1.val) (n+1+a.2.2.1) a.2.1.val a.2.2.2 ω

private theorem measurable_truncatedContacts (n L : ℕ) :
    Measurable (truncatedContacts (d := d) n L) :=
  Measurable.tsum fun _ ↦ measurable_contactsAtDepth _ _ _ _

private theorem lintegral_truncatedContacts (p : CriticalOffspring) [NeZero d] (hd : 6 ≤ d)
    (n L : ℕ) :
    (∫⁻ ω, truncatedContacts n L ω ∂spatialLaw p d) ≤
      (3 * contactConstant p d) * ((n+L+1 : ℕ) : ℝ≥0∞) := by
  unfold truncatedContacts
  rw [lintegral_tsum (fun _ ↦ (measurable_contactsAtDepth _ _ _ _).aemeasurable)]
  calc
    _ ≤ ∑' a : DepthIndices n L, contactConstant p d *
        cubic (a.1.val+a.2.1.val+a.2.2.1+a.2.2.2+1) := by
      apply ENNReal.tsum_le_tsum
      intro a
      have hi : a.1.val ≤ n := Nat.le_of_lt_succ a.1.isLt
      have hdiff : a.2.1.val + ((n+1+a.2.2.1)-(n-a.1.val)) + a.2.2.2 =
          a.1.val+a.2.1.val+a.2.2.1+a.2.2.2+1 := by omega
      rw [← hdiff]
      exact lintegral_contactsAtDepth p hd (by omega) _ _
    _ = contactConstant p d *
        (∑' a : Fin (n+1), ∑' h : Fin (L+1), ∑' b : ℕ, ∑' k : ℕ,
          cubic (a.val+h.val+b+k+1)) := by
      rw [ENNReal.tsum_mul_left]
      simp only [ENNReal.tsum_prod']
    _ ≤ contactConstant p d * (∑' a : Fin (n+1), ∑' h : Fin (L+1), 3 * inverseLinear (a.val+h.val)) :=
      mul_le_mul_right (ENNReal.tsum_le_tsum fun a ↦ ENNReal.tsum_le_tsum fun h ↦ cubic_tsum_le _) _
    _ ≤ _ := by
      simp only [ENNReal.tsum_mul_left]
      rw [← mul_assoc, mul_comm (contactConstant p d) 3]
      exact mul_le_mul_right (inverseLinear_sum_le n L) _

def tallBush (i L : ℕ) : Set KestenSample :=
  {g | ∃ w : List ℕ, w ∈ bush g i ∧ i+L < w.length}

private theorem measurable_tallBush (i L : ℕ) : MeasurableSet (tallBush i L) := by
  unfold tallBush
  simp only [Set.ofPred_exists]
  exact .iUnion fun w ↦ (measurableSet_bush i w).inter (measurable_const_event (i+L < w.length))

def tallRootSide (n L : ℕ) : Set (SpatialSample d) :=
  Prod.fst ⁻¹' (⋃ i : Fin (n+1), tallBush i.val L)

private theorem contactCount_le_truncated (n L : ℕ) (ω : SpatialSample d)
    (hgood : ω ∉ tallRootSide n L) : contactCount n ω ≤ truncatedContacts n L ω := by
  unfold contactCount truncatedContacts
  simp only [contactsAtDepth]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases hc : IsSpineContact n ω w
  · obtain ⟨i, hi, _⟩ := existsUnique_bush ω.1 hc.1
    obtain ⟨j, hj, _⟩ := existsUnique_bush ω.1 hc.2.1
    have hin : i ≤ n := by
      by_contra! h
      exact hc.2.2.1 ((spine_prefix ω.1 h).trans hi.2.1)
    have hout : n+1 ≤ j := by
      by_contra! h
      exact hj.2.2 ((spine_prefix ω.1 (by omega : j+1 ≤ n+1)).trans hc.2.2.2.1)
    have hdepth : w.1.length ≤ i+L := by
      by_contra! h
      exact hgood (Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, ⟨w.1, hi, h⟩⟩)
    have hlenw : i ≤ w.1.length := by simpa using hi.2.1.length_le
    have hlenz : j ≤ w.2.length := by simpa using hj.2.1.length_le
    let a : DepthIndices n L :=
      (⟨n-i, by omega⟩, ⟨w.1.length-i, by omega⟩, j-(n+1), w.2.length-j)
    have he : contactAt (n-a.1.val) (n+1+a.2.2.1) a.2.1.val a.2.2.2 w ω = 1 := by
      have hia : n-(n-i) = i := by omega
      have hja : n+1+(j-(n+1)) = j := by omega
      simp only [a, hia, hja, contactAt, InBushAt,
        show i+(w.1.length-i) = w.1.length by omega, show j+(w.2.length-j) = w.2.length by omega,
        hi, hj, hc.2.2.2.2, eq_self, and_self, ite_true]
    rw [ite_eq_left hc, ← he]
    exact ENNReal.le_tsum (f := fun b : DepthIndices n L ↦
      contactAt (n-b.1.val) (n+1+b.2.2.1) b.2.1.val b.2.2.2 w ω) a
  · simp [hc]

end Contacts

/-! ### Height truncation and the uniform probability bound -/

/-- An ordinary Galton–Watson tree has a particle in generation `L`. -/
def ordinaryReachesHeight (L : ℕ) : Set OffspringField :=
  {c | ∃ w : Generation L, w.val ∈ ordinaryTree c}

private theorem measurable_ordinaryReachesHeight (L : ℕ) :
    MeasurableSet (ordinaryReachesHeight L) := by
  unfold ordinaryReachesHeight
  simp only [Set.ofPred_exists]
  exact .iUnion fun w ↦ measurableSet_mem_ordinaryTree w.val

/-- The ordinary-tree bound from Athreya–Ney, *Branching Processes*, §I.9,
used in `critical_brw.tex` at line 1945. -/
def AthreyaNeyHeightTail (p : CriticalOffspring) : Prop :=
  ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ L : ℕ, 0 < L →
    ordinaryLaw p (ordinaryReachesHeight L) ≤ C / (L : ℝ≥0∞)

private theorem ordinary_take_mem (c : OffspringField) {w : List ℕ}
    (hw : w ∈ ordinaryTree c) (L : ℕ) : w.take L ∈ ordinaryTree c :=
  Descriptive.Tree.mem_of_append (show w.take L ++ w.drop L ∈ ordinaryTree c by simpa using hw)

private theorem tallBush_section_subset (m : MarkField) (i L : ℕ) :
    (fun c : OffspringField ↦ (m,c)) ⁻¹' tallBush i L ⊆
      ⋃ j : SideSlot (m i), (fun c ↦ sideFields m c ⟨i, j⟩) ⁻¹' ordinaryReachesHeight L := by
  rintro c ⟨w, hw, hlen⟩
  obtain ⟨u, rfl⟩ := hw.2.1
  cases u with
  | nil => simp at hlen
  | cons j t =>
    obtain ⟨hj, hm, ht⟩ := (mem_bush_cons (m,c) i j t).mp hw
    let s : SideSlot (m i) := ⟨⟨j, hj⟩, hm⟩
    have hL : L ≤ t.length := by
      simp only [List.length_append, length_spine, List.length_cons] at hlen
      omega
    refine Set.mem_iUnion.mpr ⟨s, ⟨⟨t.take L, by simp [List.length_take, Nat.min_eq_left hL]⟩, ?_⟩⟩
    change t.take L ∈ ordinaryTree (fun w ↦ c (spine (markedTree m) i ++ j :: w))
    rw [← spine_fixed_marks m c]
    exact ordinary_take_mem _ ht L

private theorem tallBush_mass_le (p : CriticalOffspring) (i L : ℕ) :
    kestenLaw p (tallBush i L) ≤ p.variance * ordinaryLaw p (ordinaryReachesHeight L) := by
  have hsec (m : MarkField) :
      ordinaryLaw p (Prod.mk m ⁻¹' tallBush i L) ≤
        ((m i).1 - 1 : ℕ) * ordinaryLaw p (ordinaryReachesHeight L) := by
    have hcoord (j : SideSlot (m i)) :
        ordinaryLaw p ((fun c ↦ sideFields m c ⟨i, j⟩) ⁻¹' ordinaryReachesHeight L) =
          ordinaryLaw p (ordinaryReachesHeight L) := by
      have he : MeasurePreserving (BranchingProcess.coord (⟨i, j⟩ : SideChild (markedTree m)))
          (BranchingProcess.fieldMeasure (ordinaryLaw p)) (ordinaryLaw p) :=
        ⟨measurable_pi_apply _, BranchingProcess.map_coord _ _⟩
      exact (he.comp (sideFields_preserving p m)).measure_preimage
        (measurable_ordinaryReachesHeight L).nullMeasurableSet
    calc
      _ ≤ ordinaryLaw p (⋃ j : SideSlot (m i), (fun c ↦ sideFields m c ⟨i, j⟩) ⁻¹'
          ordinaryReachesHeight L) := measure_mono (tallBush_section_subset m i L)
      _ ≤ ∑ j : SideSlot (m i), ordinaryLaw p ((fun c ↦ sideFields m c ⟨i, j⟩) ⁻¹'
          ordinaryReachesHeight L) := measure_iUnion_fintype_le _ _
      _ = _ := by simp only [hcoord, Finset.sum_const, Finset.card_univ, sideSlot_card, nsmul_eq_mul]
  rw [kestenLaw, Measure.prod_apply (measurable_tallBush i L)]
  refine (lintegral_mono hsec).trans_eq ?_
  have hm : Measurable (fun m : MarkField ↦ (((m i).1 - 1 : ℕ) : ℝ≥0∞)) :=
    (measurable_of_countable (fun m : MarkedFamily ↦ ((m.1 - 1 : ℕ) : ℝ≥0∞))).comp
      (measurable_pi_apply i)
  rw [lintegral_mul_const _ hm, lintegral_coord p.markedLaw.toMeasure i
    (fun m : MarkedFamily ↦ ((m.1 - 1 : ℕ) : ℝ≥0∞)) (measurable_of_countable _), p.mean_extraChildren]

private theorem tallRootSide_mass_le (p : CriticalOffspring) (d : ℕ) [NeZero d] (n L : ℕ) :
    spatialLaw p d (tallRootSide n L) ≤
      (n+1 : ℕ) * (p.variance * ordinaryLaw p (ordinaryReachesHeight L)) := by
  have hfst : MeasurePreserving Prod.fst (spatialLaw p d) (kestenLaw p) := measurePreserving_fst
  rw [tallRootSide, hfst.measure_preimage
    (MeasurableSet.iUnion fun i : Fin (n+1) ↦ measurable_tallBush (i : ℕ) L).nullMeasurableSet]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n+1), p.variance * ordinaryLaw p (ordinaryReachesHeight L) :=
      Finset.sum_le_sum fun i _ ↦ tallBush_mass_le p i.val L
    _ = _ := by simp [nsmul_eq_mul]

/-- For the threshold multiplier `A²`, the paper's height cutoff is exactly `A*(n+1)`. -/
private theorem truncation_markov (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    {A : ℕ} (hA : 0 < A) (n : ℕ) :
    spatialLaw p d {ω | ((A*A*(n+1) : ℕ) : ℝ≥0∞) ≤ truncatedContacts n (A*(n+1)) ω} ≤
      (6 * contactConstant p d) / (A : ℝ≥0∞) := by
  let C := 3 * contactConstant p d
  let a : ℝ≥0∞ := A
  let N : ℝ≥0∞ := (n+1 : ℕ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have ha' : a ≠ ∞ := ENNReal.natCast_ne_top _
  have hN : N ≠ 0 := by simp [N]
  have hN' : N ≠ ∞ := ENNReal.natCast_ne_top _
  have hthreshold : ((A*A*(n+1) : ℕ) : ℝ≥0∞) = (a*a)*N := by simp [a, N]
  have ha₁ : 1 ≤ a := by
    have hcast : ((1 : ℕ) : ℝ≥0∞) ≤ (A : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ A from hA)
    simpa only [Nat.cast_one] using hcast
  have hdouble : a+1 ≤ 2*a := by
    calc
      _ ≤ a+a := add_le_add_right ha₁ _
      _ = _ := by ring
  rw [hthreshold]
  calc
    _ ≤ (∫⁻ ω, truncatedContacts n (A*(n+1)) ω ∂spatialLaw p d) / ((a*a)*N) :=
      meas_ge_le_lintegral_div (measurable_truncatedContacts n _).aemeasurable
        (mul_ne_zero (mul_ne_zero ha ha) hN) (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha' ha') hN')
    _ ≤ (C * ((n + A*(n+1) + 1 : ℕ) : ℝ≥0∞)) / ((a*a)*N) :=
      ENNReal.div_le_div_right (lintegral_truncatedContacts p hd n _) _
    _ = (C * (a+1)) / (a*a) := by
      rw [show ((n + A*(n+1) + 1 : ℕ) : ℝ≥0∞) = (a+1)*N by simp [a, N]; ring, ← mul_assoc,
        ENNReal.mul_div_mul_right _ _ hN hN']
    _ ≤ (C * (2*a)) / (a*a) := ENNReal.div_le_div_right (mul_le_mul_right hdouble _) _
    _ = _ := by
      rw [← mul_assoc, ENNReal.mul_div_mul_right _ _ ha ha']
      congr 1
      unfold C
      ring

private theorem contact_tail_at_square (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    {H : ℝ≥0∞} (hH : ∀ L : ℕ, 0 < L → ordinaryLaw p (ordinaryReachesHeight L) ≤ H / (L : ℝ≥0∞))
    {A : ℕ} (hA : 0 < A) (n : ℕ) :
    spatialLaw p d {ω | ((A*A*(n+1) : ℕ) : ℝ≥0∞) < contactCount n ω} ≤
      (p.variance * H + 6 * contactConstant p d) / (A : ℝ≥0∞) := by
  let L := A*(n+1)
  let E : Set (SpatialSample d) := {ω | ((A*A*(n+1) : ℕ) : ℝ≥0∞) ≤ truncatedContacts n L ω}
  have hbig : {ω | ((A*A*(n+1) : ℕ) : ℝ≥0∞) < contactCount n ω} ⊆ tallRootSide n L ∪ E := by
    intro ω hω
    by_cases hbad : ω ∈ tallRootSide n L
    · exact Or.inl hbad
    · exact Or.inr (le_trans (le_of_lt hω) (contactCount_le_truncated n L ω hbad))
  have hheight : spatialLaw p d (tallRootSide n L) ≤ (p.variance * H) / (A : ℝ≥0∞) := by
    refine (tallRootSide_mass_le p d n L).trans ?_
    calc
      _ ≤ (n+1 : ℕ) * (p.variance * (H / (L : ℝ≥0∞))) :=
        mul_le_mul_right (mul_le_mul_right (hH L (Nat.mul_pos hA (Nat.succ_pos _))) _) _
      _ = (p.variance * H) * (n+1 : ℕ) / ((A : ℝ≥0∞) * (n+1 : ℕ)) := by
        simp only [L, Nat.cast_mul, div_eq_mul_inv]
        ring
      _ = _ := by
        exact ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)
  calc
    _ ≤ spatialLaw p d (tallRootSide n L ∪ E) := measure_mono hbig
    _ ≤ spatialLaw p d (tallRootSide n L) + spatialLaw p d E := measure_union_le _ _
    _ ≤ (p.variance * H) / (A : ℝ≥0∞) + (6 * contactConstant p d) / (A : ℝ≥0∞) :=
      add_le_add hheight (truncation_markov p d hd hA n)
    _ = _ := ENNReal.div_add_div_same

/-- Lemma 5.9 on the spatial Kesten law, using the ordinary-tree height bound. -/
theorem contactsGrowLinearly_of_heightTail (p : CriticalOffspring) (d : ℕ) [NeZero d]
    (hd : 6 ≤ d) (hheight : AthreyaNeyHeightTail p) :
    ContactsGrowLinearly (spatialLaw p d) contactCount := by
  obtain ⟨H, hHfinite, hH⟩ := hheight
  have hconst : contactConstant p d ≠ ∞ := by
    have hv := p.variance_lt_top.ne
    have hm : generationBound p ≠ ∞ := by simp [generationBound, hv]
    have hc : adjacencyConstant d ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top d)) ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top hc (ENNReal.mul_ne_top hm hm)
  have hfinite : p.variance * H + 6 * contactConstant p d ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top p.variance_lt_top.ne hHfinite.ne,
      ENNReal.mul_ne_top (by simp) hconst⟩
  intro ε hε
  obtain ⟨A, hA, hlarge⟩ := ENNReal.exists_nat_pos_mul_gt hε.ne' hfinite
  refine ⟨A*A, Nat.mul_pos hA hA, fun n ↦ (contact_tail_at_square p d hd hH hA n).trans ?_⟩
  exact (ENNReal.div_le_iff (by exact_mod_cast hA.ne') (ENNReal.natCast_ne_top A)).mpr
    (hlarge.le.trans_eq (mul_comm _ _))

/-! ### The ordinary-tree height bound -/

private def survivingChild (L j : ℕ) : Set OrdinaryForest :=
  {X | j < X 0 [] ∧ X (j+1) ∈ ordinaryReachesHeight L}

private theorem measurable_forest_root_degree : Measurable (fun X : OrdinaryForest ↦ X 0 []) :=
  (measurable_pi_apply []).comp (measurable_pi_apply 0)

private theorem measurable_reachesHeight_coord (L j : ℕ) :
    MeasurableSet {X : OrdinaryForest | X j ∈ ordinaryReachesHeight L} :=
  (show Measurable (fun X : OrdinaryForest ↦ X j) from measurable_pi_apply j)
    (measurable_ordinaryReachesHeight L)

private theorem measurable_survivingChild (L j : ℕ) : MeasurableSet (survivingChild L j) :=
  (measurableSet_lt measurable_const measurable_forest_root_degree).inter
    (measurable_reachesHeight_coord L (j+1))

private theorem assemble_reaches_succ (L : ℕ) (X : OrdinaryForest) :
    assembleOrdinary X ∈ ordinaryReachesHeight (L+1) ↔ ∃ j : ℕ, X ∈ survivingChild L j := by
  constructor
  · rintro ⟨⟨w, hw⟩, hmem⟩
    cases w with
    | nil => simp at hw
    | cons j w =>
      have ⟨hj, ht⟩ := (cons_mem_ordinary (assembleOrdinary X) j w).mp hmem
      exact ⟨j, hj, ⟨⟨w, by simpa using hw⟩, ht⟩⟩
  · rintro ⟨j, hj, ⟨w, hw⟩⟩
    exact ⟨consGeneration L (j, w), (cons_mem_ordinary (assembleOrdinary X) j w.val).mpr ⟨hj, hw⟩⟩

private theorem survivingChild_mass_sum (p : CriticalOffspring) (L : ℕ) :
    (∑' j, BranchingProcess.fieldMeasure (ordinaryLaw p) (survivingChild L j)) =
      ordinaryLaw p (ordinaryReachesHeight L) := by
  let F := ordinaryReachesHeight L
  let I (c : OffspringField) := F.indicator (1 : OffspringField → ℝ≥0∞) c
  have hI : Measurable I := measurable_one.indicator (measurable_ordinaryReachesHeight L)
  have hchild (j : ℕ) : BranchingProcess.fieldMeasure (ordinaryLaw p) (survivingChild L j) =
      (∫⁻ c, degreeIndicator j c ∂ordinaryLaw p) * ordinaryLaw p F := by
    rw [← lintegral_indicator_one (measurable_survivingChild L j)]
    have he (X : OrdinaryForest) :
        (survivingChild L j).indicator (1 : OrdinaryForest → ℝ≥0∞) X =
          degreeIndicator j (X 0) * I (X (j+1)) := by
      by_cases h : j < X 0 [] <;> simp [survivingChild, degreeIndicator, I, F, Set.indicator_apply, h]
    simp_rw [he]
    rw [lintegral_two_coords (ordinaryLaw p) (Nat.zero_ne_add_one j) (measurable_degreeIndicator j) hI]
    congr 1
    exact lintegral_indicator_one (measurable_ordinaryReachesHeight L)
  simp_rw [hchild, ENNReal.tsum_mul_right, lintegral_sum_degreeIndicators, one_mul]
  rfl

private def heightFork (L k : ℕ) : Set OrdinaryForest :=
  {X | X 0 [] = k ∧ X 1 ∈ ordinaryReachesHeight L ∧ X 2 ∈ ordinaryReachesHeight L}

private theorem measurable_heightFork (L k : ℕ) : MeasurableSet (heightFork L k) :=
  (measurableSet_eq_fun measurable_forest_root_degree measurable_const).inter
    ((measurable_reachesHeight_coord L 1).inter (measurable_reachesHeight_coord L 2))

private theorem heightFork_mass (p : CriticalOffspring) (L k : ℕ) :
    BranchingProcess.fieldMeasure (ordinaryLaw p) (heightFork L k) =
      p.μ k * (ordinaryLaw p (ordinaryReachesHeight L))^2 := by
  let A := {c : OffspringField | c [] = k}
  let F := ordinaryReachesHeight L
  let t (i : ℕ) := if i = 0 then A else F
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hpi : heightFork L k = Set.pi (↑({0,1,2} : Finset ℕ)) t := by
    ext X
    simp [heightFork, t, A, F]
  rw [hpi, BranchingProcess.fieldMeasure, Measure.infinitePi_pi]
  · have ha : ordinaryLaw p A = p.μ k :=
      (BranchingProcess.coord_law p.μ.toMeasure [] (measurableSet_singleton k)).trans
        (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _))
    simp [t, ha, F, pow_two]
  · intro i _
    by_cases hi : i = 0 <;> simp [t, hi, hA, F, measurable_ordinaryReachesHeight]

/-- Two surviving children in a family of a fixed admissible size give the
quadratic correction to the mean-one bound for the next generation. -/
private theorem height_mass_succ (p : CriticalOffspring) (L k : ℕ) (hk : 2 ≤ k) :
    ordinaryLaw p (ordinaryReachesHeight (L+1)) +
      p.μ k * (ordinaryLaw p (ordinaryReachesHeight L))^2 ≤
      ordinaryLaw p (ordinaryReachesHeight L) := by
  let M := BranchingProcess.fieldMeasure (ι := ℕ) (ordinaryLaw p)
  let S := assembleOrdinary ⁻¹' ordinaryReachesHeight (L+1)
  let I (E : Set OrdinaryForest) := E.indicator (1 : OrdinaryForest → ℝ≥0∞)
  have hS : MeasurableSet S := (assembleOrdinary_preserving p).measurable (measurable_ordinaryReachesHeight _)
  have hpoint (X : OrdinaryForest) : I S X + I (heightFork L k) X ≤ ∑' j, I (survivingChild L j) X := by
    by_cases hf : X ∈ heightFork L k
    · have hx := hf
      obtain ⟨hdeg, h₀, h₁⟩ := hx
      have h0 : X ∈ survivingChild L 0 := ⟨by omega, h₀⟩
      have h1 : X ∈ survivingChild L 1 := ⟨by omega, h₁⟩
      calc
        _ ≤ 1+1 := add_le_add (by by_cases hs : X ∈ S <;> simp [I, hs]) (by simp [I, hf])
        _ = ∑ j ∈ ({0,1} : Finset ℕ), I (survivingChild L j) X := by simp [I, h0, h1]
        _ ≤ _ := ENNReal.sum_le_tsum _
    · by_cases hs : X ∈ S
      · obtain ⟨j, hj⟩ := (assemble_reaches_succ L X).mp hs
        simpa only [I, Set.indicator_of_notMem hf, Set.indicator_of_mem hs, Set.indicator_of_mem hj,
          Pi.one_apply, add_zero] using
          ENNReal.le_tsum (f := fun j ↦ I (survivingChild L j) X) j
      · simp [I, hf, hs]
  have hint := lintegral_mono (μ := M) hpoint
  change (∫⁻ X, I S X + I (heightFork L k) X ∂M) ≤ _ at hint
  rw [lintegral_add_left (measurable_one.indicator hS),
    lintegral_tsum (fun j ↦ (measurable_one.indicator (measurable_survivingChild L j)).aemeasurable)] at hint
  simp only [I, lintegral_indicator_one hS, lintegral_indicator_one (measurable_heightFork L k),
    lintegral_indicator_one (measurable_survivingChild L _)] at hint
  rw [show M S = ordinaryLaw p (ordinaryReachesHeight (L+1)) from
    (assembleOrdinary_preserving p).measure_preimage (measurable_ordinaryReachesHeight _).nullMeasurableSet,
    show M (heightFork L k) = _ from heightFork_mass p L k,
    survivingChild_mass_sum] at hint
  exact hint

/-- The height estimate used at line 1945 follows from the critical offspring
law and a positive probability of a family with at least two children. -/
theorem athreyaNeyHeightTail_proved (p : CriticalOffspring) : AthreyaNeyHeightTail p := by
  obtain ⟨k, hk, hmass⟩ := Colonies.exists_bud_offspring_count p
  let c := (p.μ k).toReal
  have hc : 0 < c := ENNReal.toReal_pos hmass.ne' (p.μ.apply_ne_top k)
  let q (L : ℕ) := (ordinaryLaw p (ordinaryReachesHeight L)).toReal
  have hq (L : ℕ) : 0 ≤ q L := ENNReal.toReal_nonneg
  have hrec (L : ℕ) : q (L+1) + c*(q L)^2 ≤ q L := by
    have hr := ENNReal.toReal_mono (measure_ne_top (ordinaryLaw p) (ordinaryReachesHeight L))
      (height_mass_succ p L k hk)
    simpa only [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top (p.μ.apply_ne_top k) (ENNReal.pow_ne_top (measure_ne_top _ _))),
      ENNReal.toReal_mul, ENNReal.toReal_pow, q, c] using hr
  have hstep (L : ℕ) : q (L+1) ≤ q L / (1+c*q L) := by
    have hcq : 0 ≤ c*q L := mul_nonneg hc.le (hq L)
    have hmono : q (L+1) ≤ q L := by nlinarith [hrec L, mul_nonneg hc.le (sq_nonneg (q L))]
    apply (le_div_iff₀ (by linarith)).mpr
    calc
      q (L+1) * (1+c*q L) = q (L+1) + (c*q L) * q (L+1) := by ring
      _ ≤ q (L+1) + (c*q L) * q L :=
        add_le_add_right (mul_le_mul_of_nonneg_left hmono hcq) _
      _ ≤ q L := by nlinarith only [hrec L]
  have hdecay (L : ℕ) : q L ≤ 1 / (1+c*(L : ℝ)) := by
    induction L with
    | zero =>
      have h : ordinaryLaw p (ordinaryReachesHeight 0) ≤ 1 := by
        simpa only [measure_univ] using
          (measure_mono (μ := ordinaryLaw p) (Set.subset_univ (ordinaryReachesHeight 0)))
      simpa [q] using ENNReal.toReal_mono ENNReal.one_ne_top h
    | succ L ih =>
      let D : ℝ := 1+c*(L : ℝ)
      have hD : 0 < D := by dsimp [D]; positivity
      have h₁ : 0 < 1+c*q L := by positivity
      have h₂ : 0 < 1+c*(1/D) := by positivity
      calc
        _ ≤ q L / (1+c*q L) := hstep L
        _ ≤ (1/D) / (1+c*(1/D)) := by
          apply (div_le_div_iff₀ h₁ h₂).mpr
          nlinarith only [ih]
        _ = _ := by
          have hDL : 1+c*((L+1 : ℕ) : ℝ) = D+c := by push_cast; unfold D; ring
          rw [hDL]
          field_simp
  refine ⟨ENNReal.ofReal (1/c), ENNReal.ofReal_lt_top, fun L hL ↦ ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ordinaryLaw p) (ordinaryReachesHeight L)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hL']
  apply ENNReal.ofReal_le_ofReal
  calc
    q L ≤ 1 / (1+c*(L : ℝ)) := hdecay L
    _ ≤ 1 / (c*(L : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hc hL') (by linarith)
    _ = (1/c) / (L : ℝ) := by field_simp

/-- Lemma 5.9 for the original spatial contact process. The cutoff is uniform
in the spine index. -/
theorem contactsGrowLinearly_proved (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d) :
    ContactsGrowLinearly (spatialLaw p d) contactCount :=
  contactsGrowLinearly_of_heightTail p d hd (athreyaNeyHeightTail_proved p)

#print axioms contactsGrowLinearly_proved

end BRW
