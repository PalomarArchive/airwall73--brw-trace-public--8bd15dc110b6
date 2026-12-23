module

public import BRW.FiveUpstreamStatements
public import BRW.MeanOccupation
public import BRW.Bush
public import BRW.RecurrenceColonyWeights
public import LatticeProb.Graph.Zd
public import LatticeProb.Network.Dirichlet
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Occupation beside a missing bond

The proof bounds signed occupation moments by truncating both the trees off the
spine and the number of spine particles. Reindexing the independent fields gives
the product law conditional on the spatial spine. The signs then recover the
squared occupation sum.

The Green potential of the doubled cube adds a nonnegative term to the
supersolution. A quadratic comparison bounds it below on the original cube
and the lattice maximum principle extends the signed potential bound off that cube.
-/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace BRW.Five

/-! ### The ordinary tree and the visiting estimate -/

abbrev OrdinarySample := OffspringField × StepField 5

def ordinarySpatialLaw (p : CriticalOffspring) : Measure OrdinarySample :=
  (ordinaryLaw p).prod (edgeStepLaw 5)

instance ordinarySpatialProbability (p : CriticalOffspring) :
    IsProbabilityMeasure (ordinarySpatialLaw p) :=
  inferInstanceAs (IsProbabilityMeasure ((ordinaryLaw p).prod (edgeStepLaw 5)))

def crosses (b e x y : Site 5) : Prop :=
  (x = b ∧ y = e) ∨ (x = e ∧ y = b)

def avoids (b e y : Site 5) : Set OrdinarySample :=
  {X | ∀ (w : List ℕ) (j : ℕ), w ++ [j] ∈ ordinaryTree X.1 →
    ¬ crosses b e (position y X.2 w) (position y X.2 (w ++ [j]))}

private theorem measurableSet_ordinary_address (w : List ℕ) :
    MeasurableSet {c : OffspringField | w ∈ ordinaryTree c} := by
  change MeasurableSet {c : OffspringField | ∀ i : Fin w.length, w[i] < c (w.take i)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply _)

private theorem measurableSet_crosses {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → Site 5}
    (hx : Measurable x) (hy : Measurable y) (b e : Site 5) :
    MeasurableSet {ω | crosses b e (x ω) (y ω)} :=
  ((measurableSet_eq_fun hx measurable_const).inter
    (measurableSet_eq_fun hy measurable_const)).union
  ((measurableSet_eq_fun hx measurable_const).inter
    (measurableSet_eq_fun hy measurable_const))

private theorem measurableSet_avoids (b e y : Site 5) : MeasurableSet (avoids b e y) := by
  have hs : avoids b e y = ⋂ w : List ℕ, ⋂ j : ℕ,
    ({X : OrdinarySample | w ++ [j] ∈ ordinaryTree X.1} ∩
      {X | crosses b e (position y X.2 w) (position y X.2 (w ++ [j]))})ᶜ := by
    ext X
    simp [avoids, not_and]
  rw [hs]
  exact .iInter fun w ↦ .iInter fun j ↦
    ((measurable_fst (measurableSet_ordinary_address (w ++ [j]))).inter
      (measurableSet_crosses ((measurable_position y w).comp measurable_snd)
        ((measurable_position y (w ++ [j])).comp measurable_snd) b e)).compl

/-- The ordinary-tree probability of avoiding the bond with endpoints `b` and `e`. -/
def ordinaryBondAvoidance (p : CriticalOffspring) (b e y : Site 5) : ℝ :=
  (ordinarySpatialLaw p (avoids b e y)).toReal

def bondAverage (b e : Site 5) (f : Site 5 → ℝ) (y : Site 5) : ℝ :=
  (∑ d : Dir 5, if crosses b e y (y + dirVec d) then 0 else f (y + dirVec d)) / 10

/-- The probability that an independent first step and its ordinary subtree avoid the bond. -/
def childBondAvoidance (p : CriticalOffspring) (b e : Site 5) : Site 5 → ℝ :=
  bondAverage b e (ordinaryBondAvoidance p b e)

def occupationWeight (z : Site 5) (R : ℝ) (y : Site 5) : ℝ :=
  (1 + dist y z / R)⁻¹ ^ 3

/-- The single-child deficit supplied by the visiting estimate in
`critical_brw.tex`, lines 959–966. The constant may depend on the offspring law. -/
def ZhuVisitBondDeficit (p : CriticalOffspring) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (z b e : Site 5) (R : ℝ), 1 ≤ R →
    (lattice 5).Adj b e → b ∈ latticeCube z R → e ∈ latticeCube z R →
    ∀ y : Site 5, c * occupationWeight z R y / R ^ 3 ≤ 1 - childBondAvoidance p b e y

private theorem ordinaryBondAvoidance_mem_Icc (p : CriticalOffspring) (b e y : Site 5) :
    ordinaryBondAvoidance p b e y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa [ordinaryBondAvoidance] using (ENNReal.toReal_mono ENNReal.one_ne_top
    (show ordinarySpatialLaw p (avoids b e y) ≤ 1 by
      simpa using (measure_mono (μ := ordinarySpatialLaw p) (Set.subset_univ (avoids b e y)))))

private theorem bondAverage_mono (b e : Site 5) {f g : Site 5 → ℝ} (h : f ≤ g) (y : Site 5) :
    bondAverage b e f y ≤ bondAverage b e g y := by
  unfold bondAverage
  gcongr with d _
  split_ifs <;> [rfl; exact h _]

private theorem bondAverage_add (b e : Site 5) (f g : Site 5 → ℝ) (y : Site 5) :
    bondAverage b e (fun x ↦ f x + g x) y = bondAverage b e f y + bondAverage b e g y := by
  simp only [bondAverage, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private theorem bondAverage_le_walk (b e : Site 5) {f : Site 5 → ℝ} (hf : 0 ≤ f) (y : Site 5) :
    bondAverage b e f y ≤ walkOp f y := by
  rw [walkOp_eq_sum_dir]
  norm_num [bondAverage]
  gcongr with d _
  split_ifs <;> [exact hf _; rfl]

private theorem childBondAvoidance_mem_Icc (p : CriticalOffspring) (b e y : Site 5) :
    childBondAvoidance p b e y ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · have h := bondAverage_mono b e (fun q ↦ (ordinaryBondAvoidance_mem_Icc p b e q).1) y
    simpa [bondAverage, childBondAvoidance] using h
  · calc
      _ ≤ walkOp (ordinaryBondAvoidance p b e) y :=
        bondAverage_le_walk b e (fun q ↦ (ordinaryBondAvoidance_mem_Icc p b e q).1) y
      _ ≤ 1 := by
        rw [walkOp_eq_sum_dir]
        norm_num only [Nat.cast_ofNat]
        apply (div_le_iff₀ (by norm_num)).2
        calc
          _ ≤ ∑ _d : Dir 5, (1 : ℝ) :=
            Finset.sum_le_sum fun d _ ↦ (ordinaryBondAvoidance_mem_Icc p b e _).2
          _ = _ := by norm_num [Dir, Fintype.card_prod]

/-! ### The ordinary-tree moment recursion -/

private theorem readField_preserving {I J A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : I → J) (hf : Function.Injective f) :
    MeasurePreserving (fun X : J → A ↦ fun i ↦ X (f i))
      (BranchingProcess.fieldMeasure μ) (BranchingProcess.fieldMeasure μ) :=
  ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (f i),
    Measure.map_infinitePi_infinitePi_of_inj hf⟩

private theorem splitField_preserving {I J K A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : I ⊕ J → K) (hf : Function.Injective f) :
    MeasurePreserving (fun X : K → A ↦ ((fun i : I ↦ X (f (.inl i))),
      (fun j : J ↦ X (f (.inr j)))))
      (BranchingProcess.fieldMeasure μ)
      ((BranchingProcess.fieldMeasure μ).prod (BranchingProcess.fieldMeasure μ)) := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ A)
  have he : MeasurePreserving E.symm
      ((BranchingProcess.fieldMeasure (ι := I) μ).prod (BranchingProcess.fieldMeasure (ι := J) μ))
      (BranchingProcess.fieldMeasure μ) := by
    refine ⟨E.symm.measurable, ?_⟩
    change ((Measure.infinitePi (fun _ : I ↦ μ)).prod (Measure.infinitePi (fun _ : J ↦ μ))).map
      E.symm = Measure.infinitePi (fun _ : I ⊕ J ↦ μ)
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hpre : E.symm ⁻¹' Set.pi (↑s) t =
        (Set.pi (↑s.toLeft) fun i ↦ t (.inl i)) ×ˢ (Set.pi (↑s.toRight) fun j ↦ t (.inr j)) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        Finset.mem_toLeft, Finset.mem_toRight]
      constructor
      · intro h
        exact ⟨fun i hi ↦ h (.inl i) hi, fun j hj ↦ h (.inr j) hj⟩
      · rintro ⟨hl, hr⟩ (i | j) hi
        · exact hl i hi
        · exact hr j hi
    rw [Measure.map_apply E.symm.measurable (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i),
      hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ ↦ ht (.inl i)),
      Measure.infinitePi_pi _ (fun j _ ↦ ht (.inr j)),
      ← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]
    simp
  exact (he.symm E.symm).comp (readField_preserving μ f hf)

private theorem readBlocks_preserving {I J K A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : I × J → K) (hf : Function.Injective f) :
    MeasurePreserving (fun X : K → A ↦ fun i j ↦ X (f (i,j)))
      (BranchingProcess.fieldMeasure μ)
      (BranchingProcess.fieldMeasure (BranchingProcess.fieldMeasure μ)) :=
  (show MeasurePreserving (MeasurableEquiv.curry I J A)
      (BranchingProcess.fieldMeasure μ)
      (BranchingProcess.fieldMeasure (BranchingProcess.fieldMeasure μ)) from
    ⟨(MeasurableEquiv.curry _ _ _).measurable, Measure.infinitePi_map_curry (fun _ _ ↦ μ)⟩).comp
    (readField_preserving μ f hf)

abbrev ForestSample (I : Type*) := (I → OffspringField) × (I → StepField 5)

private def forestLaw (p : CriticalOffspring) (I : Type*) : Measure (ForestSample I) :=
  (BranchingProcess.fieldMeasure (ordinaryLaw p)).prod
    (BranchingProcess.fieldMeasure (edgeStepLaw 5))

private instance forestProbability (p : CriticalOffspring) (I : Type*) :
    IsProbabilityMeasure (forestLaw p I) := by
  unfold forestLaw
  infer_instance

private theorem lintegral_forest_prod {I : Type*} (p : CriticalOffspring) (S : Finset I)
    (F : I → OrdinarySample → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ X, ∏ i ∈ S, F i (X.1 i, X.2 i) ∂forestLaw p I) =
      ∏ i ∈ S, ∫⁻ X, F i X ∂ordinarySpatialLaw p := by
  change (∫⁻ X, (∏ i ∈ S, F i (X.1 i, X.2 i))
    ∂(BranchingProcess.fieldMeasure (ordinaryLaw p)).prod
      (BranchingProcess.fieldMeasure (edgeStepLaw 5))) = _
  have hprod : Measurable (fun X : ForestSample I ↦ ∏ i ∈ S, F i (X.1 i, X.2 i)) :=
    S.measurable_prod (fun i _ ↦ (hF i).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)))
  rw [lintegral_prod _ hprod.aemeasurable]
  have hi (c : I → OffspringField) :
      (∫⁻ X, ∏ i ∈ S, F i (c i, X i) ∂BranchingProcess.fieldMeasure (edgeStepLaw 5)) =
        ∏ i ∈ S, ∫⁻ X, F i (c i, X) ∂edgeStepLaw 5 := by
    let g (i : I) (δ : StepField 5) := F i (c i, δ)
    have hg (i : I) : Measurable (g i) := (hF i).comp (measurable_const.prodMk measurable_id)
    change (∫⁻ X, ∏ i ∈ S, (g i ∘ BranchingProcess.coord i) X
      ∂BranchingProcess.fieldMeasure (edgeStepLaw 5)) = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun S _
      ((BranchingProcess.coord_iIndepFun (ι := I) (edgeStepLaw 5)).comp g hg)
      (fun i ↦ (hg i).comp (measurable_pi_apply i))]
    exact Finset.prod_congr rfl fun i _ ↦
      (show MeasurePreserving (BranchingProcess.coord i)
        (BranchingProcess.fieldMeasure (edgeStepLaw 5)) (edgeStepLaw 5) from
        ⟨measurable_pi_apply i, BranchingProcess.map_coord _ _⟩).lintegral_comp (hg i)
  simp_rw [hi]
  let g (i : I) (c : OffspringField) := ∫⁻ X, F i (c,X) ∂edgeStepLaw 5
  have hg (i : I) : Measurable (g i) := (hF i).lintegral_prod_right'
  change (∫⁻ X, ∏ i ∈ S, (g i ∘ BranchingProcess.coord i) X
    ∂BranchingProcess.fieldMeasure (ordinaryLaw p)) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S _
    ((BranchingProcess.coord_iIndepFun (ι := I) (ordinaryLaw p)).comp g hg)
    (fun i ↦ (hg i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  change (∫⁻ X, g i (BranchingProcess.coord i X) ∂BranchingProcess.fieldMeasure (ordinaryLaw p)) = _
  rw [(show MeasurePreserving (BranchingProcess.coord i)
    (BranchingProcess.fieldMeasure (ordinaryLaw p)) (ordinaryLaw p) from
    ⟨measurable_pi_apply i, BranchingProcess.map_coord _ _⟩).lintegral_comp (hg i),
    ordinarySpatialLaw, lintegral_prod _ (hF i).aemeasurable]

def subtree (X : OrdinarySample) (j : ℕ) : OrdinarySample :=
  (fun w ↦ X.1 (j :: w), fun w ↦ X.2 (j :: w))

private theorem measurable_subtree (j : ℕ) : Measurable (fun X : OrdinarySample ↦ subtree X j) :=
  (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)

private theorem cons_mem_ordinary (c : OffspringField) (j : ℕ) (w : List ℕ) :
    j :: w ∈ ordinaryTree c ↔ j < c [] ∧ w ∈ ordinaryTree (fun t ↦ c (j :: t)) := by
  induction w using List.reverseRecOn with
  | nil => simpa using child_mem_ordinaryTree c [] j
  | append_singleton w i ih =>
    change (j :: w) ++ [i] ∈ ordinaryTree c ↔ _
    rw [child_mem_ordinaryTree, child_mem_ordinaryTree, ih]
    tauto

private theorem position_append (y : Site 5) (δ : StepField 5) (v w : List ℕ) :
    position y δ (v ++ w) = position (position y δ v) (fun u ↦ δ (v ++ u)) w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih => simp [← List.append_assoc, ih]

@[simp] private theorem position_singleton (y : Site 5) (δ : StepField 5) (j : ℕ) :
    position y δ [j] = y + dirVec (δ [j]) := by
  simpa only [List.nil_append, position_nil] using position_child y δ [] j

private theorem avoids_iff_children (b e y : Site 5) (X : OrdinarySample) :
    X ∈ avoids b e y ↔ ∀ j < X.1 [], let x := y + dirVec (X.2 [j])
      ¬ crosses b e y x ∧ subtree X j ∈ avoids b e x := by
  constructor
  · intro h j hj
    have ha : [j] ∈ ordinaryTree X.1 := (child_mem_ordinaryTree _ [] j).mpr ⟨by simp, hj⟩
    refine ⟨by simpa using h [] j ha, ?_⟩
    intro w k hw
    have hm := (cons_mem_ordinary X.1 j (w ++ [k])).mpr ⟨hj, hw⟩
    have hp (t : List ℕ) : position y X.2 (j :: t) =
        position (y + dirVec (X.2 [j])) (subtree X j).2 t := by
      simpa [subtree] using position_append y X.2 [j] t
    simpa only [← hp w, ← hp (w ++ [k]), List.cons_append] using h (j :: w) k hm
  · intro h w k hw
    cases w with
    | nil =>
      have hk := ((child_mem_ordinaryTree X.1 [] k).mp hw).2
      simpa using (h k hk).1
    | cons j w =>
      have hm := (cons_mem_ordinary X.1 j (w ++ [k])).mp hw
      have hp (t : List ℕ) : position y X.2 (j :: t) =
          position (y + dirVec (X.2 [j])) (subtree X j).2 t := by
        simpa [subtree] using position_append y X.2 [j] t
      simpa only [← hp w, ← hp (w ++ [k]), List.cons_append] using (h j hm.1).2 w k hm.2

def score (T : Set (List ℕ)) (pos : List ℕ → Site 5) (Q : Finset (Site 5))
    (γ : Site 5 → ℝ) : ℝ :=
  ∑ x ∈ Q, γ x * (localTime T pos x).toReal

def ordinaryScore (b e y : Site 5) (Q : Finset (Site 5)) (γ : Site 5 → ℝ)
    (n : ℕ) (X : OrdinarySample) : ℝ≥0∞ :=
  if X ∈ avoids b e y then ENNReal.ofReal (Real.exp
    (score {w | w ∈ ordinaryTree X.1 ∧ w.length < n} (position y X.2) Q γ)) else 0

private theorem measurable_ordinaryScore (b e y : Site 5) (Q : Finset (Site 5))
    (γ : Site 5 → ℝ) (n : ℕ) : Measurable (ordinaryScore b e y Q γ n) := by
  apply Measurable.ite (measurableSet_avoids b e y) _ measurable_const
  apply Measurable.ennreal_ofReal
  apply Measurable.exp
  apply Finset.measurable_sum
  intro x _
  apply Measurable.const_mul
  apply Measurable.ennreal_toReal
  apply Measurable.tsum
  intro w
  have hn : MeasurableSet {X : OrdinarySample | w.length < n} := by
    by_cases h : w.length < n <;> simp [h]
  have he : MeasurableSet {X : OrdinarySample |
      w ∈ {w | w ∈ ordinaryTree X.1 ∧ w.length < n} ∧ position y X.2 w = x} :=
    ((measurable_fst (measurableSet_ordinary_address w)).inter hn).inter
    (measurableSet_eq_fun ((measurable_position y w).comp measurable_snd) measurable_const)
  have hm := (measurable_one : Measurable (1 : OrdinarySample → ℝ≥0∞)).indicator he
  convert hm using 1
  ext X
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> rfl

private theorem ordinaryScore_zero (b e y : Site 5) (Q : Finset (Site 5))
    (γ : Site 5 → ℝ) (X : OrdinarySample) :
    ordinaryScore b e y Q γ 0 X = if X ∈ avoids b e y then 1 else 0 := by
  simp [ordinaryScore, score, localTime]

theorem finite_depth (c : OffspringField) (n : ℕ) :
    {w : List ℕ | w ∈ ordinaryTree c ∧ w.length < n}.Finite := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    let t (j : ℕ) := {w : List ℕ | w ∈ ordinaryTree (fun w ↦ c (j :: w)) ∧ w.length < n}
    have hf (j : ℕ) : (List.cons j '' t j).Finite := (ih _).image _
    refine (((Finset.range (c [])).finite_toSet.biUnion (fun j _ ↦ hf j)).insert []).subset ?_
    rintro (_ | ⟨j,w⟩) hw
    · exact Set.mem_insert _ _
    · obtain ⟨⟨hj, ht⟩, hlen⟩ := And.imp_left ((cons_mem_ordinary c j w).mp) hw
      exact Set.mem_insert_of_mem _ (Set.mem_biUnion (Finset.mem_range.mpr hj)
        ⟨w, ⟨ht, by simpa using hlen⟩, rfl⟩)

private theorem localTime_eq_card (T : Set (List ℕ)) (pos : List ℕ → Site 5) (x : Site 5)
    (h : {w | w ∈ T ∧ pos w = x}.Finite) :
    localTime T pos x = (h.toFinset.card : ℝ≥0∞) := by
  unfold localTime
  rw [tsum_eq_sum (s := h.toFinset)]
  · exact (Finset.sum_congr rfl fun w hw ↦ ite_eq_left (h.mem_toFinset.mp hw)).trans (by simp)
  · intro w hw
    exact ite_eq_right (fun hm ↦ hw (h.mem_toFinset.mpr hm))

private theorem localTime_ne_top_of_finite {T : Set (List ℕ)} (hT : T.Finite)
    (pos : List ℕ → Site 5) (x : Site 5) : localTime T pos x ≠ ∞ := by
  rw [localTime_eq_card T pos x (hT.subset fun _ h ↦ h.1)]
  exact ENNReal.natCast_ne_top _

def listAtRoot : Unit ⊕ (ℕ × List ℕ) ≃ List ℕ where
  toFun
    | .inl _ => []
    | .inr (j, w) => j :: w
  invFun
    | [] => .inl ()
    | j :: w => .inr (j, w)
  left_inv := by rintro (_ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

private theorem tsum_root_split {I : Type*} (f : Unit ⊕ I → ℝ≥0∞) :
    ∑' j, f j = f (.inl ()) + ∑' i, f (.inr i) := by
  rw [ENNReal.tsum_eq_add_tsum_ite (.inl ())]
  congr 1
  let a : I → Unit ⊕ I := Sum.inr
  let E := Equiv.ofInjective a Sum.inr_injective
  change _ = ∑' i : I, f (E i).val
  rw [E.tsum_eq (fun j : Set.range a ↦ f j.val)]
  rw [tsum_subtype]
  apply tsum_congr
  rintro (_ | _) <;> simp [a, Set.indicator]

private theorem localTime_ordinary_succ (X : OrdinarySample) (y x : Site 5) (n : ℕ) :
    localTime {w | w ∈ ordinaryTree X.1 ∧ w.length < n+1} (position y X.2) x =
      (if y = x then 1 else 0) +
        ∑ j ∈ Finset.range (X.1 []), localTime
          {w | w ∈ ordinaryTree (subtree X j).1 ∧ w.length < n}
          (position (y + dirVec (X.2 [j])) (subtree X j).2) x := by
  unfold localTime
  rw [← listAtRoot.tsum_eq, tsum_root_split, ENNReal.tsum_prod']
  simp only [show listAtRoot (.inl ()) = [] from rfl,
    show ∀ j w, listAtRoot (.inr (j,w)) = j :: w from fun _ _ ↦ rfl,
    root_mem_ordinaryTree, Set.mem_ofPred_eq, List.length_nil, Nat.zero_lt_succ,
    position_nil, true_and]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (X.1 []))]
  · apply Finset.sum_congr rfl
    intro j hj
    apply tsum_congr
    intro w
    have hpos := position_append y X.2 [j] w
    simp only [List.singleton_append, position_singleton] at hpos
    simp [cons_mem_ordinary, Finset.mem_range.mp hj, hpos, subtree]
    by_cases he : ((w ∈ ordinaryTree fun t ↦ X.1 (j :: t)) ∧ w.length < n) ∧
        position (y + dirVec (X.2 [j])) (fun u ↦ X.2 (j :: u)) w = x <;> simp [he]
  · intro j hj
    have hj' := Finset.mem_range.not.mp hj
    simp [cons_mem_ordinary, hj']

private theorem score_ordinary_succ (X : OrdinarySample) (y : Site 5) (Q : Finset (Site 5))
    (γ : Site 5 → ℝ) (n : ℕ) (hγ : ∀ x ∉ Q, γ x = 0) :
    score {w | w ∈ ordinaryTree X.1 ∧ w.length < n+1} (position y X.2) Q γ =
      γ y + ∑ j ∈ Finset.range (X.1 []),
        score {w | w ∈ ordinaryTree (subtree X j).1 ∧ w.length < n}
          (position (y + dirVec (X.2 [j])) (subtree X j).2) Q γ := by
  let L (j : ℕ) (x : Site 5) := localTime
    {w | w ∈ ordinaryTree (subtree X j).1 ∧ w.length < n}
    (position (y + dirVec (X.2 [j])) (subtree X j).2) x
  have htop j x : L j x ≠ ∞ := localTime_ne_top_of_finite (finite_depth _ _) _ _
  have hroot x : (if y = x then (1 : ℝ≥0∞) else 0) ≠ ∞ := by split_ifs <;> simp
  have hreal (x : Site 5) :
      (localTime {w | w ∈ ordinaryTree X.1 ∧ w.length < n+1} (position y X.2) x).toReal =
        (if y = x then 1 else 0) + ∑ j ∈ Finset.range (X.1 []), (L j x).toReal := by
    rw [localTime_ordinary_succ, ENNReal.toReal_add (hroot x)
      (ENNReal.sum_ne_top.mpr (fun j _ ↦ htop j x)), ENNReal.toReal_sum (fun j _ ↦ htop j x)]
    split_ifs <;> rfl
  unfold score
  simp_rw [hreal, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Q) (t := Finset.range (X.1 []))]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, eq_comm (a := y), Finset.sum_ite_eq']
  split_ifs with hy
  · rfl
  · exact (hγ y hy).symm

def childScore (b e y : Site 5) (F : Site 5 → OrdinarySample → ℝ≥0∞)
    (X : OrdinarySample) : ℝ≥0∞ :=
  let x := y + dirVec (X.2 [])
  if crosses b e y x then 0 else F x X

private theorem measurable_childScore (b e y : Site 5) (F : Site 5 → OrdinarySample → ℝ≥0∞)
    (hF : ∀ x, Measurable (F x)) : Measurable (childScore b e y F) := by
  let x (X : OrdinarySample) := y + dirVec (X.2 [])
  have hx : Measurable x := measurable_const.add
    ((measurable_of_countable (f := dirVec)).comp ((measurable_pi_apply []).comp measurable_snd))
  apply Measurable.ite (measurableSet_crosses measurable_const hx b e) measurable_const
  exact (measurable_from_prod_countable_right (f := fun q : Site 5 × OrdinarySample ↦ F q.1 q.2)
    (fun w ↦ hF w)).comp
    (hx.prodMk measurable_id)

private theorem ordinaryScore_succ (b e y : Site 5) (Q : Finset (Site 5)) (γ : Site 5 → ℝ)
    (n : ℕ) (X : OrdinarySample) (hγ : ∀ x ∉ Q, γ x = 0) :
    ordinaryScore b e y Q γ (n+1) X = ENNReal.ofReal (Real.exp (γ y)) *
      ∏ j ∈ Finset.range (X.1 []), childScore b e y
        (fun x ↦ ordinaryScore b e x Q γ n) (subtree X j) := by
  by_cases hX : X ∈ avoids b e y
  · rw [ordinaryScore, ite_eq_left hX, score_ordinary_succ X y Q γ n hγ,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hb, hchild⟩ := (avoids_iff_children b e y X).mp hX j (Finset.mem_range.mp hj)
    change _ = (if crosses b e y (y + dirVec (X.2 [j])) then 0 else
      ordinaryScore b e (y + dirVec (X.2 [j])) Q γ n (subtree X j))
    simp [ordinaryScore, hb, hchild]
  · have h := mt (avoids_iff_children b e y X).mpr hX
    simp only [not_forall, exists_prop] at h
    obtain ⟨j, hj, hc⟩ := h
    have hz : childScore b e y (fun x ↦ ordinaryScore b e x Q γ n) (subtree X j) = 0 := by
      change (if crosses b e y (y + dirVec (X.2 [j])) then 0 else
        ordinaryScore b e (y + dirVec (X.2 [j])) Q γ n (subtree X j)) = 0
      split_ifs with hb
      · rfl
      · exact ite_eq_right fun ha ↦ hc ⟨hb, ha⟩
    have hprod : (∏ k ∈ Finset.range (X.1 []), childScore b e y
        (fun x ↦ ordinaryScore b e x Q γ n) (subtree X k)) = 0 :=
      Finset.prod_eq_zero (f := fun k ↦ childScore b e y
        (fun x ↦ ordinaryScore b e x Q γ n) (subtree X k)) (Finset.mem_range.mpr hj) hz
    simp [ordinaryScore, hX, hprod]

private theorem ordinaryForest_preserving (p : CriticalOffspring) :
    MeasurePreserving (fun X : OrdinarySample ↦
      (X.1 [], ((fun j w ↦ X.1 (j :: w)), (fun j w ↦ X.2 (j :: w)))))
      (ordinarySpatialLaw p) (p.μ.toMeasure.prod (forestLaw p ℕ)) := by
  have hg := splitField_preserving p.μ.toMeasure listAtRoot listAtRoot.injective
  have hroot := measurePreserving_eval_infinitePi (fun _ : Unit ↦ p.μ.toMeasure) ()
  have hc : MeasurePreserving (MeasurableEquiv.curry ℕ (List ℕ) ℕ)
      (BranchingProcess.fieldMeasure (ι := ℕ × List ℕ) p.μ.toMeasure)
      (BranchingProcess.fieldMeasure (ι := ℕ) (ordinaryLaw p)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, Measure.infinitePi_map_curry (fun _ _ ↦ _)⟩
  have ht := readBlocks_preserving (stepLaw 5) (fun q : ℕ × List ℕ ↦ q.1 :: q.2)
    (fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)
  exact (measurePreserving_prodAssoc _ _ _).comp (((hroot.prod hc).comp hg).prod ht)

private theorem lintegral_ordinary_children (p : CriticalOffspring) (H : OrdinarySample → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ X, ∏ j ∈ Finset.range (X.1 []), H (subtree X j) ∂ordinarySpatialLaw p) =
      ∑' k : ℕ, p.μ k * (∫⁻ X, H X ∂ordinarySpatialLaw p) ^ k := by
  let F (k : ℕ) (X : ForestSample ℕ) := ∏ j ∈ Finset.range k, H (X.1 j, X.2 j)
  have hF (k : ℕ) : Measurable (F k) := (Finset.range k).measurable_prod
    (fun j _ ↦ hH.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)))
  have hm : Measurable (fun q : ℕ × ForestSample ℕ ↦ F q.1 q.2) :=
    measurable_from_prod_countable_right hF
  change (∫⁻ X, (fun q : ℕ × ForestSample ℕ ↦ F q.1 q.2)
    ((fun X : OrdinarySample ↦
      (X.1 [], ((fun j w ↦ X.1 (j :: w)), (fun j w ↦ X.2 (j :: w))))) X)
        ∂ordinarySpatialLaw p) = _
  rw [(ordinaryForest_preserving p).lintegral_comp hm, lintegral_prod _ hm.aemeasurable,
    lintegral_countable']
  apply tsum_congr
  intro k
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k), mul_comm]
  congr 1
  exact (lintegral_forest_prod p (Finset.range k) (fun _ ↦ H) (fun _ ↦ hH)).trans
    (by simp)

private theorem steps_ignoring_root (y : Site 5) {δ δ' : StepField 5}
    (h : ∀ w ≠ [], δ w = δ' w) (w : List ℕ) :
    position y δ w = position y δ' w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih => simp [ih, h]

private theorem avoids_ignoring_root (b e y : Site 5) (c : OffspringField) {δ δ' : StepField 5}
    (h : ∀ w ≠ [], δ w = δ' w) : (c,δ) ∈ avoids b e y ↔ (c,δ') ∈ avoids b e y := by
  simp only [avoids, Set.mem_ofPred_eq, steps_ignoring_root y h]

private theorem ordinaryScore_ignoring_root (b e y : Site 5) (Q : Finset (Site 5)) (γ : Site 5 → ℝ)
    (n : ℕ) (c : OffspringField) {δ δ' : StepField 5} (h : ∀ w ≠ [], δ w = δ' w) :
    ordinaryScore b e y Q γ n (c, δ) = ordinaryScore b e y Q γ n (c, δ') := by
  have hp : position y δ = position y δ' := funext (steps_ignoring_root y h)
  simp only [ordinaryScore, avoids_ignoring_root b e y c h, hp]

private theorem refreshRootDirection_preserving :
    MeasurePreserving (fun X : StepField 5 × Dir 5 ↦ Function.update X.1 [] X.2)
      ((edgeStepLaw 5).prod (stepLaw 5)) (edgeStepLaw 5) := by
  have hm : Measurable (fun X : StepField 5 × Dir 5 ↦ Function.update X.1 [] X.2) := by
    apply Measurable.of_eval
    intro w
    by_cases h : w = []
    · simpa [h] using (measurable_snd : Measurable (fun X : StepField 5 × Dir 5 ↦ X.2))
    · simpa [Function.update_of_ne h, Function.comp_def] using
        (measurable_pi_apply w).comp (measurable_fst (β := Dir 5))
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  have hpre : (fun X : StepField 5 × Dir 5 ↦ Function.update X.1 [] X.2) ⁻¹' Set.pi (↑s) t =
      (Set.pi (↑(s.erase [])) t) ×ˢ (if [] ∈ s then t [] else Set.univ) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun w hw ↦ by simpa [Function.update_of_ne hw.1] using h w hw.2, ?_⟩
      by_cases hs : [] ∈ s
      · simpa [hs] using h [] hs
      · simp [hs]
    · rintro ⟨h₁, h₂⟩ w hw
      by_cases he : w = []
      · subst w
        simpa [hw] using h₂
      · simpa [Function.update_of_ne he] using h₁ w ⟨he, hw⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ ↦ ht i)), hpre,
    Measure.prod_prod, edgeStepLaw, BranchingProcess.fieldMeasure,
    Measure.infinitePi_pi (fun _ ↦ stepLaw 5) (fun i _ ↦ ht i)]
  by_cases hs : [] ∈ s
  · simp only [hs, ite_true]
    exact Finset.prod_erase_mul _ (fun i ↦ (stepLaw 5) (t i)) hs
  · simp [hs]

def bondAverageENN (b e : Site 5) (f : Site 5 → ℝ≥0∞) (y : Site 5) : ℝ≥0∞ :=
  (∑ d : Dir 5, if crosses b e y (y + dirVec d) then 0 else f (y + dirVec d)) / 10

private theorem bondAverageENN_ofReal (b e : Site 5) {f : Site 5 → ℝ}
    (hf : 0 ≤ f) (y : Site 5) :
    bondAverageENN b e (fun x ↦ ENNReal.ofReal (f x)) y = ENNReal.ofReal (bondAverage b e f y) := by
  unfold bondAverageENN bondAverage
  rw [ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by split_ifs; exacts [le_rfl, hf _])]
  norm_num
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private theorem lintegral_childScore (p : CriticalOffspring) (b e y : Site 5)
    (F : Site 5 → OrdinarySample → ℝ≥0∞) (hF : ∀ x, Measurable (F x))
    (hroot : ∀ x c (δ δ' : StepField 5), (∀ w ≠ [], δ w = δ' w) → F x (c,δ) = F x (c,δ')) :
    (∫⁻ X, childScore b e y F X ∂ordinarySpatialLaw p) =
      bondAverageENN b e (fun x ↦ ∫⁻ X, F x X ∂ordinarySpatialLaw p) y := by
  let μ := ordinarySpatialLaw p
  let M := (stepLaw 5)
  let refresh (X : OrdinarySample × Dir 5) : OrdinarySample :=
    (X.1.1, Function.update X.1.2 [] X.2)
  have hr : MeasurePreserving refresh (μ.prod M) μ :=
    ((MeasurePreserving.id (ordinaryLaw p)).prod refreshRootDirection_preserving).comp
      (measurePreserving_prodAssoc _ _ _)
  have hf := measurable_childScore b e y F hF
  rw [← hr.lintegral_comp hf]
  have hfm : Measurable (fun q ↦ childScore b e y F (refresh q)) := hf.comp hr.measurable
  rw [lintegral_prod_symm _ hfm.aemeasurable, lintegral_countable', tsum_fintype]
  unfold bondAverageENN
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  have hdecomp (X : OrdinarySample) :
      childScore b e y F (refresh (X,d)) =
        if crosses b e y (y + dirVec d) then 0 else F (y + dirVec d) X := by
    simp only [childScore, refresh, Function.update_self]
    split_ifs with h
    · rfl
    · exact hroot _ _ _ _ (fun w hw ↦ Function.update_of_ne hw _ _)
  simp_rw [hdecomp]
  rw [stepLaw_singleton]
  split_ifs <;> simp [μ]

private def generatingENN (p : CriticalOffspring) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, p.μ k * t ^ k

private theorem generatingENN_mono (p : CriticalOffspring) : Monotone (generatingENN p) := by
  intro s t h
  apply ENNReal.tsum_le_tsum
  intro k
  gcongr

def ordinaryMoment (p : CriticalOffspring) (b e y : Site 5)
    (Q : Finset (Site 5)) (γ : Site 5 → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ X, ordinaryScore b e y Q γ n X ∂ordinarySpatialLaw p

private theorem ordinaryMoment_zero (p : CriticalOffspring) (b e y : Site 5)
    (Q : Finset (Site 5)) (γ : Site 5 → ℝ) :
    ordinaryMoment p b e y Q γ 0 = ENNReal.ofReal (ordinaryBondAvoidance p b e y) := by
  unfold ordinaryMoment ordinaryBondAvoidance
  simp_rw [ordinaryScore_zero, ← Set.indicator_apply (s := avoids b e y) (f := fun _ ↦ (1 : ℝ≥0∞))]
  change (∫⁻ X, (avoids b e y).indicator (1 : OrdinarySample → ℝ≥0∞) X ∂ordinarySpatialLaw p) = _
  rw [lintegral_indicator_one (measurableSet_avoids b e y),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

set_option maxHeartbeats 500000 in
private theorem ordinaryMoment_succ (p : CriticalOffspring) (b e y : Site 5)
    (Q : Finset (Site 5)) (γ : Site 5 → ℝ) (hγ : ∀ x ∉ Q, γ x = 0) (n : ℕ) :
    ordinaryMoment p b e y Q γ (n+1) = ENNReal.ofReal (Real.exp (γ y)) *
      generatingENN p (bondAverageENN b e (fun x ↦ ordinaryMoment p b e x Q γ n) y) := by
  let F x := ordinaryScore b e x Q γ n
  have hf := measurable_childScore b e y F (fun x ↦ measurable_ordinaryScore b e x Q γ n)
  have hm : Measurable (fun X : OrdinarySample ↦ ∏ j ∈ Finset.range (X.1 []),
      childScore b e y F (subtree X j)) := by
    have hg (k : ℕ) : Measurable (fun X : OrdinarySample ↦ ∏ j ∈ Finset.range k,
        childScore b e y F (subtree X j)) :=
      (Finset.range k).measurable_prod (fun j _ ↦ hf.comp (measurable_subtree j))
    have hr : Measurable (fun X : OrdinarySample ↦ X.1 []) :=
      (measurable_pi_apply []).comp measurable_fst
    exact (measurable_from_prod_countable_right (f := fun q : ℕ × OrdinarySample ↦
      ∏ j ∈ Finset.range q.1, childScore b e y F (subtree q.2 j)) hg).comp
        (hr.prodMk measurable_id)
  unfold ordinaryMoment at *
  simp_rw [fun X ↦ ordinaryScore_succ b e y Q γ n X hγ]
  change (∫⁻ X, ENNReal.ofReal (Real.exp (γ y)) * ∏ j ∈ Finset.range (X.1 []),
    childScore b e y F (subtree X j) ∂ordinarySpatialLaw p) = _
  rw [lintegral_const_mul _ hm, lintegral_ordinary_children p _ hf,
    lintegral_childScore p b e y F (fun x ↦ measurable_ordinaryScore b e x Q γ n)
      (fun x c _ _ h ↦ ordinaryScore_ignoring_root b e x Q γ n c h)]
  rfl

private theorem ordinaryBondAvoidance_eq_generating (p : CriticalOffspring) (b e y : Site 5) :
    ENNReal.ofReal (ordinaryBondAvoidance p b e y) =
      generatingENN p (ENNReal.ofReal (childBondAvoidance p b e y)) := by
  have he := ordinaryMoment_succ p b e y ∅ 0 (fun _ _ ↦ rfl) 0
  have he' : ordinaryMoment p b e y ∅ 0 1 = ordinaryMoment p b e y ∅ 0 0 := by
    apply lintegral_congr
    intro X
    simp [ordinaryScore, score]
  rw [he', ordinaryMoment_zero] at he
  simp_rw [ordinaryMoment_zero] at he
  rw [bondAverageENN_ofReal b e (fun x ↦ (ordinaryBondAvoidance_mem_Icc p b e x).1)] at he
  simpa [childBondAvoidance] using he

private theorem power_increment {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1)
    (k : ℕ) : u ^ k ≤ t ^ k + (k : ℝ) * (u - t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 ≤ (k : ℝ) * (u - t) := by positivity
    have hp : t ^ k ≤ 1 := pow_le_one₀ ht (htu.trans hu)
    calc
      u ^ (k+1) ≤ u * (t ^ k + (k : ℝ) * (u - t)) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih (ht.trans htu)
      _ = t ^ (k+1) + t ^ k * (u - t) + u * ((k : ℝ) * (u - t)) := by ring
      _ ≤ t ^ (k+1) + (u - t) + (k : ℝ) * (u - t) := by
        exact add_le_add
          (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr htu) hp) _)
          (mul_le_of_le_one_left hk hu)
      _ = t ^ (k+1) + ((k+1 : ℕ) : ℝ) * (u - t) := by push_cast; ring

private theorem generatingENN_lipschitz (p : CriticalOffspring) {t u : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1) :
    generatingENN p (ENNReal.ofReal u) ≤ generatingENN p (ENNReal.ofReal t) +
      ENNReal.ofReal (u - t) := by
  let d := ENNReal.ofReal (u - t)
  unfold generatingENN
  calc
    _ ≤ ∑' k : ℕ, (p.μ k * (ENNReal.ofReal t) ^ k + d * ((k : ℝ≥0∞) * p.μ k)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      have hk := ENNReal.ofReal_le_ofReal (power_increment ht htu hu k)
      rw [ENNReal.ofReal_add (pow_nonneg ht _) (by positivity), ENNReal.ofReal_pow ht,
        ENNReal.ofReal_pow (ht.trans htu), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast] at hk
      calc
        _ ≤ p.μ k * ((ENNReal.ofReal t) ^ k + k * d) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, p.critical, mul_one]

private theorem bondAverageENN_mono (b e : Site 5) {f g : Site 5 → ℝ≥0∞}
    (h : f ≤ g) (y : Site 5) : bondAverageENN b e f y ≤ bondAverageENN b e g y := by
  unfold bondAverageENN
  rw [div_eq_mul_inv, div_eq_mul_inv]
  gcongr with d _
  split_ifs <;> [rfl; exact h _]

private theorem ordinaryMoment_le (p : CriticalOffspring) (b e : Site 5)
    (Q : Finset (Site 5)) (γ h : Site 5 → ℝ) (hγ : ∀ x ∉ Q, γ x = 0)
    (hh : 0 ≤ h)
    (hbudget : ∀ x, childBondAvoidance p b e x + bondAverage b e h x ≤ 1)
    (hpoisson : ∀ x, γ x * (ordinaryBondAvoidance p b e x + h x) ≤ h x - walkOp h x) :
    ∀ n y, ordinaryMoment p b e y Q γ n ≤ ENNReal.ofReal (ordinaryBondAvoidance p b e y + h y) := by
  let a := ordinaryBondAvoidance p b e
  have ha : 0 ≤ a := fun x ↦ (ordinaryBondAvoidance_mem_Icc p b e x).1
  have hsum : 0 ≤ fun x ↦ a x + h x := fun x ↦ add_nonneg (ha x) (hh x)
  intro n
  induction n with
  | zero => intro y; rw [ordinaryMoment_zero]; exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hh y))
  | succ n ih =>
    intro y
    let t := childBondAvoidance p b e y
    let v := bondAverage b e h y
    have ht : 0 ≤ t := (childBondAvoidance_mem_Icc p b e y).1
    have hv : 0 ≤ v := by
      have he := bondAverage_mono b e hh y
      simpa [v, bondAverage] using he
    have hav : bondAverage b e (fun x ↦ a x + h x) y = t + v := bondAverage_add b e a h y
    have hexp : Real.exp (γ y) * (a y + v) ≤ a y + h y := by
      have hlin : a y + v ≤ (1 - γ y) * (a y + h y) := by
        have hwalk := bondAverage_le_walk b e hh y
        nlinarith only [hpoisson y, hwalk]
      have hneg := Real.add_one_le_exp (-γ y)
      have he := mul_le_mul_of_nonneg_right (show 1 - γ y ≤ Real.exp (-γ y) by linarith) (hsum y)
      have hmul := mul_le_mul_of_nonneg_left (hlin.trans he) (Real.exp_nonneg (γ y))
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    rw [ordinaryMoment_succ _ _ _ _ _ _ hγ]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (γ y)) *
          generatingENN p (ENNReal.ofReal (t + v)) := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply generatingENN_mono
        rw [← hav, ← bondAverageENN_ofReal b e hsum]
        exact bondAverageENN_mono b e (ih) y
      _ ≤ ENNReal.ofReal (Real.exp (γ y)) * (ENNReal.ofReal (a y) + ENNReal.ofReal v) := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        have he := generatingENN_lipschitz p ht (le_add_of_nonneg_right hv) (hbudget y)
        rw [← ordinaryBondAvoidance_eq_generating p b e y] at he
        simpa only [add_sub_cancel_left] using he
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (ha y) hv, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hexp

def sizeBiasedGeneratingENN (p : CriticalOffspring) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, p.sizeBiased k * t ^ (k - 1)

private theorem sizeBiasedGeneratingENN_mono (p : CriticalOffspring) :
    Monotone (sizeBiasedGeneratingENN p) := by
  intro t u h
  apply ENNReal.tsum_le_tsum
  intro k
  gcongr

private theorem sizeBiasedGeneratingENN_le (p : CriticalOffspring) {k : ℕ} (hk : 2 ≤ k)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    sizeBiasedGeneratingENN p (ENNReal.ofReal u) ≤
      ENNReal.ofReal (1 - (p.sizeBiased k).toReal * (1 - u)) := by
  let q := p.sizeBiased k
  let r := ∑' j, if j = k then 0 else p.sizeBiased j
  have hqr : q + r = 1 := by
    rw [← p.sizeBiased.tsum_coe, ENNReal.tsum_eq_add_tsum_ite k]
    dsimp [q, r]
    congr 1
    apply tsum_congr
    intro j
    by_cases hj : j = k <;> simp [hj]
  have hr : r ≤ 1 := le_trans le_add_self hqr.le
  have hsum : q.toReal + r.toReal = 1 := by
    rw [← ENNReal.toReal_add (p.sizeBiased.apply_ne_top k) (ne_top_of_le_ne_top ENNReal.one_ne_top hr),
      hqr, ENNReal.toReal_one]
  unfold sizeBiasedGeneratingENN
  rw [ENNReal.tsum_eq_add_tsum_ite k]
  calc
    _ ≤ q * ENNReal.ofReal u + r := by
      apply add_le_add
      · gcongr
        have he : ENNReal.ofReal u ≤ 1 := by exact ENNReal.ofReal_le_one.mpr hu'
        obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k-2, by omega⟩
        rw [hj, pow_succ]
        exact mul_le_of_le_one_left' (pow_le_one₀ zero_le he)
      · apply ENNReal.tsum_le_tsum
        intro j
        split_ifs with h
        · rfl
        · exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (ENNReal.ofReal_le_one.mpr hu'))
    _ = _ := by
      calc
        _ = ENNReal.ofReal (q.toReal * u + r.toReal) := by
          rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hu) ENNReal.toReal_nonneg,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (p.sizeBiased.apply_ne_top k),
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hr)]
        _ = _ := by congr 1; linarith [hsum]

/-! ### Green potentials on and off the cube -/

def green5 (x v : Site 5) : ℝ := srwGreenInf 5 (x-v)

def greenPotential (Q : Finset (Site 5)) (f : Site 5 → ℝ) (x : Site 5) : ℝ :=
  ∑ v ∈ Q, green5 x v * f v

private theorem green5_nonneg (x v : Site 5) : 0 ≤ green5 x v :=
  tsum_nonneg (fun n ↦ srwHeat_nonneg n _)

private theorem walkOp_mono5 {f g : Site 5 → ℝ} (h : f ≤ g) (y : Site 5) :
    walkOp f y ≤ walkOp g y := by
  simp only [walkOp_eq_sum_dir]
  gcongr with i _
  exact h _

private theorem walkOp_const5 (c : ℝ) (x : Site 5) : walkOp (fun _ ↦ c) x = c := by
  simp [walkOp_eq_sum_dir, Dir, Fintype.card_prod, nsmul_eq_mul]
  ring

private theorem walkOp_sub5 (f g : Site 5 → ℝ) (x : Site 5) :
    walkOp (fun v ↦ f v - g v) x = walkOp f x - walkOp g x := by
  simp only [walkOp_eq_sum_dir, Finset.sum_sub_distrib, sub_div]

private theorem walkOp_add5 (f g : Site 5 → ℝ) (x : Site 5) :
    walkOp (fun v ↦ f v + g v) x = walkOp f x + walkOp g x := by
  simp only [walkOp_eq_sum_dir, Finset.sum_add_distrib, add_div]

private theorem walkOp_mul5 (c : ℝ) (f : Site 5 → ℝ) (x : Site 5) :
    walkOp (fun v ↦ c * f v) x = c * walkOp f x := by
  simp only [walkOp_eq_sum_dir]
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem walkOp_sum5 {I : Type*} (S : Finset I) (f : I → Site 5 → ℝ) (x : Site 5) :
    walkOp (fun v ↦ ∑ i ∈ S, f i v) x = ∑ i ∈ S, walkOp (f i) x := by
  simp only [walkOp_eq_sum_dir, Finset.sum_div]
  exact Finset.sum_comm

private theorem green5_poisson (x v : Site 5) :
    walkOp (fun y ↦ green5 y v) x = green5 x v - if x = v then 1 else 0 := by
  let f (d : Dir 5) (n : ℕ) := srwHeat 5 n (x-v + dirVec d)
  have hf (d : Dir 5) : Summable (f d) := summable_srwHeat (by norm_num) _
  have hd (n : ℕ) : srwHeat 5 (n+1) (x-v) = (∑ d : Dir 5, f d n) / 10 := by
    rw [srwHeat_succ_eq_sum_dir]
    norm_num [f]
  calc
    _ = (∑ d : Dir 5, ∑' n : ℕ, f d n) / 10 := by
      rw [walkOp_eq_sum_dir]
      simp only [green5, srwGreenInf, f, add_sub_right_comm, Nat.cast_ofNat]
      norm_num
    _ = ∑' n : ℕ, (∑ d : Dir 5, f d n) / 10 := by
      rw [tsum_div_const, Summable.tsum_finsetSum (fun d _ ↦ hf d)]
    _ = ∑' n : ℕ, srwHeat 5 (n+1) (x-v) := tsum_congr (fun n ↦ (hd n).symm)
    _ = _ := by
      have hh := ((summable_nat_add_iff 1).mpr
        (summable_srwHeat (by norm_num : 3 ≤ 5) (x-v))).sum_add_tsum_nat_add'
          (f := fun n ↦ srwHeat 5 n (x-v))
      simp only [Finset.sum_range_one, srwHeat_zero, sub_eq_zero] at hh
      unfold green5 srwGreenInf
      linarith only [hh]

private theorem greenPotential_poisson (Q : Finset (Site 5)) (f : Site 5 → ℝ) (x : Site 5) :
    greenPotential Q f x - walkOp (greenPotential Q f) x = if x ∈ Q then f x else 0 := by
  unfold greenPotential
  rw [walkOp_sum5, ← Finset.sum_sub_distrib]
  have ht (v : Site 5) :
      green5 x v * f v - walkOp (fun y ↦ green5 y v * f v) x =
        if x = v then f v else 0 := by
    simp only [mul_comm (b := f v), walkOp_mul5, green5_poisson]
    split_ifs <;> ring
  simp_rw [ht]
  simp

private theorem netLaplacian_walk5 (f : Site 5 → ℝ) (x : Site 5) :
    Network.netLaplacian (lattice 5) (Network.unitCond (lattice 5)) f x =
      10 * (walkOp f x - f x) := by
  have hw := Graph.Zd.walkOp_eq f x
  rw [Graph.walkOp, Graph.Zd.degree_eq] at hw
  have hsum : (∑ y ∈ (lattice 5).neighborFinset x, f y) = 10 * walkOp f x := by
    rw [← hw]
    norm_num
    ring
  rw [Network.netLaplacian_unitCond, LatticeProb.Graph.laplacian,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree, Graph.Zd.degree_eq, hsum]
  push_cast
  ring

private theorem maximum_on_finset (B : Finset (Site 5)) (f : Site 5 → ℝ) (m : ℝ)
    (hP : ∀ x ∈ B, f x ≤ walkOp f x) (hout : ∀ x ∉ B, f x ≤ m) : ∀ x, f x ≤ m := by
  apply Network.subharmonic_maximum_principle Network.isCond_unitCond B
    (Network.boundaryAccessible_of_connected (Graph.Zd.latticeConnected 5) B
      (Set.infinite_univ.exists_notMem_finset B |>.imp fun _ h ↦ h.2)) f m _ hout
  intro x hx
  rw [netLaplacian_walk5]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hP x hx))

private theorem greenPotential_vanishes (Q : Finset (Site 5)) (f : Site 5 → ℝ) :
    Filter.Tendsto (greenPotential Q f) Filter.cofinite (nhds 0) := by
  have hzero : (∑ _v ∈ Q, (0 : ℝ)) = 0 := by simp
  rw [← hzero]
  refine tendsto_finsetSum Q (fun v _ ↦ ?_)
  have hs : Summable (fun x : Site 5 ↦ green5 x v ^ 2) :=
    (summable_srwGreenInf_sq 0).comp_injective (sub_left_injective (b := v))
  have h := (hs.tendsto_cofinite_zero).sqrt
  have hg : Filter.Tendsto (fun x ↦ green5 x v) Filter.cofinite (nhds 0) := by
    simpa [Real.sqrt_sq (green5_nonneg _ _)] using h
  simpa using hg.mul_const (f v)

private theorem exterior_compare (Q : Finset (Site 5)) (f : Site 5 → ℝ)
    (hP : ∀ x ∉ Q, f x ≤ walkOp f x) (hQ : ∀ x ∈ Q, f x ≤ 0)
    (ht : Filter.Tendsto f Filter.cofinite (nhds 0)) : ∀ x, f x ≤ 0 := by
  intro x
  by_contra! hx
  let m := f x / 2
  have hm : 0 < m := by positivity
  have he : ∀ᶠ y in Filter.cofinite, f y < m := ht (gt_mem_nhds hm)
  have hfinite : {y | m ≤ f y}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using he
  let B := hfinite.toFinset \ Q
  have hbound (y : Site 5) (hy : y ∉ B) : f y ≤ m := by
    by_cases hyQ : y ∈ Q
    · exact (hQ y hyQ).trans hm.le
    · have hyF : y ∉ hfinite.toFinset := fun h ↦ hy (Finset.mem_sdiff.mpr ⟨h, hyQ⟩)
      exact (lt_of_not_ge (fun h ↦ hyF (hfinite.mem_toFinset.mpr h))).le
  have hh := maximum_on_finset B f m (fun y hy ↦ hP y (Finset.mem_sdiff.mp hy).2) hbound x
  dsimp [m] at hh
  linarith

private theorem dist_le_sqrt_sqNorm (x y : Site 5) : dist x y ≤ Real.sqrt (sqNorm (y-x)) := by
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro i
  have hi : (((y-x) i : ℤ) : ℝ) ^ 2 ≤ sqNorm (y-x) :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (((y-x) j : ℤ) : ℝ)) (Finset.mem_univ i)
  have hs := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_sq_eq_abs] at hs
  rw [Int.dist_eq']
  simpa only [Int.cast_abs, Pi.sub_apply, Int.cast_sub, abs_sub_comm] using hs

private theorem paddedPotential_lower (z : Site 5) {R : ℝ} (hR : 1 ≤ R)
    {y : Site 5} (hy : y ∈ latticeCube z R) :
    R ^ 2 ≤ greenPotential (latticeCube z (2 * R)) (fun _ ↦ 1) y := by
  let B := latticeCube z (2 * R)
  let Ψ := greenPotential B (fun _ ↦ 1)
  let q (x : Site 5) := max 0 (R ^ 2 - sqNorm (y-x))
  have hB (x : Site 5) (hx : x ∉ B) : q x = 0 := by
    rw [max_eq_left_iff]
    have hd : R < dist x y := by
      by_contra! hd
      apply hx
      apply (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
      exact (dist_triangle z y x).trans (by
        have hy' := (mem_latticeCube_iff_dist_le _ _ (by positivity : 0 ≤ R)).mp hy
        rw [dist_comm y x]
        linarith)
    have hsq := dist_le_sqrt_sqNorm x y
    nlinarith [Real.sq_sqrt (sqNorm_nonneg (y-x))]
  have hpoly (x : Site 5) :
      walkOp (fun v ↦ R ^ 2 - sqNorm (y-v)) x = R ^ 2 - sqNorm (y-x) - 1 := by
    rw [walkOp_sub5, walkOp_const5, walkOp_eq_sum_dir]
    simp_rw [sub_add_eq_sub_sub]
    rw [sum_dir_sqNorm_sub]
    norm_num
    ring
  have hP (x : Site 5) : q x - walkOp q x ≤ 1 := by
    by_cases hx : 0 ≤ R ^ 2 - sqNorm (y-x)
    · have hw := walkOp_mono5 (f := fun v ↦ R ^ 2 - sqNorm (y-v)) (g := q)
        (fun _ ↦ le_max_right _ _) x
      rw [hpoly] at hw
      simp only [q, max_eq_right hx]
      linarith only [hw]
    · have hw := walkOp_mono5 (f := fun _ ↦ (0 : ℝ)) (g := q) (fun _ ↦ le_max_left _ _) x
      rw [walkOp_const5] at hw
      have hq : q x = 0 := max_eq_left (le_of_not_ge hx)
      linarith only [hq, hw]
  have hh := maximum_on_finset B (fun v ↦ q v - Ψ v) 0 (fun x hx ↦ by
    rw [walkOp_sub5]
    have he := greenPotential_poisson B (fun _ ↦ 1) x
    rw [ite_eq_left hx] at he
    change Ψ x - walkOp Ψ x = 1 at he
    linarith only [hP x, he]) (fun x hx ↦ by
    rw [hB x hx, zero_sub, neg_nonpos]
    exact Finset.sum_nonneg (fun v _ ↦ mul_nonneg (green5_nonneg x v) zero_le_one)) y
  simpa [q, max_eq_right (show 0 ≤ R ^ 2 by positivity)] using hh

private theorem sum_heat_le_one (S : Finset (Site 5)) (n : ℕ) (x : Site 5) :
    ∑ v ∈ S, srwHeat 5 n (x-v) ≤ 1 := by
  let a (v : Site 5) := x-v
  have ha : Function.Injective a := sub_right_injective
  rw [← Finset.sum_image (f := fun z ↦ srwHeat 5 n z) (ha.injOn)]
  rw [← tsum_srwHeat (by norm_num : 0 < 5) n]
  apply Summable.sum_le_tsum
  · intro v _
    exact srwHeat_nonneg n v
  · simpa only [mul_one] using (summable_srwHeat_mul (d := 5) n (fun _ ↦ 1))

private theorem potential_uniform_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (z x : Site 5) (R : ℝ), 1 ≤ R →
      greenPotential (latticeCube z R) (fun _ ↦ 1) x ≤ K * R ^ 2 := by
  obtain ⟨D, hD, htail⟩ := exists_srwTimeTail_le 0
  refine ⟨2 + 3^5 * D, by positivity, ?_⟩
  intro z x R hR
  let N := ⌈R ^ 2⌉₊
  let Q := latticeCube z R
  have hN : R ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN' : (N : ℝ) ≤ 2 * R ^ 2 := by
    linarith only [Nat.ceil_lt_add_one (sq_nonneg R), show 1 ≤ R ^ 2 by nlinarith]
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N from (by nlinarith : 1 ≤ R ^ 2).trans hN)
  have hsqrt : R ≤ Real.sqrt (N : ℝ) := by
    have h := Real.sqrt_le_sqrt hN
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ R)] using h
  have hg (v : Site 5) :
      green5 x v = (∑ n ∈ Finset.range N, srwHeat 5 n (x-v)) + srwTimeTail 5 N (x-v) := by
    unfold srwTimeTail green5 srwGreenInf
    rw [tsum_subtype_ge N (fun n ↦ srwHeat 5 n (x-v))]
    have hg := ((summable_nat_add_iff N).mpr
      (summable_srwHeat (by norm_num : 3 ≤ 5) (x-v))).sum_add_tsum_nat_add'
        (f := fun n ↦ srwHeat 5 n (x-v))
    simpa only [add_comm N] using hg.symm
  have hcard : (Q.card : ℝ) ≤ (3 * R) ^ 5 :=
    (card_latticeCube_le z (show 0 ≤ R by positivity)).trans (by gcongr; linarith)
  have hnear : (∑ v ∈ Q, ∑ n ∈ Finset.range N, srwHeat 5 n (x-v)) ≤ (N : ℝ) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun n _ ↦ sum_heat_le_one Q n x)).trans_eq (by simp)
  have hfar : (∑ v ∈ Q, srwTimeTail 5 N (x-v)) ≤ 3^5 * D * R ^ 2 := by
    calc
      _ ≤ ∑ _v ∈ Q, D / R ^ 3 := Finset.sum_le_sum fun v _ ↦
        (htail N hN1 (x-v)).trans (by gcongr)
      _ ≤ (3 * R) ^ 5 * (D / R ^ 3) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        gcongr
      _ = _ := by field_simp
  simp only [greenPotential, mul_one, hg, Finset.sum_add_distrib]
  linarith only [hnear, hfar, hN']

def radialWeight (z : Site 5) (R : ℝ) (y : Site 5) : ℝ :=
  1 / (R + dist y z) ^ 3

private theorem occupationWeight_div (z : Site 5) {R : ℝ} (hR : 1 ≤ R) (y : Site 5) :
    occupationWeight z R y / R ^ 3 = radialWeight z R y := by
  have h : 0 < R + dist y z := by positivity
  unfold occupationWeight radialWeight
  field_simp

private theorem potential_radial_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (z x : Site 5) (R : ℝ), 1 ≤ R →
      greenPotential (latticeCube z R) (fun _ ↦ 1) x ≤ K * R ^ 5 * radialWeight z R x := by
  obtain ⟨D, hD, hsup⟩ := exists_srwGreenInf_le 1
  obtain ⟨M, hM, hnear⟩ := potential_uniform_upper
  refine ⟨27 * (M + 3^5 * D), by positivity, ?_⟩
  intro z x R hR
  let r := dist x z
  have hr : 0 ≤ r := dist_nonneg
  have hpos : 0 < R+r := by positivity
  by_cases h : r ≤ 2 * R
  · calc
      _ ≤ M * R ^ 2 := hnear z x R hR
      _ = 27 * M * R ^ 5 * (1 / (3 * R) ^ 3) := by field_simp; ring
      _ ≤ _ := by
        unfold radialWeight
        change _ ≤ 27 * (M + 3^5 * D) * R ^ 5 * (1 / (R+r)^3)
        gcongr <;> linarith
  · let Q := latticeCube z R
    have hpoint (v : Site 5) (hv : v ∈ Q) : green5 x v ≤ 27 * D * radialWeight z R x := by
      have hv' := (mem_latticeCube_iff_dist_le _ _ (by positivity : 0 ≤ R)).mp hv
      have hxv : R+r ≤ 3*(1+dist x v) := by linarith [dist_triangle x v z, dist_comm v z]
      calc
        _ ≤ D / (1 + (graphNorm (x-v) : ℝ)) ^ 3 := hsup (x-v)
        _ ≤ D / (((R+r)/3) ^ 3) := by gcongr; linarith [dist_le_graphNorm x v]
        _ = _ := by unfold radialWeight; change _ = _ * (1 / (R+r)^3); field_simp; ring
    have hcard : (Q.card : ℝ) ≤ (3 * R) ^ 5 :=
      (card_latticeCube_le z (show 0 ≤ R by positivity)).trans (by gcongr; linarith)
    calc
      _ ≤ ∑ _v ∈ Q, 27 * D * radialWeight z R x := by
        simpa only [greenPotential, mul_one] using Finset.sum_le_sum hpoint
      _ ≤ (3 * R) ^ 5 * (27 * D * radialWeight z R x) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact mul_nonneg (by positivity) (by unfold radialWeight; positivity)
      _ = (27 * (3^5 * D)) * R ^ 5 * radialWeight z R x := by ring
      _ ≤ _ := by
        have hw : 0 ≤ radialWeight z R x := by unfold radialWeight; positivity
        gcongr
        linarith

private theorem signPotential_domination (z : Site 5) {R : ℝ} (hR : 1 ≤ R)
    (f : Site 5 → ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hgood : ∀ x ∈ latticeCube z R, |greenPotential (latticeCube z R) f x| ≤ Λ) :
    ∀ x, |greenPotential (latticeCube z R) f x| ≤ Λ / R^2 *
      greenPotential (latticeCube z (2*R)) (fun _ ↦ 1) x := by
  let Q := latticeCube z R
  let B := latticeCube z (2*R)
  let u := greenPotential Q f
  let Ψ := greenPotential B (fun _ ↦ 1)
  let c := Λ / R^2
  have hc : 0 ≤ c := by positivity
  have ht : Filter.Tendsto (fun x ↦ c * Ψ x) Filter.cofinite (nhds 0) := by
    simpa using (greenPotential_vanishes B (fun _ ↦ 1)).const_mul c
  have hQ (x : Site 5) (hx : x ∈ Q) : Λ ≤ c * Ψ x := by
    have hlow := paddedPotential_lower z hR hx
    calc
      Λ = c * R ^ 2 := by dsimp [c]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hc
  have hu (x : Site 5) (hx : x ∉ Q) : walkOp u x = u x := by
    have h := greenPotential_poisson Q f x
    rw [ite_eq_right hx] at h
    linarith only [h]
  have hΨ (x : Site 5) : walkOp Ψ x ≤ Ψ x := by
    have h := greenPotential_poisson B (fun _ ↦ 1) x
    split_ifs at h <;> linarith only [h]
  have hcmp (k : ℝ) (hk : |k| ≤ 1) : ∀ x, k * u x - c * Ψ x ≤ 0 := by
    apply exterior_compare Q
    · intro x hx
      rw [walkOp_sub5, walkOp_mul5, walkOp_mul5, hu x hx]
      linarith only [mul_le_mul_of_nonneg_left (hΨ x) hc]
    · intro x hx
      rw [sub_nonpos]
      calc
        k * u x ≤ |k * u x| := le_abs_self _
        _ = |k| * |u x| := abs_mul _ _
        _ ≤ Λ := (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hgood x hx)
        _ ≤ c * Ψ x := hQ x hx
    · simpa using ((greenPotential_vanishes Q f).const_mul k).sub ht
  intro x
  apply abs_le.2
  constructor
  · linarith only [hcmp (-1) (by norm_num) x]
  · linarith only [hcmp 1 (by norm_num) x]

/-! ### The exponential moment conditional on the spine -/

abbrev MarkField := ℕ → MarkedFamily
abbrev SpineDirections := ℕ → Dir 5
abbrev SideIndex := Σ _ : ℕ, ℕ

def spineAddress (m : MarkField) : ℕ → List ℕ :=
  spine (m, fun _ ↦ 0)

private theorem spineAddress_eq (g : KestenSample) (n : ℕ) :
    spineAddress g.1 n = spine g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spineAddress, spine, ← ih]

def sideOrdinal (m : MarkedFamily) (j : ℕ) : ℕ :=
  if j < m.2.val then j else j+1

private theorem sideOrdinal_ne_mark (m : MarkedFamily) (j : ℕ) :
    sideOrdinal m j ≠ m.2.val := by unfold sideOrdinal; split_ifs <;> omega

private theorem sideOrdinal_injective (m : MarkedFamily) :
    Function.Injective (sideOrdinal m) := by
  intro j k h
  unfold sideOrdinal at h
  split_ifs at h <;> omega

private theorem sideOrdinal_lt {m : MarkedFamily} {j : ℕ} (hj : j < m.1 - 1) :
    sideOrdinal m j < m.1 := by unfold sideOrdinal; split_ifs <;> omega

private theorem existsUnique_sideOrdinal (m : MarkedFamily) {j : ℕ}
    (hj : j < m.1) (hm : j ≠ m.2.val) : ∃! k, k < m.1 - 1 ∧ sideOrdinal m k = j := by
  have hmark := m.2.isLt
  have hex : ∃ k, k < m.1 - 1 ∧ sideOrdinal m k = j := by
    by_cases h : j < m.2.val
    · exact ⟨j, by omega, by simp [sideOrdinal, h]⟩
    · refine ⟨j-1, by omega, ?_⟩
      have hh : ¬ j-1 < m.2.val := by omega
      simp only [sideOrdinal, ite_eq_right hh]
      omega
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, fun k' hk' ↦ sideOrdinal_injective m (hk'.2.trans hk.2.symm)⟩

def sideAddress (m : MarkField) (i : SideIndex) (w : List ℕ) : List ℕ :=
  spineAddress m i.1 ++ sideOrdinal (m i.1) i.2 :: w

private theorem no_next_prefix (m : MarkField) (i : SideIndex) (w : List ℕ) :
    ¬ spineAddress m (i.1+1) <+: sideAddress m i w := by
  intro h
  have he := (List.prefix_append_right_inj _).mp
    (show spineAddress m i.1 ++ [(m i.1).2.val] <+:
      spineAddress m i.1 ++ sideOrdinal (m i.1) i.2 :: w from h)
  exact sideOrdinal_ne_mark (m i.1) i.2 ((List.singleton_prefix_cons_iff.mp he).symm)

private theorem sideAddress_injective (m : MarkField) :
    Function.Injective (fun q : SideIndex × List ℕ ↦ sideAddress m q.1 q.2) := by
  rintro ⟨⟨n,j⟩,u⟩ ⟨⟨k,l⟩,v⟩ h
  change sideAddress m ⟨n,j⟩ u = sideAddress m ⟨k,l⟩ v at h
  have hl : n = k := by
    rcases lt_trichotomy n k with hlt | hEq | hgt
    · exfalso
      apply no_next_prefix m ⟨n,j⟩ u
      rw [h]
      exact (spine_prefix (m, fun _ ↦ 0) (Nat.succ_le_of_lt hlt)).trans (List.prefix_append _ _)
    · exact hEq
    · exfalso
      apply no_next_prefix m ⟨k,l⟩ v
      rw [← h]
      exact (spine_prefix (m, fun _ ↦ 0) (Nat.succ_le_of_lt hgt)).trans (List.prefix_append _ _)
  subst k
  obtain ⟨hjl, rfl⟩ : sideOrdinal (m n) j = sideOrdinal (m n) l ∧ u = v := by
    simpa [sideAddress] using h
  obtain rfl := sideOrdinal_injective (m n) hjl
  rfl

def stepAddress (m : MarkField) : ℕ ⊕ (SideIndex × List ℕ) → List ℕ
  | .inl n => spineAddress m (n+1)
  | .inr q => sideAddress m q.1 q.2

private theorem spineAddress_length (m : MarkField) (n : ℕ) :
    (spineAddress m n).length = n := length_spine _ _

private theorem stepAddress_injective (m : MarkField) : Function.Injective (stepAddress m) := by
  have hdisj (n : ℕ) (i : SideIndex) (w : List ℕ) :
      spineAddress m (n+1) ≠ sideAddress m i w := by
    intro h
    have hl : n+1 = i.1 + (w.length + 1) := by
      simpa [sideAddress, spineAddress_length, Nat.add_comm] using congrArg List.length h
    apply no_next_prefix m i w
    rw [← h]
    exact spine_prefix (m, fun _ ↦ 0) (by omega)
  intro s t h
  cases s with
  | inl n =>
    cases t with
    | inl k =>
      have hk : n+1 = k+1 := by simpa [stepAddress, spineAddress_length] using congrArg List.length h
      exact congrArg Sum.inl (Nat.succ.inj hk)
    | inr t => exact (hdisj n t.1 t.2 h).elim
  | inr s =>
    cases t with
    | inl k => exact (hdisj k s.1 s.2 h.symm).elim
    | inr t => exact congrArg Sum.inr (sideAddress_injective m h)

def readSpine (m : MarkField) (δ : StepField 5) : SpineDirections :=
  fun n ↦ δ (spineAddress m (n+1))

def readBushes (m : MarkField) (X : OrdinarySample) : ForestSample SideIndex :=
  (fun i w ↦ X.1 (sideAddress m i w), fun i w ↦ X.2 (sideAddress m i w))

private theorem read_spine_bushes_preserving (p : CriticalOffspring) (m : MarkField) :
    MeasurePreserving (fun X : OrdinarySample ↦ (readSpine m X.2, readBushes m X))
      (ordinarySpatialLaw p) ((BranchingProcess.fieldMeasure (stepLaw 5)).prod (forestLaw p SideIndex)) := by
  have ho := readBlocks_preserving p.μ.toMeasure (fun q : SideIndex × List ℕ ↦ sideAddress m q.1 q.2)
    (sideAddress_injective m)
  have hs := splitField_preserving (stepLaw 5) (stepAddress m) (stepAddress_injective m)
  have hc : MeasurePreserving (MeasurableEquiv.curry SideIndex (List ℕ) (Dir 5))
      (BranchingProcess.fieldMeasure (stepLaw 5))
      (BranchingProcess.fieldMeasure (edgeStepLaw 5)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, Measure.infinitePi_map_curry (fun _ _ ↦ _)⟩
  let μ : Measure (SideIndex → OffspringField) := BranchingProcess.fieldMeasure (ordinaryLaw p)
  let ν : Measure SpineDirections := BranchingProcess.fieldMeasure (stepLaw 5)
  let η : Measure (SideIndex → StepField 5) := BranchingProcess.fieldMeasure (edgeStepLaw 5)
  have hswap : MeasurePreserving (Prod.swap : _ × _ → _ × _) (μ.prod ν) (ν.prod μ) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  exact (measurePreserving_prodAssoc ν μ η).comp
    ((hswap.prod (MeasurePreserving.id η)).comp
      (((measurePreserving_prodAssoc μ ν η).symm MeasurableEquiv.prodAssoc).comp
        (ho.prod (((MeasurePreserving.id ν).prod hc).comp hs))))

local instance occupationAddressMeasurable : MeasurableSpace (List ℕ) := ⊤
local instance occupationAddressDiscrete : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ ↦ trivial⟩

private theorem measurable_spineAddress (n : ℕ) : Measurable (fun m : MarkField ↦ spineAddress m n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (f := fun q : List ℕ × MarkedFamily ↦ q.1 ++ [q.2.2.val])).comp
      (ih.prodMk (measurable_pi_apply n))

private theorem measurable_sideAddress (i : SideIndex) (w : List ℕ) :
    Measurable (fun m : MarkField ↦ sideAddress m i w) :=
  (measurable_of_countable
    (f := fun q : List ℕ × MarkedFamily ↦ q.1 ++ sideOrdinal q.2 i.2 :: w)).comp
      ((measurable_spineAddress i.1).prodMk (measurable_pi_apply i.1))

private theorem measurable_read_address {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {f : Ω → List ℕ} {Y : Ω → List ℕ → A} (hf : Measurable f) (hY : Measurable Y) :
    Measurable (fun ω ↦ Y ω (f ω)) :=
  (measurable_from_prod_countable_right (f := fun q : List ℕ × (List ℕ → A) ↦ q.2 q.1)
    measurable_pi_apply).comp (hf.prodMk hY)

def sampledSpine (y : Site 5) (δ : SpineDirections) : ℕ → Site 5
  | 0 => y
  | n+1 => sampledSpine y δ n + dirVec (δ n)

private theorem sampledSpine_eq (y : Site 5) (ω : SpatialSample 5) :
    sampledSpine y (readSpine ω.1.1 ω.2) = spatialSpine y ω := by
  funext n
  induction n with
  | zero => simp [sampledSpine, spatialSpine, spine]
  | succ n ih =>
    simp only [sampledSpine, readSpine, spineAddress_eq, ih, spatialSpine, spine, position_child]

private theorem measurable_sampledSpine (y : Site 5) : Measurable (sampledSpine y) := by
  apply Measurable.of_eval
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add ((measurable_of_countable (f := dirVec)).comp (measurable_pi_apply n))

def readKesten (ω : SpatialSample 5) :
    MarkField × (SpineDirections × ForestSample SideIndex) :=
  (ω.1.1, readSpine ω.1.1 ω.2, readBushes ω.1.1 (ω.1.2,ω.2))

def markFieldLaw (p : CriticalOffspring) : Measure MarkField :=
  BranchingProcess.fieldMeasure p.markedLaw.toMeasure

instance markFieldProbability (p : CriticalOffspring) : IsProbabilityMeasure (markFieldLaw p) := by
  unfold markFieldLaw
  infer_instance

def spineDirectionLaw : Measure SpineDirections :=
  BranchingProcess.fieldMeasure (stepLaw 5)

instance spineDirectionProbability : IsProbabilityMeasure spineDirectionLaw := by
  unfold spineDirectionLaw
  infer_instance

private theorem readKesten_preserving (p : CriticalOffspring) :
    MeasurePreserving readKesten (spatialLaw p 5)
      ((markFieldLaw p).prod (spineDirectionLaw.prod (forestLaw p SideIndex))) := by
  let f (m : MarkField) (X : OrdinarySample) := (readSpine m X.2, readBushes m X)
  have hf : Measurable (Function.uncurry f) := by
    refine (Measurable.of_eval fun n ↦ ?_).prodMk
      ((Measurable.of_eval fun i ↦ Measurable.of_eval fun w ↦ ?_).prodMk
        (Measurable.of_eval fun i ↦ Measurable.of_eval fun w ↦ ?_))
    · exact measurable_read_address ((measurable_spineAddress _).comp measurable_fst)
        (measurable_snd.comp measurable_snd)
    · exact measurable_read_address ((measurable_sideAddress i w).comp measurable_fst)
        (measurable_fst.comp measurable_snd)
    · exact measurable_read_address ((measurable_sideAddress i w).comp measurable_fst)
        (measurable_snd.comp measurable_snd)
  exact ((MeasurePreserving.id (markFieldLaw p)).skew_product hf
    (ae_of_all _ fun m ↦ (read_spine_bushes_preserving p m).map_eq)).comp
      (measurePreserving_prodAssoc _ _ _)

abbrev KestenFields := MarkField × (SpineDirections × ForestSample SideIndex)

def prefixProduct (y : Site 5) (G : Site 5 → OrdinarySample → ℝ≥0∞)
    (w : Site 5 → ℝ≥0∞) (N : ℕ) (X : KestenFields) : ℝ≥0∞ :=
  ∏ n ∈ Finset.range N, let x := sampledSpine y X.2.1 n
    w x * ∏ j ∈ Finset.range ((X.1 n).1-1), G x (X.2.2.1 ⟨n,j⟩, X.2.2.2 ⟨n,j⟩)

private theorem measurable_prod_range {Ω : Type*} [MeasurableSpace Ω]
    {n : Ω → ℕ} (hn : Measurable n) {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun X ↦ ∏ j ∈ Finset.range (n X), f j X) :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × Ω ↦ ∏ j ∈ Finset.range q.1, f j q.2)
    (fun k ↦ (Finset.range k).measurable_prod (fun j _ ↦ hf j))).comp (hn.prodMk measurable_id)

private theorem measurable_prefixProduct (y : Site 5) (G : Site 5 → OrdinarySample → ℝ≥0∞)
    (hG : ∀ x, Measurable (G x)) (w : Site 5 → ℝ≥0∞) (N : ℕ) :
    Measurable (prefixProduct y G w N) := by
  apply (Finset.range N).measurable_prod
  intro n _
  have hx : Measurable (fun X : KestenFields ↦ sampledSpine y X.2.1 n) :=
    (measurable_pi_apply n).comp ((measurable_sampledSpine y).comp
      (measurable_fst.comp measurable_snd))
  refine ((measurable_of_countable w).comp hx).mul (measurable_prod_range ?_ (fun j ↦ ?_))
  · exact (measurable_of_countable (f := fun m : MarkedFamily ↦ m.1-1)).comp
      ((measurable_pi_apply n).comp measurable_fst)
  · have hdata : Measurable (fun X : KestenFields ↦ (X.2.2.1 ⟨n,j⟩, X.2.2.2 ⟨n,j⟩)) :=
      (((measurable_pi_apply (⟨n,j⟩ : SideIndex)).comp measurable_fst).prodMk
        ((measurable_pi_apply (⟨n,j⟩ : SideIndex)).comp measurable_snd)).comp
        (measurable_snd.comp measurable_snd)
    exact (measurable_from_prod_countable_right
      (f := fun q : Site 5 × OrdinarySample ↦ G q.1 q.2) hG).comp (hx.prodMk hdata)

private theorem lintegral_bushProduct (p : CriticalOffspring) (y : Site 5)
    (G : Site 5 → OrdinarySample → ℝ≥0∞) (hG : ∀ x, Measurable (G x)) (w : Site 5 → ℝ≥0∞)
    (N : ℕ) (m : MarkField) (δ : SpineDirections) :
    (∫⁻ X, prefixProduct y G w N (m,δ,X) ∂forestLaw p SideIndex) =
      ∏ n ∈ Finset.range N, let x := sampledSpine y δ n
        w x * (∫⁻ X, G x X ∂ordinarySpatialLaw p) ^ ((m n).1-1) := by
  let F (i : SideIndex) := G (sampledSpine y δ i.1)
  let S := (Finset.range N).sigma (fun n ↦ Finset.range ((m n).1-1))
  have hpoint (X : ForestSample SideIndex) : prefixProduct y G w N (m,δ,X) =
      (∏ n ∈ Finset.range N, w (sampledSpine y δ n)) * ∏ i ∈ S, F i (X.1 i, X.2 i) := by
    simp [prefixProduct, S, F, Finset.prod_sigma, Finset.prod_mul_distrib]
  simp_rw [hpoint]
  have hm : Measurable (fun X : ForestSample SideIndex ↦ ∏ i ∈ S, F i (X.1 i, X.2 i)) :=
    S.measurable_prod (fun i _ ↦ (hG _).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))
  rw [lintegral_const_mul _ hm, lintegral_forest_prod p S F (fun _ ↦ hG _)]
  simp [S, F, Finset.prod_sigma, Finset.prod_mul_distrib]

private theorem lintegral_markProduct (p : CriticalOffspring) (y : Site 5)
    (U w : Site 5 → ℝ≥0∞) (N : ℕ) (δ : SpineDirections) :
    (∫⁻ m, ∏ n ∈ Finset.range N, let x := sampledSpine y δ n
      w x * U x ^ ((m n).1-1) ∂markFieldLaw p) =
      ∏ n ∈ Finset.range N, let x := sampledSpine y δ n
        w x * sizeBiasedGeneratingENN p (U x) := by
  let F (n : ℕ) (m : MarkedFamily) := w (sampledSpine y δ n) * U (sampledSpine y δ n) ^ (m.1-1)
  have hm (n : ℕ) : Measurable (F n) := measurable_of_countable _
  change (∫⁻ m, ∏ n ∈ Finset.range N, (F n ∘ BranchingProcess.coord n) m
    ∂BranchingProcess.fieldMeasure p.markedLaw.toMeasure) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    ((BranchingProcess.coord_iIndepFun (ι := ℕ) p.markedLaw.toMeasure).comp F hm)
    (fun n ↦ (hm n).comp (measurable_pi_apply n))]
  apply Finset.prod_congr rfl
  intro n _
  let x := sampledSpine y δ n
  have hcoord : MeasurePreserving (BranchingProcess.coord n)
      (markFieldLaw p) p.markedLaw.toMeasure :=
    ⟨measurable_pi_apply n, BranchingProcess.map_coord _ _⟩
  have hsize : MeasurePreserving (fun m : MarkedFamily ↦ m.1) p.markedLaw.toMeasure
      p.sizeBiased.toMeasure :=
    ⟨measurable_of_countable _, by
      rw [PMF.toMeasure_map _ p.markedLaw (measurable_of_countable _), p.markedLaw_size]⟩
  change (∫⁻ m, F n (BranchingProcess.coord n m) ∂markFieldLaw p) =
    w x * sizeBiasedGeneratingENN p (U x)
  rw [hcoord.lintegral_comp (hm n)]
  change (∫⁻ m : MarkedFamily, w x * (fun k : ℕ ↦ U x ^ (k-1)) m.1 ∂p.markedLaw.toMeasure) = _
  rw [lintegral_const_mul _ (measurable_of_countable _),
    hsize.lintegral_comp (measurable_of_countable (fun k : ℕ ↦ U x ^ (k-1))), lintegral_countable']
  congr 1
  apply tsum_congr
  intro k
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mul_comm]

private theorem lintegral_prefixProduct_le (p : CriticalOffspring) (y : Site 5)
    (G : Site 5 → OrdinarySample → ℝ≥0∞) (hG : ∀ x, Measurable (G x)) (w : Site 5 → ℝ≥0∞)
    (h : ∀ x, w x * sizeBiasedGeneratingENN p (∫⁻ X, G x X ∂ordinarySpatialLaw p) ≤ 1)
    (N : ℕ) (A : Set (ℕ → Site 5)) (hA : MeasurableSet A) :
    (∫⁻ ω, if spatialSpine y ω ∈ A then prefixProduct y G w N (readKesten ω) else 0
      ∂spatialLaw p 5) ≤ spatialLaw p 5 (spatialSpine y ⁻¹' A) := by
  let B := sampledSpine y ⁻¹' A
  let H (X : KestenFields) := if X.2.1 ∈ B then prefixProduct y G w N X else 0
  have hB : MeasurableSet B := measurable_sampledSpine y hA
  have hHm : Measurable H :=
    Measurable.ite ((measurable_fst.comp measurable_snd) hB)
      (measurable_prefixProduct y G hG w N) measurable_const
  have he (ω : SpatialSample 5) : (if spatialSpine y ω ∈ A then
      prefixProduct y G w N (readKesten ω) else 0) = H (readKesten ω) := by
    simp [H, B, readKesten, sampledSpine_eq y ω]
  have hread := readKesten_preserving p
  have hpos : MeasurePreserving (fun ω : SpatialSample 5 ↦ readSpine ω.1.1 ω.2)
      (spatialLaw p 5) spineDirectionLaw :=
    measurePreserving_fst.comp (measurePreserving_snd.comp hread)
  have hmass : spineDirectionLaw B = spatialLaw p 5 (spatialSpine y ⁻¹' A) := by
    rw [← hpos.measure_preimage hB.nullMeasurableSet]
    congr 1
    ext ω
    exact Iff.of_eq (congrArg (fun s ↦ s ∈ A) (sampledSpine_eq y ω))
  simp_rw [he]
  have hfub : Measurable (fun q : MarkField × SpineDirections ↦
      ∫⁻ X, H (q.1,q.2,X) ∂forestLaw p SideIndex) :=
    (hHm.comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  rw [hread.lintegral_comp hHm, lintegral_prod _ hHm.aemeasurable]
  have hs (m : MarkField) :
      (∫⁻ q, H (m,q) ∂spineDirectionLaw.prod (forestLaw p SideIndex)) =
        ∫⁻ δ, ∫⁻ X, H (m,δ,X) ∂forestLaw p SideIndex ∂spineDirectionLaw :=
    lintegral_prod _ (hHm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hs]
  rw [lintegral_lintegral_swap hfub.aemeasurable, ← hmass, ← lintegral_indicator_one hB]
  apply lintegral_mono
  intro δ
  by_cases hd : δ ∈ B
  · simp only [H, hd, ite_true, Set.indicator_of_mem, Pi.one_apply]
    simp_rw [lintegral_bushProduct p y G hG w N]
    rw [lintegral_markProduct p y (fun x ↦ ∫⁻ X, G x X ∂ordinarySpatialLaw p) w N δ]
    exact Finset.prod_le_one (fun n _ ↦ h (sampledSpine y δ n))
  · simp [H, hd]

private theorem ordinaryMoment_spine_factor (p : CriticalOffspring) (b e : Site 5)
    (Q : Finset (Site 5)) (γ h : Site 5 → ℝ) (n : ℕ) (hγ : ∀ x ∉ Q, γ x = 0)
    (hh : 0 ≤ h)
    (hbudget : ∀ x, childBondAvoidance p b e x + bondAverage b e h x ≤ 1)
    (hpoisson : ∀ x, γ x * (ordinaryBondAvoidance p b e x + h x) ≤ h x - walkOp h x)
    {k : ℕ} (hk : 2 ≤ k)
    (hgap : ∀ x, γ x ≤ (p.sizeBiased k).toReal *
      (1 - (childBondAvoidance p b e x + bondAverage b e h x))) :
    ∀ x, ENNReal.ofReal (Real.exp (γ x)) *
      sizeBiasedGeneratingENN p
        (∫⁻ X, childScore b e x (fun v ↦ ordinaryScore b e v Q γ n) X
          ∂ordinarySpatialLaw p) ≤ 1 := by
  intro x
  let u := childBondAvoidance p b e x + bondAverage b e h x
  have hlow : 0 ≤ u := by
    have he := bondAverage_mono b e hh x
    have hv : 0 ≤ bondAverage b e h x := by simpa [bondAverage] using he
    exact add_nonneg (childBondAvoidance_mem_Icc p b e x).1 hv
  have hreal : 0 ≤ fun v ↦ ordinaryBondAvoidance p b e v + h v := fun v ↦
    add_nonneg (ordinaryBondAvoidance_mem_Icc p b e v).1 (hh v)
  have hU : (∫⁻ X, childScore b e x (fun v ↦ ordinaryScore b e v Q γ n) X
      ∂ordinarySpatialLaw p) ≤ ENNReal.ofReal u := by
    rw [lintegral_childScore p b e x _ (fun v ↦ measurable_ordinaryScore b e v Q γ n)
      (fun v c _ _ H ↦ ordinaryScore_ignoring_root b e v Q γ n c H)]
    change _ ≤ ENNReal.ofReal (bondAverage b e (ordinaryBondAvoidance p b e) x + bondAverage b e h x)
    rw [← bondAverage_add, ← bondAverageENN_ofReal b e hreal]
    exact bondAverageENN_mono b e (ordinaryMoment_le p b e Q γ h hγ hh hbudget hpoisson n) x
  have hexp : 1 - (p.sizeBiased k).toReal * (1-u) ≤ Real.exp (-γ x) := by
    linarith only [hgap x, Real.add_one_le_exp (-γ x)]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (γ x)) * ENNReal.ofReal (Real.exp (-γ x)) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact ((sizeBiasedGeneratingENN_mono p hU).trans
        (sizeBiasedGeneratingENN_le p hk hlow (hbudget x))).trans (ENNReal.ofReal_le_ofReal hexp)
    _ = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one]

private theorem score_eq_sum_addresses {T : Set (List ℕ)} (hT : T.Finite)
    (pos : List ℕ → Site 5) (Q : Finset (Site 5)) (γ : Site 5 → ℝ)
    (hγ : ∀ x ∉ Q, γ x = 0) :
    score T pos Q γ = ∑ w ∈ hT.toFinset, γ (pos w) := by
  have hl x : localTime T pos x = ∑ w ∈ hT.toFinset, if pos w = x then 1 else 0 := by
    unfold localTime
    rw [tsum_eq_sum (s := hT.toFinset)]
    · exact Finset.sum_congr rfl fun w hw ↦ by simp [hT.mem_toFinset.mp hw]
    · intro w hw
      simp [hT.mem_toFinset.not.mp hw]
  have hl' x : (localTime T pos x).toReal =
      ∑ w ∈ hT.toFinset, if pos w = x then (1 : ℝ) else 0 := by
    rw [hl, ENNReal.toReal_sum (fun w _ ↦ by split_ifs <;> simp)]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
  simp only [score, hl', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hw
  · rfl
  · exact (hγ _ hw).symm

def sideSubtree (ω : SpatialSample 5) (i : SideIndex) : OrdinarySample :=
  let X := readBushes ω.1.1 (ω.1.2, ω.2)
  (X.1 i, X.2 i)

private theorem sideSubtree_tree_iff (ω : SpatialSample 5) (i : SideIndex) (w : List ℕ)
    (hi : i.2 < (ω.1.1 i.1).1-1) :
    sideAddress ω.1.1 i w ∈ kestenTree ω.1 ↔ w ∈ ordinaryTree (sideSubtree ω i).1 := by
  simpa only [sideAddress, spineAddress_eq, sideSubtree, readBushes] using
    side_child_ordinaryTree ω.1 i.1 (sideOrdinal (ω.1.1 i.1) i.2) (sideOrdinal_lt hi)
      (sideOrdinal_ne_mark (ω.1.1 i.1) i.2) w

private theorem sideSubtree_position (y : Site 5) (ω : SpatialSample 5) (i : SideIndex) (w : List ℕ) :
    position y ω.2 (sideAddress ω.1.1 i w) =
      position (spatialSpine y ω i.1 + dirVec ((sideSubtree ω i).2 [])) (sideSubtree ω i).2 w := by
  have h := position_append y ω.2 (spineAddress ω.1.1 i.1 ++ [sideOrdinal (ω.1.1 i.1) i.2]) w
  simpa only [sideAddress, spineAddress_eq, sideSubtree, readBushes, position_child, spatialSpine,
    List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h

private theorem no_cross_of_missing (b e y : Site 5) (ω : SpatialSample 5)
    (h : ¬ presentBond y ω b e) (w : List ℕ) (j : ℕ)
    (hw : w ++ [j] ∈ kestenTree ω.1) :
    ¬ crosses b e (position y ω.2 w) (position y ω.2 (w ++ [j])) := by
  intro hcross
  apply h
  apply (ambientTrace_adj_iff _ y ω.2).mpr
  exact ⟨w ++ [j], by simp, hw, by simpa using Descriptive.Tree.mem_of_append hw,
    by simpa only [List.dropLast_concat, crosses] using hcross⟩

private theorem sideSubtree_avoids (b e y : Site 5) (ω : SpatialSample 5)
    (h : ¬ presentBond y ω b e) (i : SideIndex) (hi : i.2 < (ω.1.1 i.1).1-1) :
    let x := spatialSpine y ω i.1
    let X := sideSubtree ω i
    ¬ crosses b e x (x + dirVec (X.2 [])) ∧ X ∈ avoids b e (x + dirVec (X.2 [])) := by
  constructor
  · have hw := (sideSubtree_tree_iff ω i [] hi).mpr (root_mem_ordinaryTree _)
    have he := no_cross_of_missing b e y ω h (spine ω.1 i.1) (sideOrdinal (ω.1.1 i.1) i.2)
      (by simpa [sideAddress, spineAddress_eq] using hw)
    simpa [spatialSpine, sideSubtree, readBushes, sideAddress, spineAddress_eq] using he
  · intro w j hw
    have ht := (sideSubtree_tree_iff ω i (w ++ [j]) hi).mpr hw
    have he := no_cross_of_missing b e y ω h (sideAddress ω.1.1 i w) j
      (by simpa [sideAddress, List.append_assoc] using ht)
    simpa only [show sideAddress ω.1.1 i w ++ [j] = sideAddress ω.1.1 i (w ++ [j]) by
      simp [sideAddress, List.append_assoc], sideSubtree_position] using he

def prefixIndices (m : MarkField) (N : ℕ) : Finset SideIndex :=
  (Finset.range N).sigma (fun n ↦ Finset.range ((m n).1-1))

def seenSideWords (ω : SpatialSample 5) (N : ℕ) (i : SideIndex) : Finset (List ℕ) :=
  (finite_depth (sideSubtree ω i).1 N).toFinset.image (sideAddress ω.1.1 i)

def seenSpineWords (m : MarkField) (N : ℕ) : Finset (List ℕ) :=
  (Finset.range N).image (spineAddress m)

def seenWords (ω : SpatialSample 5) (N : ℕ) : Finset (List ℕ) :=
  seenSpineWords ω.1.1 N ∪ (prefixIndices ω.1.1 N).biUnion (seenSideWords ω N)

private theorem spine_side_disjoint (ω : SpatialSample 5) (N : ℕ) :
    Disjoint (seenSpineWords ω.1.1 N) ((prefixIndices ω.1.1 N).biUnion (seenSideWords ω N)) := by
  refine Finset.disjoint_left.mpr ?_
  intro w hw hside
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hside
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hi
  cases n with
  | zero => simp [sideAddress, spineAddress, spine] at hu
  | succ n =>
    have hs := stepAddress_injective ω.1.1
      (show stepAddress ω.1.1 (.inr (i,u)) = stepAddress ω.1.1 (.inl n) from hu)
    contradiction

private theorem seenSideWords_disjoint (ω : SpatialSample 5) (N : ℕ) {i j : SideIndex}
    (h : i ≠ j) : Disjoint (seenSideWords ω N i) (seenSideWords ω N j) := by
  refine Finset.disjoint_left.mpr ?_
  intro w hi hj
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hi
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hj
  have he : (i,u) = (j,v) := sideAddress_injective ω.1.1 (hu.trans hv.symm)
  exact h (congrArg Prod.fst he)

private theorem seenWords_mem_tree (ω : SpatialSample 5) (N : ℕ) {w : List ℕ}
    (hw : w ∈ seenWords ω N) : w ∈ kestenTree ω.1 := by
  rcases Finset.mem_union.mp hw with hw | hw
  · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hw
    rw [spineAddress_eq]
    exact spine_mem_kestenTree ω.1 n
  · obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact (sideSubtree_tree_iff ω i u (Finset.mem_range.mp (Finset.mem_sigma.mp hi).2)).mpr
      ((Set.Finite.mem_toFinset _).mp hu).1

private theorem eventually_seenWords (ω : SpatialSample 5) {w : List ℕ} (hw : w ∈ kestenTree ω.1) :
    ∀ᶠ N in Filter.atTop, w ∈ seenWords ω N := by
  obtain ⟨n, hn, _⟩ := existsUnique_bush ω.1 hw
  obtain ⟨u, rfl⟩ := hn.2.1
  cases u with
  | nil =>
    filter_upwards [Filter.eventually_gt_atTop n] with N hN
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr hN, by simp [spineAddress_eq]⟩)
  | cons j u =>
    have hj : j < (ω.1.1 n).1 := by
      have hp : (spine ω.1 n ++ [j]) ++ u ∈ kestenTree ω.1 := by
        simpa only [List.append_assoc, List.singleton_append] using hw
      simpa [kestenDegree] using
        (child_mem_ordinaryTree _ _ _).mp (Descriptive.Tree.mem_of_append hp) |>.2
    have hm : j ≠ (ω.1.1 n).2.val := by
      intro hm
      exact hn.2.2 ⟨u, by simp [spine, hm, List.append_assoc]⟩
    obtain ⟨k, ⟨hk, he⟩, _⟩ := existsUnique_sideOrdinal (ω.1.1 n) hj hm
    let i : SideIndex := ⟨n,k⟩
    have hw' : sideAddress ω.1.1 i u ∈ kestenTree ω.1 := by
      simpa [i, sideAddress, spineAddress_eq, he] using hw
    have hu := (sideSubtree_tree_iff ω i u hk).mp hw'
    filter_upwards [Filter.eventually_gt_atTop n, Filter.eventually_gt_atTop u.length] with N hN huN
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr hN, Finset.mem_range.mpr hk⟩, Finset.mem_image.mpr
        ⟨u, (Set.Finite.mem_toFinset _).mpr ⟨hu, huN⟩, ?_⟩⟩
    simp [i, sideAddress, spineAddress_eq, he]

private theorem prefixProduct_of_missing (b e y : Site 5) (ω : SpatialSample 5)
    (Q : Finset (Site 5)) (γ : Site 5 → ℝ) (N : ℕ) (hγ : ∀ x ∉ Q, γ x = 0)
    (h : ¬ presentBond y ω b e) :
    prefixProduct y (fun x ↦ childScore b e x (fun v ↦ ordinaryScore b e v Q γ N))
      (fun x ↦ ENNReal.ofReal (Real.exp (γ x))) N (readKesten ω) =
      ENNReal.ofReal (Real.exp (score (seenWords ω N : Set (List ℕ)) (position y ω.2) Q γ)) := by
  let P := prefixIndices ω.1.1 N
  have hroot : (∑ w ∈ seenSpineWords ω.1.1 N, γ (position y ω.2 w)) =
      ∑ n ∈ Finset.range N, γ (spatialSpine y ω n) := by
    rw [seenSpineWords, Finset.sum_image (fun a _ b _ h ↦
      (spineAddress_length ω.1.1 a).symm.trans
        ((congrArg List.length h).trans (spineAddress_length ω.1.1 b)))]
    simp only [spineAddress_eq, spatialSpine]
  let d (i : SideIndex) :=
    score {w | w ∈ ordinaryTree (sideSubtree ω i).1 ∧ w.length < N}
      (position (spatialSpine y ω i.1 + dirVec ((sideSubtree ω i).2 [])) (sideSubtree ω i).2) Q γ
  have hside (i : SideIndex) :
      (∑ w ∈ seenSideWords ω N i, γ (position y ω.2 w)) = d i := by
    have hi : Function.Injective (sideAddress ω.1.1 i) := by
      intro a b h
      have he : (i,a) = (i,b) := sideAddress_injective ω.1.1 h
      exact congrArg Prod.snd he
    rw [seenSideWords, Finset.sum_image hi.injOn]
    simp only [sideSubtree_position]
    exact (score_eq_sum_addresses (finite_depth _ _) _ Q γ hγ).symm
  have hsum : score (seenWords ω N : Set (List ℕ)) (position y ω.2) Q γ =
      (∑ n ∈ Finset.range N, γ (spatialSpine y ω n)) + ∑ i ∈ P, d i := by
    rw [score_eq_sum_addresses (seenWords ω N).finite_toSet _ Q γ hγ, Finset.finite_toSet_toFinset,
      seenWords, Finset.sum_union (spine_side_disjoint ω N),
      Finset.sum_biUnion (fun _ _ _ _ h ↦ seenSideWords_disjoint ω N h), hroot]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ ↦ hside i))
  have hprd (n j : ℕ) (hj : j ∈ Finset.range ((ω.1.1 n).1-1)) :
      childScore b e (spatialSpine y ω n) (fun v ↦ ordinaryScore b e v Q γ N) (sideSubtree ω ⟨n,j⟩) =
        ENNReal.ofReal (Real.exp (d ⟨n,j⟩)) := by
    obtain ⟨hc, ha⟩ := sideSubtree_avoids b e y ω h ⟨n,j⟩ (Finset.mem_range.mp hj)
    simp only [childScore, ite_eq_right hc, ordinaryScore, ite_eq_left ha, d]
  rw [hsum, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), Real.exp_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
    prefixProduct, Finset.prod_mul_distrib]
  simp only [P, prefixIndices, Finset.prod_sigma, readKesten, sampledSpine_eq]
  congr 1
  apply Finset.prod_congr rfl
  intro n _
  exact Finset.prod_congr rfl (fun j hj ↦ hprd n j hj)

private theorem measurableSet_missingBond (b e y : Site 5) :
    MeasurableSet {ω : SpatialSample 5 | ¬ presentBond y ω b e} := by
  have hset : {ω : SpatialSample 5 | ¬ presentBond y ω b e} =
      ⋂ w : List ℕ, ⋂ j : ℕ,
        ({ω : SpatialSample 5 | w ++ [j] ∈ kestenTree ω.1} ∩
          {ω | crosses b e (position y ω.2 w) (position y ω.2 (w ++ [j]))})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff]
    refine ⟨fun hm w j H ↦ no_cross_of_missing b e y ω hm w j H.1 H.2, ?_⟩
    intro H hp
    obtain ⟨w, hw⟩ := (ambientTrace_adj_iff _ y ω.2).mp hp
    induction w using List.reverseRecOn with
    | nil => exact hw.1 rfl
    | append_singleton w j _ => exact H w j ⟨hw.2.1, by simpa [crosses] using hw.2.2.2⟩
  rw [hset]
  exact .iInter fun w ↦ .iInter fun j ↦
    ((measurable_fst (measurableSet_mem_kestenTree _)).inter
      (measurableSet_crosses ((measurable_position y w).comp measurable_snd)
        ((measurable_position y (w ++ [j])).comp measurable_snd) b e)).compl

private theorem missingBond_moment (p : CriticalOffspring) (b e y : Site 5)
    (Q : Finset (Site 5)) (γ h : Site 5 → ℝ) (hγ : ∀ x ∉ Q, γ x = 0)
    (hh : 0 ≤ h)
    (hbudget : ∀ x, childBondAvoidance p b e x + bondAverage b e h x ≤ 1)
    (hpoisson : ∀ x, γ x * (ordinaryBondAvoidance p b e x + h x) ≤ h x - walkOp h x)
    {k : ℕ} (hk : 2 ≤ k)
    (hgap : ∀ x, γ x ≤ (p.sizeBiased k).toReal *
      (1 - (childBondAvoidance p b e x + bondAverage b e h x)))
    (A : Set (ℕ → Site 5)) (hA : MeasurableSet A) :
    (∫⁻ ω : SpatialSample 5, if spatialSpine y ω ∈ A ∧ ¬ presentBond y ω b e then
      ENNReal.ofReal (Real.exp (∑ x ∈ Q, γ x * (particleLocalTime y ω x).toReal)) else 0
        ∂spatialLaw p 5) ≤ spatialLaw p 5 (spatialSpine y ⁻¹' A) := by
  let H (N : ℕ) (ω : SpatialSample 5) :=
    if spatialSpine y ω ∈ A then prefixProduct y
      (fun x ↦ childScore b e x (fun v ↦ ordinaryScore b e v Q γ N))
      (fun x ↦ ENNReal.ofReal (Real.exp (γ x))) N (readKesten ω) else 0
  have hsp : Measurable (spatialSpine y) := by
    have hp : Measurable (fun ω : SpatialSample 5 ↦ readSpine ω.1.1 ω.2) :=
      (measurable_fst.comp measurable_snd).comp (readKesten_preserving p).measurable
    have heq := funext (sampledSpine_eq y)
    exact heq ▸ (measurable_sampledSpine y).comp hp
  have hH (N : ℕ) : Measurable (H N) :=
    Measurable.ite (hsp hA) ((measurable_prefixProduct y _
      (fun x ↦ measurable_childScore b e x _ (fun v ↦ measurable_ordinaryScore b e v Q γ N))
      _ N).comp (readKesten_preserving p).measurable) measurable_const
  have hbound (N : ℕ) : (∫⁻ ω, H N ω ∂spatialLaw p 5) ≤ spatialLaw p 5 (spatialSpine y ⁻¹' A) :=
    lintegral_prefixProduct_le p y _ (fun x ↦ measurable_childScore b e x _
      (fun v ↦ measurable_ordinaryScore b e v Q γ N)) _
      (ordinaryMoment_spine_factor p b e Q γ h N hγ hh hbudget hpoisson hk hgap) N A hA
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := Filter.atTop) hH).trans
    (Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hbound).frequently))
  filter_upwards [finite_particles_at_all_sites p (by norm_num : 4 < 5) y] with ω hω
  by_cases hmiss : spatialSpine y ω ∈ A ∧ ¬ presentBond y ω b e
  · have he : ∀ᶠ N in Filter.atTop, ∀ x ∈ Q,
        localTime (seenWords ω N : Set (List ℕ)) (position y ω.2) x = particleLocalTime y ω x := by
      rw [Finset.eventually_all]
      intro x _
      have hs : ∀ᶠ N in Filter.atTop, ∀ w ∈ (hω x).toFinset, w ∈ seenWords ω N := by
        rw [Finset.eventually_all]
        exact fun w hw ↦ eventually_seenWords ω ((hω x).mem_toFinset.mp hw).1
      filter_upwards [hs] with N hN
      unfold localTime particleLocalTime
      apply tsum_congr
      intro w
      by_cases hw : w ∈ kestenTree ω.1 ∧ position y ω.2 w = x
      · have hx := hN w ((hω x).mem_toFinset.mpr hw)
        simp [hw, hx]
      · have hn : ¬ (w ∈ seenWords ω N ∧ position y ω.2 w = x) :=
          fun h' ↦ hw ⟨seenWords_mem_tree ω N h'.1, h'.2⟩
        simp [hw, hn]
    have heq : (fun N ↦ H N ω) =ᶠ[Filter.atTop]
        fun _ ↦ ENNReal.ofReal (Real.exp (∑ x ∈ Q, γ x * (particleLocalTime y ω x).toReal)) := by
      filter_upwards [he] with N hN
      simp only [H, hmiss.1, ite_true, prefixProduct_of_missing b e y ω Q γ N hγ hmiss.2, score]
      congr 2
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hN x hx]
    simp [hmiss, Filter.liminf_congr heq]
  · simp [hmiss]

/-! ### The random signs -/

private def bitLaw : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private instance bitProbability : IsProbabilityMeasure bitLaw := by unfold bitLaw; infer_instance

private def signLaw (I : Type*) : Measure (I → Bool) := BranchingProcess.fieldMeasure bitLaw

private instance signProbability (I : Type*) : IsProbabilityMeasure (signLaw I) := by
  unfold signLaw
  infer_instance

private def bitSign (a : Bool) : ℝ := if a then 1 else -1

private def signSum {I : Type*} (S : Finset I) (w : I → ℝ) (ε : I → Bool) : ℝ :=
  ∑ i ∈ S, w i * bitSign (ε i)

private theorem integral_bitLaw (f : Bool → ℝ) : (∫ b, f b ∂bitLaw) = (f false + f true) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  norm_num [measureReal_def, bitLaw, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  ring

private theorem integral_sign_coord {I : Type*} (i : I) (f : Bool → ℝ) :
    (∫ ε : I → Bool, f (ε i) ∂signLaw I) = (f false + f true) / 2 := by
  have hm : MeasurePreserving (fun ε : I → Bool ↦ ε i) (signLaw I) bitLaw :=
    ⟨measurable_pi_apply _, BranchingProcess.map_coord _ _⟩
  rw [← integral_bitLaw, ← hm.map_eq,
    integral_map hm.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

private theorem signSum_moments {I : Type*} [Fintype I] (S : Finset I) (w : I → ℝ) :
    (∫ ε : I → Bool, signSum S w ε ^ 2 ∂signLaw I) = ∑ i ∈ S, w i ^ 2 ∧
    (∫ ε : I → Bool, signSum S w ε ^ 4 ∂signLaw I) ≤ 3 * (∑ i ∈ S, w i ^ 2) ^ 2 := by
  let μ := signLaw I
  let F (i : I) (ε : I → Bool) := w i * bitSign (ε i)
  have hm (i : I) : Measurable (F i) :=
    (measurable_of_countable (fun b : Bool ↦ w i * bitSign b)).comp (measurable_pi_apply i)
  have hi : iIndepFun F μ := (BranchingProcess.coord_iIndepFun bitLaw).comp
    (fun i b ↦ w i * bitSign b) (fun _ ↦ measurable_of_countable _)
  induction S using Finset.induction_on with
  | empty => simp [signSum]
  | @insert i S hS ih =>
    let Y := F i
    let Z := signSum S w
    let m := ∑ i ∈ S, w i ^ 2
    have hmY : Measurable Y := hm i
    have hmZ : Measurable Z := S.measurable_sum (fun j _ ↦ hm j)
    have hZ : (∑ j ∈ S, F j) = Z := by
      funext ε
      simp [Finset.sum_apply, Z, signSum, F]
    have hYZ : IndepFun Y Z μ := by
      rw [← hZ]
      exact (hi.indepFun_finsetSum_of_notMem hm hS).symm
    have hfac (k l : ℕ) :
        (∫ ε, Y ε ^ k * Z ε ^ l ∂μ) = (∫ ε, Y ε ^ k ∂μ) * ∫ ε, Z ε ^ l ∂μ := by
      have h := hYZ.comp (φ := fun t : ℝ ↦ t^k) (ψ := fun t : ℝ ↦ t^l)
        (by fun_prop) (by fun_prop)
      exact h.integral_fun_mul_eq_mul_integral
        (hmY.pow_const k).aestronglyMeasurable (hmZ.pow_const l).aestronglyMeasurable
    have hY (k : ℕ) : (∫ ε, Y ε ^ k ∂μ) =
        ((-w i) ^ k + w i ^ k) / 2 := by
      change (∫ ε : I → Bool, (fun b ↦ (w i * bitSign b)^k) (ε i) ∂signLaw I) = _
      rw [integral_sign_coord i (fun b : Bool ↦ (w i * bitSign b)^k)]
      simp [bitSign]
    have hY1 : (∫ ε, Y ε ∂μ) = 0 := by simpa using hY 1
    have hY2 : (∫ ε, Y ε ^ 2 ∂μ) = w i ^ 2 := by rw [hY]; ring
    have hY3 : (∫ ε, Y ε ^ 3 ∂μ) = 0 := by rw [hY]; ring
    have hY4 : (∫ ε, Y ε ^ 4 ∂μ) = w i ^ 4 := by rw [hY]; ring
    have hZ2 : (∫ ε, Z ε ^ 2 ∂μ) = m := ih.1
    have hZ4 : (∫ ε, Z ε ^ 4 ∂μ) ≤ 3 * m ^ 2 := ih.2
    have hYZ0 : (∫ ε, Y ε * Z ε ∂μ) = 0 := by simpa [hY1] using hfac 1 1
    have hYZ1 : (∫ ε, Y ε ^ 3 * Z ε ∂μ) = 0 := by simpa [hY3] using hfac 3 1
    have hYZ2 : (∫ ε, Y ε ^ 2 * Z ε ^ 2 ∂μ) = w i ^ 2 * m := by
      simpa [hY2, hZ2] using hfac 2 2
    have hYZ3 : (∫ ε, Y ε * Z ε ^ 3 ∂μ) = 0 := by simpa [hY1] using hfac 1 3
    have he (ε : I → Bool) : signSum (insert i S) w ε = Y ε + Z ε := Finset.sum_insert hS
    simp only [he, Finset.sum_insert hS]
    change (∫ ε, (Y ε + Z ε)^2 ∂μ) = w i ^ 2 + m ∧
      (∫ ε, (Y ε + Z ε)^4 ∂μ) ≤ 3 * (w i ^ 2 + m)^2
    constructor
    · simp_rw [show ∀ a b : ℝ, (a+b)^2 = a^2 + 2*(a*b) + b^2 from by intros; ring]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, hY2, hYZ0, hZ2]
      ring
    · simp_rw [show ∀ a b : ℝ, (a+b)^4 = a^4 + 4*(a^3*b) + 6*(a^2*b^2) +
        4*(a*b^3) + b^4 from by intros; ring]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hY4, hYZ1, hYZ2, hYZ3]
      nlinarith only [hZ4, sq_nonneg (w i ^ 2)]

private theorem half_square_probability {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) {m : ℝ} (hm : 0 < m)
    (hmean : (∫ ω, X ω ∂μ) = m) (hsq : (∫ ω, X ω ^ 2 ∂μ) ≤ 3 * m ^ 2) :
    1/12 ≤ μ.real {ω | m/2 < X ω} := by
  let A := {ω | m/2 < X ω}
  let I : Ω → ℝ := A.indicator 1
  have hA : MeasurableSet A := (Set.toFinite _).measurableSet
  have hpt (ω : Ω) : X ω ≤ m/2 + X ω * I ω := by
    by_cases h : ω ∈ A
    · simp [I, h]
      positivity
    · simpa [I, h] using (not_lt.mp h)
  have hlow : m/2 ≤ ∫ ω, X ω * I ω ∂μ := by
    have ht := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, hmean] at ht
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at ht
    linarith only [ht]
  have hI : ∫ ω, I ω ∂μ = μ.real A := by simp [I, hA, measureReal_def]
  have hn : 0 ≤ ∫ ω, (X ω - 6*m*I ω)^2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have he (ω : Ω) : (X ω - 6*m*I ω)^2 =
      X ω ^ 2 - (12*m) * (X ω * I ω) + (36*m^2) * I ω := by
    have hi : I ω ^ 2 = I ω := by by_cases h : ω ∈ A <;> simp [I, h]
    calc
      _ = X ω ^ 2 - (12*m) * (X ω * I ω) + (36*m^2) * I ω ^ 2 := by ring
      _ = _ := by rw [hi]
  simp_rw [he] at hn
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, hI] at hn
  have hh : (1/12 : ℝ) * (36*m^2) ≤ μ.real A * (36*m^2) := by
    nlinarith only [hn, hsq, mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 12*m)]
  exact le_of_mul_le_mul_right hh (by positivity)

private theorem bitFlip_preserving : MeasurePreserving Bool.not bitLaw bitLaw := by
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton _),
    show Bool.not ⁻¹' ({b} : Set Bool) = {Bool.not b} by
      ext a
      cases a <;> cases b <;> simp]
  simp [bitLaw, PMF.uniformOfFintype_apply]

private theorem flipSigns_preserving (I : Type*) :
    MeasurePreserving (fun ε : I → Bool ↦ fun i ↦ !(ε i)) (signLaw I) (signLaw I) := by
  have hm : Measurable (fun ε : I → Bool ↦ fun i ↦ !(ε i)) :=
    Measurable.of_eval fun i ↦ bitFlip_preserving.measurable.comp (measurable_pi_apply i)
  refine ⟨hm, Measure.eq_infinitePi (fun _ ↦ bitLaw) fun S t ht ↦ ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun i _ ↦ ht i),
    show (fun ε : I → Bool ↦ fun i ↦ !(ε i)) ⁻¹' Set.pi (↑S) t =
      Set.pi (↑S) (fun i ↦ Bool.not ⁻¹' t i) from rfl,
    signLaw, BranchingProcess.fieldMeasure, Measure.infinitePi_pi _ (fun i _ ↦ bitFlip_preserving.measurable (ht i))]
  exact Finset.prod_congr rfl (fun i _ ↦ bitFlip_preserving.measure_preimage (ht i).nullMeasurableSet)

private theorem signSum_lower_probability {I : Type*} [Fintype I] (S : Finset I)
    (w : I → ℝ) {m : ℝ} (hm : m = ∑ i ∈ S, w i ^ 2) (hmpos : 0 < m) :
    1/24 ≤ (signLaw I).real {ε | Real.sqrt (m/2) < signSum S w ε} := by
  let μ := signLaw I
  let X := signSum S w
  let t := Real.sqrt (m/2)
  let A := {ε | t < X ε}
  let B := {ε | X ε < -t}
  have hA : MeasurableSet A := (Set.toFinite _).measurableSet
  have hc (ε : I → Bool) : X (fun i ↦ !(ε i)) = - X ε := by
    simp [X, signSum, ← Finset.sum_neg_distrib, ← mul_neg, show ∀ b : Bool,
      bitSign (!b) = - bitSign b by intro b; cases b <;> norm_num [bitSign]]
  have hf : (fun ε : I → Bool ↦ fun i ↦ !(ε i)) ⁻¹' A = B := by
    ext ε
    change t < X (fun i ↦ !(ε i)) ↔ X ε < -t
    rw [hc]
    constructor <;> intro h <;> linarith only [h]
  have hmass : μ.real A = μ.real B := by
    change (signLaw I A).toReal = (signLaw I B).toReal
    rw [← (flipSigns_preserving I).measure_preimage hA.nullMeasurableSet, hf]
  have he : {ε | m/2 < X ε ^ 2} ⊆ A ∪ B := by
    intro ε hε
    by_contra! h
    have h₁ : X ε ≤ t := le_of_not_gt (fun h' ↦ h (Or.inl h'))
    have h₂ : -t ≤ X ε := le_of_not_gt (fun h' ↦ h (Or.inr h'))
    have hs := pow_le_pow_left₀ (abs_nonneg (X ε)) (abs_le.2 ⟨h₂, h₁⟩) 2
    rw [sq_abs, Real.sq_sqrt (by positivity : 0 ≤ m/2)] at hs
    exact (not_lt_of_ge hs hε)
  obtain ⟨h₂, h₄⟩ := signSum_moments S w
  have hh := half_square_probability μ (fun ε ↦ X ε ^ 2) hmpos
    (h₂.trans hm.symm) (by simpa only [X, hm, ← pow_mul] using h₄)
  have hb := (measureReal_mono (μ := μ) he).trans (measureReal_union_le A B)
  linarith only [hh, hb, hmass]

private theorem signSum_subgaussian {I : Type*} (S : Finset I) (w : I → ℝ) :
    HasSubgaussianMGF (signSum S w) (∑ i ∈ S, (⟨w i ^ 2, sq_nonneg _⟩ : ℝ≥0)) (signLaw I) := by
  have h (i : I) : HasSubgaussianMGF (fun ε : I → Bool ↦ bitSign (ε i)) 1 (signLaw I) := by
    have hm : Measurable (fun ε : I → Bool ↦ bitSign (ε i)) :=
      (measurable_of_countable bitSign).comp (measurable_pi_apply i)
    have hi : ∀ᵐ ε : I → Bool ∂signLaw I, bitSign (ε i) ∈ Set.Icc (-1 : ℝ) 1 :=
      ae_of_all _ fun ε ↦ by cases (ε i) <;> norm_num [bitSign]
    have hz : (∫ ε : I → Bool, bitSign (ε i) ∂signLaw I) = 0 := by
      rw [integral_sign_coord]
      norm_num [bitSign]
    have hs := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm.aemeasurable hi hz
    have he : (‖(1 : ℝ) - (-1)‖₊ / 2)^2 = (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      push_cast
      norm_num [Real.norm_eq_abs]
    rwa [he] at hs
  exact HasSubgaussianMGF.sum_of_iIndepFun
    ((BranchingProcess.coord_iIndepFun (ι := I) bitLaw).comp (fun i b ↦ w i * bitSign b)
      (fun _ ↦ measurable_of_countable _))
    (fun i _ ↦ by
      change HasSubgaussianMGF (fun ε : I → Bool ↦ w i * bitSign (ε i))
        ⟨w i ^ 2, sq_nonneg _⟩ (signLaw I)
      have hi := (h i).const_mul (w i)
      have he : (⟨w i ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = ⟨w i ^ 2, sq_nonneg _⟩ := mul_one _
      exact he ▸ hi)

private theorem signSum_upper_probability {I : Type*} [Fintype I] (S : Finset I) (w : I → ℝ)
    {K L : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (hvar : ∑ i ∈ S, w i ^ 2 ≤ K) :
    (signLaw I).real {ε | L < |signSum S w ε|} ≤ 2 * Real.exp (-L ^ 2 / (2*K)) := by
  let C : ℝ≥0 := ⟨K,hK.le⟩
  have hs := signSum_subgaussian S w
  have hs' : HasSubgaussianMGF (signSum S w) C (signLaw I) := by
    refine ⟨hs.integrable_exp_mul, fun t ↦ (hs.mgf_le t).trans ?_⟩
    apply Real.exp_le_exp.2
    gcongr
    exact NNReal.coe_le_coe.mp
      ((NNReal.coe_sum S (fun i ↦ (⟨w i ^ 2, sq_nonneg _⟩ : ℝ≥0))).trans_le hvar)
  have hsub : {ε | L < |signSum S w ε|} ⊆
      {ε | L ≤ signSum S w ε} ∪ {ε | L ≤ -signSum S w ε} := by
    intro ε hε
    change L < |signSum S w ε| at hε
    by_cases h : 0 ≤ signSum S w ε
    · exact Or.inl (by simpa [abs_of_nonneg h] using hε.le)
    · exact Or.inr (by simpa [abs_of_neg (lt_of_not_ge h)] using hε.le)
  have ha : (signLaw I).real {ε | L ≤ signSum S w ε} ≤ Real.exp (-L^2/(2*K)) := hs'.measure_ge_le hL
  have hb : (signLaw I).real {ε | L ≤ -signSum S w ε} ≤ Real.exp (-L^2/(2*K)) :=
    hs'.neg.measure_ge_le hL
  have hh := (measureReal_mono (μ := signLaw I) hsub).trans (measureReal_union_le _ _)
  exact hh.trans ((add_le_add ha hb).trans_eq (by ring))

private def logScale (R : ℝ) : ℝ := Real.sqrt (Real.log (2*R) / Real.log 2)

private theorem logScale_ge_one {R : ℝ} (hR : 1 ≤ R) : 1 ≤ logScale R := by
  have h : (1 : ℝ) ≤ Real.log (2*R) / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).2 (by
      rw [one_mul]
      exact Real.log_le_log (by norm_num) (by linarith))
  simpa [logScale] using Real.sqrt_le_sqrt h

private def signedField (Q : Finset (Site 5)) (ε : Q → Bool) (x : Site 5) : ℝ :=
  if hx : x ∈ Q then bitSign (ε ⟨x,hx⟩) else 0

private theorem abs_signedField_le (Q : Finset (Site 5)) (ε : Q → Bool) (x : Site 5) :
    |signedField Q ε x| ≤ 1 := by
  unfold signedField
  split_ifs with hx
  · cases (ε ⟨x,hx⟩) <;> norm_num [bitSign]
  · simp

private theorem green_sign_sum (Q : Finset (Site 5)) (ε : Q → Bool) (a : Site 5 → ℝ) (x : Site 5) :
    greenPotential Q (fun v ↦ a v * signedField Q ε v) x =
      signSum Finset.univ (fun v : Q ↦ green5 x v * a v) ε := by
  rw [greenPotential, ← Finset.sum_coe_sort]
  simp [signSum, signedField, mul_assoc]

private theorem exists_goodSigns :
    ∃ L : ℝ, 0 < L ∧ ∀ (a : Site 5 → ℝ), (∀ x, a x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (z : Site 5) (R : ℝ), 1 ≤ R →
        let Q := latticeCube z R
        (signLaw Q).real {ε | ¬ ∀ x ∈ Q,
          |greenPotential Q (fun v ↦ a v * signedField Q ε v) x| ≤ L * logScale R} ≤ 1/48 := by
  let K := 1 + ∑' v : Site 5, srwGreenInf 5 v ^ 2
  have hK : 0 < K := by
    dsimp [K]
    have hn : 0 ≤ ∑' v : Site 5, srwGreenInf 5 v ^ 2 := tsum_nonneg (fun _ ↦ sq_nonneg _)
    linarith only [hn]
  let L := Real.sqrt (40 * K * Real.log 2)
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos (by norm_num)))
  refine ⟨L, hL, ?_⟩
  intro a ha z R hR
  let Q := latticeCube z R
  let g (x : Site 5) (ε : Q → Bool) := greenPotential Q (fun v ↦ a v * signedField Q ε v) x
  let bad (x : Site 5) : Set (Q → Bool) := {ε | L * logScale R < |g x ε|}
  have hlog : 0 < Real.log (2*R) := Real.log_pos (by linarith)
  have hexp : Real.exp (-(L * logScale R)^2 / (2*K)) = ((2*R)^20)⁻¹ := by
    rw [mul_pow, show L ^ 2 = 40*K*Real.log 2 from
      Real.sq_sqrt (by positivity), logScale, Real.sq_sqrt (by positivity)]
    have he : -(40*K*Real.log 2 * (Real.log (2*R) / Real.log 2)) / (2*K) =
        -(20 * Real.log (2*R)) := by
      field_simp [(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne', hK.ne']
      ring
    rw [he, Real.exp_neg, show (20 : ℝ) = (20 : ℕ) from rfl, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hvar (x : Site 5) : ∑ v : Q, (green5 x v * a v)^2 ≤ K := by
    calc
      _ ≤ ∑ v : Q, green5 x v ^ 2 := Finset.sum_le_sum fun v _ ↦ by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (ha _).1 (ha _).2)
      _ ≤ ∑' v : Site 5, srwGreenInf 5 v ^ 2 := by
        rw [Finset.sum_coe_sort Q (fun v : Site 5 ↦ green5 x v ^ 2)]
        change (∑ v ∈ Q, srwGreenInf 5 (x-v)^2) ≤ _
        rw [← Finset.sum_image (f := fun v ↦ srwGreenInf 5 v^2) (sub_right_injective.injOn)]
        exact (summable_srwGreenInf_sq 0).sum_le_tsum _ (fun v _ ↦ sq_nonneg _)
      _ ≤ K := by dsimp [K]; linarith
  have hb (x : Site 5) : (signLaw Q).real (bad x) ≤ 2 / (2*R)^20 := by
    simp only [bad, g, green_sign_sum]
    have h := signSum_upper_probability Finset.univ (fun v : Q ↦ green5 x v * a v) hK
      (mul_nonneg hL.le (zero_le_one.trans (logScale_ge_one hR))) (hvar x)
    rwa [hexp, ← div_eq_mul_inv] at h
  change (signLaw Q).real {ε | ¬ ∀ x ∈ Q, |g x ε| ≤ L * logScale R} ≤ _
  have he : {ε | ¬ ∀ x ∈ Q, |g x ε| ≤ L * logScale R} = ⋃ x ∈ Q, bad x := by
    ext ε
    simp [bad, not_le]
  rw [he]
  have hcard : (Q.card : ℝ) ≤ (3 * R)^5 :=
    (card_latticeCube_le z (show 0 ≤ R by positivity)).trans (by gcongr; linarith)
  have hpow : R^5 ≤ R^20 := pow_le_pow_right₀ hR (by norm_num)
  calc
    _ ≤ ∑ x ∈ Q, (signLaw Q).real (bad x) := measureReal_biUnion_finset_le Q bad
    _ ≤ ∑ _x ∈ Q, 2 / (2*R)^20 := Finset.sum_le_sum fun x _ ↦ hb x
    _ = (Q.card : ℝ) * (2 / (2*R)^20) := by simp [nsmul_eq_mul]
    _ ≤ (3*R)^5 * (2 / (2*R)^20) := by gcongr
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_pow, mul_pow]
      norm_num at *
      linarith only [hpow, pow_nonneg (show 0 ≤ R by positivity) 5]

private theorem dist_step_le_one (x : Site 5) (a : Dir 5) : dist x (x + dirVec a) ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  obtain ⟨j,b⟩ := a
  rw [Int.dist_eq']
  cases b <;> by_cases h : i = j <;>
    simp [dirVec_eq_unit, dirVec_eq_neg_unit, unit, Pi.single, h]

private theorem radialWeight_neighbor (z x : Site 5) (R : ℝ) (hR : 1 ≤ R) (d : Dir 5) :
    radialWeight z R (x + dirVec d) ≤ 8 * radialWeight z R x := by
  have h := (dist_triangle x (x + dirVec d) z).trans
    (add_le_add_left (dist_step_le_one x d) _)
  have hhalf : (R + dist x z)/2 ≤ R + dist (x + dirVec d) z := by
    linarith only [h, hR, dist_nonneg (x := x + dirVec d) (y := z)]
  calc
    _ ≤ 1 / (((R + dist x z)/2)^3) := by unfold radialWeight; gcongr
    _ = _ := by unfold radialWeight; field_simp; ring

private theorem walkOp_radialWeight (z x : Site 5) (R : ℝ) (hR : 1 ≤ R) :
    walkOp (radialWeight z R) x ≤ 8 * radialWeight z R x := by
  rw [walkOp_eq_sum_dir]
  calc
    _ ≤ (∑ _d : Dir 5, 8 * radialWeight z R x) / (2 * (5 : ℝ)) := by
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun d _ ↦ radialWeight_neighbor z x R hR d) (by norm_num)
    _ = _ := by simp [Dir, Fintype.card_prod, nsmul_eq_mul]; ring

/-! ### The supersolution and occupation tail -/

private theorem goodSigns_supersolution (p : CriticalOffspring) (L c B : ℝ)
    (hL : 0 < L) (hc : 0 < c) (hB : 0 < B)
    (hΨ : ∀ (z x : Site 5) (R : ℝ), 1 ≤ R →
      greenPotential (latticeCube z (2*R)) (fun _ ↦ 1) x ≤ B * R ^ 5 * radialWeight z R x)
    {k : ℕ} (hq : 0 < (p.sizeBiased k).toReal) :
    ∃ β : ℝ, 0 < β ∧ ∀ (z b e : Site 5) (R : ℝ), 1 ≤ R →
      (∀ x, c * radialWeight z R x ≤ 1 - childBondAvoidance p b e x) →
      ∀ (V : Site 5 → ℝ), (∀ x ∉ latticeCube z R, V x = 0) → (∀ x, |V x| ≤ 1) →
        (∀ x ∈ latticeCube z R, |greenPotential (latticeCube z R)
          (fun v ↦ ordinaryBondAvoidance p b e v * V v) x| ≤ L * logScale R) →
        let γ (x : Site 5) := (β / (logScale R * R^3)) * V x
        ∃ h : Site 5 → ℝ, 0 ≤ h ∧
          (∀ x, childBondAvoidance p b e x + bondAverage b e h x ≤ 1) ∧
          (∀ x, γ x * (ordinaryBondAvoidance p b e x + h x) ≤ h x - walkOp h x) ∧
          ∀ x, γ x ≤ (p.sizeBiased k).toReal *
            (1 - (childBondAvoidance p b e x + bondAverage b e h x)) := by
  let q := (p.sizeBiased k).toReal
  let θ := c / (32*B)
  let β := min (θ/(2*L)) (min (1/(2*B)) (q*c/16))
  have hθ : 0 < θ := by positivity
  have hβ : 0 < β := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hβL : β * L ≤ θ / 2 := by
    have h := min_le_left (θ/(2*L)) (min (1/(2*B)) (q*c/16))
    exact (le_div_iff₀ (by positivity : 0 < 2*L)).mp h |> fun h' ↦ by linarith
  have hβB : 2 * B * β ≤ 1 := by
    have h : β ≤ 1/(2*B) := (min_le_right _ _).trans (min_le_left _ _)
    have he := (le_div_iff₀ (by positivity : 0 < 2*B)).mp h
    linarith
  have hβq : β ≤ q*c/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β, hβ, ?_⟩
  intro z b e R hR hdeficit V hV hV1 hgood
  let S := logScale R
  let rate := β/(S*R^3)
  let Q := latticeCube z R
  let Q' := latticeCube z (2*R)
  let a := ordinaryBondAvoidance p b e
  let t := childBondAvoidance p b e
  let Ψ := greenPotential Q' (fun _ ↦ 1)
  let u := greenPotential Q (fun v ↦ a v * V v)
  let h (x : Site 5) := rate * u x + (θ/R^5) * Ψ x
  let D := radialWeight z R
  have hR0 : 0 < R := by positivity
  have hS : 1 ≤ S := logScale_ge_one hR
  have hS0 : 0 < S := by linarith
  have hrate : 0 ≤ rate := by positivity
  have hrate' : rate ≤ β/R^3 := by dsimp [rate]; gcongr; exact le_mul_of_one_le_left (by positivity) hS
  have hU (x : Site 5) : |u x| ≤ (L*S/R^2) * Ψ x :=
    signPotential_domination z hR _ (by positivity) hgood x
  have hΨ0 (x : Site 5) : 0 ≤ Ψ x :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (green5_nonneg _ _) zero_le_one
  have hrateS : rate * (L*S/R^2) ≤ θ/R^5 := by
    calc
      _ = (β*L)/R^5 := by dsimp [rate]; field_simp
      _ ≤ _ := by gcongr; linarith only [hβL, hθ]
  have hh (x : Site 5) : |rate * u x| ≤ (θ/R^5) * Ψ x := by
    rw [abs_mul, abs_of_nonneg hrate]
    exact (mul_le_mul_of_nonneg_left (hU x) hrate).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrateS (hΨ0 x))
  have hh0 : 0 ≤ h := fun x ↦ by have he := (abs_le.mp (hh x)).1; dsimp [h]; linarith
  have hhD (x : Site 5) : h x ≤ 2*θ*B*D x := by
    calc
      _ ≤ (θ/R^5) * Ψ x + (θ/R^5) * Ψ x :=
        add_le_add_left (abs_le.mp (hh x)).2 _
      _ = (2*θ/R^5) * Ψ x := by ring
      _ ≤ (2*θ/R^5) * (B*R^5*D x) := mul_le_mul_of_nonneg_left (hΨ z x R hR) (by positivity)
      _ = _ := by field_simp
  have hD (x : Site 5) : D x ≤ 1/R^3 := by dsimp [D, radialWeight]; gcongr; linarith [dist_nonneg (x := x) (y := z)]
  have hQ (x : Site 5) (hx : x ∈ Q) : 1 / (8*R^3) ≤ D x := by
    have hd := (mem_latticeCube_iff_dist_le _ _ (show 0 ≤ R by positivity)).mp hx
    have hd' : dist x z ≤ R := by rwa [dist_comm]
    calc
      _ = 1/(2*R)^3 := by ring
      _ ≤ _ := by dsimp [D, radialWeight]; gcongr; linarith
  have hP (x : Site 5) : bondAverage b e h x ≤ c*D x/2 := by
    calc
      _ ≤ walkOp h x := bondAverage_le_walk b e hh0 x
      _ ≤ walkOp (fun v ↦ 2*θ*B*D v) x := walkOp_mono5 hhD x
      _ = (2*θ*B)*walkOp D x := walkOp_mul5 _ D x
      _ ≤ (2*θ*B)*(8*D x) := mul_le_mul_of_nonneg_left (walkOp_radialWeight z x R hR) (by positivity)
      _ = _ := by dsimp [θ]; field_simp; ring
  have hslack (x : Site 5) : c * D x / 2 ≤ 1 - (t x + bondAverage b e h x) := by
    linarith only [hdeficit x, hP x]
  have h' (x : Site 5) :
      h x - walkOp h x = rate * a x * V x + (θ/R^5) * (if x ∈ Q' then 1 else 0) := by
    dsimp only [h]
    rw [walkOp_add5, walkOp_mul5, walkOp_mul5]
    have hu := greenPotential_poisson Q (fun v ↦ a v * V v) x
    have hp := greenPotential_poisson Q' (fun _ ↦ 1) x
    change u x - walkOp u x = _ at hu
    change Ψ x - walkOp Ψ x = _ at hp
    have he : (if x ∈ Q then a x * V x else 0) = a x * V x := by
      split_ifs with hx
      · rfl
      · rw [hV x hx, mul_zero]
    rw [he] at hu
    linear_combination rate * hu + (θ/R^5) * hp
  have hrateh (x : Site 5) : rate * h x ≤ θ/R^5 := by
    calc
      _ ≤ (β/R^3) * (2*θ*B*(1/R^3)) := by
        apply mul_le_mul hrate' ((hhD x).trans (mul_le_mul_of_nonneg_left (hD x) (by positivity)))
          (hh0 x) (by positivity)
      _ = θ * (2*B*β) / R^6 := by field_simp
      _ ≤ θ / R^6 := div_le_div_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left hβB hθ.le) (by positivity)
      _ ≤ _ := by gcongr; linarith
  refine ⟨h, hh0, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hD0 : 0 ≤ D x := by dsimp [D, radialWeight]; positivity
    linarith only [hslack x, mul_nonneg hc.le hD0]
  · change rate * V x * (a x + h x) ≤ _
    rw [h']
    by_cases hx : x ∈ Q
    · have hx' : x ∈ Q' := (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
        (((mem_latticeCube_iff_dist_le _ _ (by positivity)).mp hx).trans (by linarith))
      rw [ite_eq_left hx', mul_one]
      have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hV1 x)) hrate) (hh0 x)
      nlinarith only [hrateh x, he]
    · simp only [hV x hx, mul_zero, zero_mul, zero_add]
      split_ifs <;> positivity
  · change rate * V x ≤ q * (1 - (t x + bondAverage b e h x))
    by_cases hx : x ∈ Q
    · calc
        _ ≤ rate := by simpa using mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hV1 x)) hrate
        _ ≤ β/R^3 := hrate'
        _ ≤ (q*c/16)/R^3 := by gcongr
        _ = q*(c*(1/(8*R^3))/2) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hq.le
          have he : c*(1/(8*R^3))/2 ≤ c*D x/2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ x hx) hc.le) (by norm_num)
          exact he.trans (hslack x)
    · rw [hV x hx, mul_zero]
      have hD0 : 0 ≤ D x := by dsimp [D, radialWeight]; positivity
      exact mul_nonneg hq.le (by linarith only [hslack x, mul_nonneg hc.le hD0])

private theorem sign_occupation_tail (p : CriticalOffspring) (y z b e : Site 5) (R C s rate : ℝ)
    (hR : 1 ≤ R) (hs : 1 ≤ s) (hC : 0 < C) (hrate : 0 < rate)
    (hscale : s ≤ rate * (C * R^3 * Real.sqrt (Real.log (2*R)) * s) / 2)
    (A : Set (ℕ → Site 5)) (hA : MeasurableSet A) (Good : Set (latticeCube z R → Bool))
    (hgood : (signLaw (latticeCube z R)).real Goodᶜ ≤ 1/48)
    (hmom : ∀ ε ∈ Good,
      (∫⁻ ω : SpatialSample 5, if spatialSpine y ω ∈ A ∧ ¬ presentBond y ω b e then
        ENNReal.ofReal (Real.exp (∑ x ∈ latticeCube z R,
          (rate * signedField (latticeCube z R) ε x) * (particleLocalTime y ω x).toReal)) else 0
            ∂spatialLaw p 5) ≤ spatialLaw p 5 (spatialSpine y ⁻¹' A)) :
    spatialLaw p 5 ((spatialSpine y ⁻¹' A) ∩ largeOccupationAtMissingBond C y z b e R s) ≤
      ENNReal.ofReal (48 * Real.exp (-s)) * spatialLaw p 5 (spatialSpine y ⁻¹' A) := by
  let Q := latticeCube z R
  let ν := signLaw Q
  let μ := spatialLaw p 5
  let A' := spatialSpine y ⁻¹' A
  let E := A' ∩ largeOccupationAtMissingBond C y z b e R s
  let T := C * R^3 * Real.sqrt (Real.log (2*R)) * s
  let l (ω : SpatialSample 5) (x : Site 5) := (particleLocalTime y ω x).toReal
  let X (ε : Q → Bool) (ω : SpatialSample 5) := ∑ x ∈ Q, (rate * signedField Q ε x) * l ω x
  let H (ε : Q → Bool) (ω : SpatialSample 5) := if ε ∈ Good ∧ ω ∈ A' ∧ ¬ presentBond y ω b e
    then ENNReal.ofReal (Real.exp (X ε ω)) else 0
  have hsp : Measurable (spatialSpine y) := by
    have hp : Measurable (fun ω : SpatialSample 5 ↦ readSpine ω.1.1 ω.2) :=
      (measurable_fst.comp measurable_snd).comp (readKesten_preserving p).measurable
    exact (funext (sampledSpine_eq y)) ▸ (measurable_sampledSpine y).comp hp
  have hAm : MeasurableSet A' := hsp hA
  have hMiss := measurableSet_missingBond b e y
  have hE : MeasurableSet E := hAm.inter (hMiss.inter (measurableSet_lt measurable_const
    (Q.measurable_sum fun x _ ↦ (measurable_particleLocalTime y x).pow_const 2)))
  have hH : Measurable (Function.uncurry H) := by
    apply measurable_from_prod_countable_right
    intro ε
    by_cases h : ε ∈ Good
    · simp only [Function.uncurry_apply_pair, H, h, true_and]
      exact Measurable.ite (hAm.inter hMiss)
        ((Q.measurable_sum (fun x _ ↦
          (measurable_particleLocalTime y x).ennreal_toReal.const_mul _)).exp.ennreal_ofReal)
        measurable_const
    · simp [H, h]
  have hT : 0 < T := by
    have ht : 0 < Real.log (2*R) := Real.log_pos (by linarith)
    dsimp [T]
    positivity
  let d := ENNReal.ofReal (Real.exp s / 48)
  have hd : d ≠ 0 := by simp [d, Real.exp_pos s]
  have hdt : d ≠ ∞ := ENNReal.ofReal_ne_top
  have hpoint : ∀ᵐ ω ∂μ, E.indicator (fun _ ↦ d) ω ≤ ∫⁻ ε, H ε ω ∂ν := by
    filter_upwards [(meanOccupation p 5 (by norm_num)).2.2 y] with ω hfin
    by_cases hω : ω ∈ E
    · have ha : ω ∈ A' := hω.1
      have hb : ¬ presentBond y ω b e := hω.2.1
      let m := ∑ x ∈ Q, l ω x ^ 2
      have hm : T ^ 2 < m := by
        have ht : ENNReal.ofReal (T ^ 2) < ∑ x ∈ Q, (particleLocalTime y ω x) ^ 2 := hω.2.2
        have hlt (x : Site 5) : (particleLocalTime y ω x) ^ 2 ≠ ∞ :=
          ENNReal.pow_ne_top (hfin x).ne
        have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr (fun x _ ↦ hlt x))).mpr ht
        rw [ENNReal.toReal_ofReal (sq_nonneg T), ENNReal.toReal_sum (fun x _ ↦ hlt x)] at hh
        simpa only [ENNReal.toReal_pow, m, l] using hh
      have hm0 : 0 < m := (sq_pos_of_pos hT).trans hm
      let P : Set (Q → Bool) := {ε | Real.sqrt (m/2) <
        signSum Finset.univ (fun x : Q ↦ l ω x) ε}
      have hp : 1/24 ≤ ν.real P :=
        signSum_lower_probability Finset.univ (fun x : Q ↦ l ω x)
          (Finset.sum_coe_sort Q (fun x : Site 5 ↦ l ω x ^ 2)).symm hm0
      have hM : 1/48 ≤ ν.real (P ∩ Good) := by
        have hgoodm : MeasurableSet Good := (Set.toFinite _).measurableSet
        have he := measureReal_inter_add_sdiff (μ := ν) (s := P) hgoodm
        have hh := (measureReal_mono (μ := ν) (show P \ Good ⊆ Goodᶜ by
          intro ε h; exact h.2)).trans hgood
        linarith only [he, hh, hp]
      have hM' : ENNReal.ofReal (1/48) ≤ ν (P ∩ Good) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν (P ∩ Good))]
        exact ENNReal.ofReal_le_ofReal hM
      have ht : T/2 ≤ Real.sqrt (m/2) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith only [hm, sq_nonneg T]
      have hXs (ε : Q → Bool) (hε : ε ∈ P ∩ Good) : s ≤ X ε ω := by
        have hX : X ε ω = rate * signSum Finset.univ (fun x : Q ↦ l ω x) ε := by
          dsimp only [X]
          rw [← Finset.sum_coe_sort Q (fun x ↦ rate * signedField Q ε x * l ω x)]
          simp only [signSum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          have he : signedField Q ε x = bitSign (ε x) := dite_eq_left x.property
          rw [he]
          ring
        rw [hX]
        exact hscale.trans (by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (ht.trans (le_of_lt hε.1)) hrate.le)
      rw [Set.indicator_of_mem hω]
      calc
        d = ENNReal.ofReal (Real.exp s) * ENNReal.ofReal (1/48) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          simp only [d, div_eq_mul_inv, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp s) * ν (P ∩ Good) := by gcongr
        _ = ∫⁻ ε, (P ∩ Good).indicator (fun _ ↦ ENNReal.ofReal (Real.exp s)) ε ∂ν := by
          rw [lintegral_indicator (Set.toFinite _).measurableSet, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ _ := by
          apply lintegral_mono
          intro ε
          by_cases hε : ε ∈ P ∩ Good
          · simpa [H, hε, hε.2, ha, hb] using
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hXs ε hε))
          · simp [hε]
    · simp [hω]
  have htotal : d * μ E ≤ μ A' := by
    calc
      _ = ∫⁻ ω, E.indicator (fun _ ↦ d) ω ∂μ := by
        rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ω, ∫⁻ ε, H ε ω ∂ν ∂μ := lintegral_mono_ae hpoint
      _ = ∫⁻ ε, ∫⁻ ω, H ε ω ∂μ ∂ν := (lintegral_lintegral_swap hH.aemeasurable).symm
      _ ≤ ∫⁻ ε, μ A' ∂ν := by
        apply lintegral_mono
        intro ε
        by_cases hε : ε ∈ Good
        · simpa [H, hε, X, l, A'] using hmom ε hε
        · simp [H, hε]
      _ = μ A' := by simp
  change μ E ≤ ENNReal.ofReal (48 * Real.exp (-s)) * μ A'
  calc
    μ E = d⁻¹ * (d * μ E) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hd hdt, one_mul]
    _ ≤ d⁻¹ * μ A' := by gcongr
    _ = _ := by
      rw [show d⁻¹ = ENNReal.ofReal (48 * Real.exp (-s)) by
        dsimp [d]
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), Real.exp_neg]
        congr 1
        ring]

/-- Lemma 4.2, conditional on the single-child deficit of lines 959–966. -/
theorem emptyBondOccupation_of_zhuVisit {p : CriticalOffspring} :
    ZhuVisitBondDeficit p → EmptyBondOccupation p := by
  intro hVisit
  obtain ⟨c, hc, hVisit⟩ := hVisit
  obtain ⟨L, hL, hgood⟩ := exists_goodSigns
  obtain ⟨K, hK, hpot⟩ := potential_radial_upper
  obtain ⟨k, hk, hpk⟩ := Colonies.exists_bud_offspring_count p
  have hq : 0 < (p.sizeBiased k).toReal := ENNReal.toReal_pos
    (mul_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)) hpk.ne') (p.sizeBiased.apply_ne_top k)
  have hΨ (z x : Site 5) (R : ℝ) (hR : 1 ≤ R) :
      greenPotential (latticeCube z (2*R)) (fun _ ↦ 1) x ≤
        (32*K)*R^5 * radialWeight z R x := calc
    _ ≤ K * (2*R)^5 * radialWeight z (2*R) x := hpot z x (2*R) (by linarith)
    _ = (32*K)*R^5 * radialWeight z (2*R) x := by ring
    _ ≤ _ := by unfold radialWeight; gcongr; linarith
  obtain ⟨β, hβ, hsuper⟩ := goodSigns_supersolution p L c (32*K) hL hc (by positivity) hΨ hq
  let C := max 48 (2 / (β * Real.sqrt (Real.log 2)))
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro y z b e R s hR hs hbe hb he A hA
  let Q := latticeCube z R
  let a := ordinaryBondAvoidance p b e
  let rate := β / (logScale R * R^3)
  let Good : Set (Q → Bool) := {ε | ∀ x ∈ Q,
    |greenPotential Q (fun v ↦ a v * signedField Q ε v) x| ≤ L * logScale R}
  have hL2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hlog : 0 < Real.log (2*R) := Real.log_pos (by linarith)
  have hS : 0 < logScale R := zero_lt_one.trans_le (logScale_ge_one hR)
  have hrate : 0 < rate := by positivity
  have hscale : s ≤ rate * (C * R^3 * Real.sqrt (Real.log (2*R)) * s) / 2 := by
    have hC' := (div_le_iff₀ (mul_pos hβ hL2)).mp (le_max_right 48 (2 / (β * Real.sqrt (Real.log 2))))
    have heq : rate * (C * R^3 * Real.sqrt (Real.log (2*R)) * s) / 2 =
        (C * (β * Real.sqrt (Real.log 2)) / 2) * s := by
      dsimp [rate, logScale]
      rw [Real.sqrt_div hlog.le]
      field_simp
    rw [heq]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hC'])
  have hD (x : Site 5) : c * radialWeight z R x ≤ 1 - childBondAvoidance p b e x := by
    rw [← occupationWeight_div z hR x, ← mul_div_assoc]
    exact hVisit z b e R hR hbe hb he x
  have hzero (ε : Q → Bool) (x : Site 5) (hx : x ∉ Q) : signedField Q ε x = 0 :=
    dite_eq_right hx
  have hm (ε : Q → Bool) (hε : ε ∈ Good) :=
    hsuper z b e R hR hD (signedField Q ε) (hzero ε)
      (abs_signedField_le Q ε) hε
  exact (sign_occupation_tail p y z b e R C s rate hR hs hC hrate hscale A hA Good
    (hgood a (ordinaryBondAvoidance_mem_Icc p b e) z R hR) (fun ε hε ↦ by
      obtain ⟨h, hh, hbudget, hpoisson, hgap⟩ := hm ε hε
      exact missingBond_moment p b e y Q (fun x ↦ rate * signedField Q ε x) h
        (fun x hx ↦ by rw [hzero ε x hx, mul_zero]) hh hbudget hpoisson hk hgap A hA)).trans
    (by
      gcongr
      exact le_max_left _ _)

#print axioms emptyBondOccupation_of_zhuVisit

end BRW.Five
