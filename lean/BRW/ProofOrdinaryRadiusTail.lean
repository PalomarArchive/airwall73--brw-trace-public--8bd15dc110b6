module

public import BRW.ProofOutsideEstimate
public import BRW.RecurrenceColonyWeights

@[expose] public section

/-! The ten signed coordinate projections bound the spatial radius in dimension five. -/

noncomputable section

open LatticeProb MeasureTheory
open scoped BigOperators Classical ENNReal

namespace BRW

open Cut

def signedCoordinate (a : Dir 5) (x : Site 5) : ℤ :=
  if a.2 then x a.1 else -x a.1

/-- Some particle of the ordinary tree reaches the specified signed half-line. -/
def ordinaryHitsHalfLine (a : Dir 5) (r : ℝ) : Set OrdinarySample :=
  {t | ∃ w ∈ ordinaryTree t.1, r ≤ (signedCoordinate a (position 0 t.2 w) : ℝ)}

/-- Zhu, *On the critical branching random walk I*, Proposition 23, specialized
to one signed coordinate of the five-dimensional walk started at zero.
The distance to the half-line is `⌈r⌉₊`, and rescaling the constant gives the denominator
`(1 + r)^2` for `r ≥ 1`. Both signs and all five coordinates have the same jump law. -/
structure ZhuHalfLineBound (p : CriticalOffspring) : Prop where
  hit_bound : ∃ c : ℝ, 0 < c ∧ ∀ (a : Dir 5) (r : ℝ), 1 ≤ r →
    ordinarySpatialLaw p (ordinaryHitsHalfLine a r) ≤ ENNReal.ofReal (c / (1 + r)^2)

local instance ordinaryRadiusProbability (p : CriticalOffspring) :
    IsProbabilityMeasure (ordinarySpatialLaw p) := by
  unfold ordinarySpatialLaw
  infer_instance

private theorem radiusEvent_subset_halfLines {r : ℝ} (hr : 1 ≤ r) :
    {t | ENNReal.ofReal r ≤ ordinaryRadius t} ⊆ ⋃ a : Dir 5, ordinaryHitsHalfLine a r := by
  intro t ht
  by_contra hout
  simp only [Set.mem_iUnion, ordinaryHitsHalfLine, Set.mem_ofPred_eq, not_exists, not_and,
    not_le] at hout
  -- Integer coordinates leave a strict gap below the real threshold, even for an infinite tree.
  let m : ℤ := ⌈r⌉ - 1
  have hm : (m : ℝ) < r := Int.lt_ceil.mp (by dsimp [m]; omega)
  have hm0 : 0 ≤ (m : ℝ) := by
    have := Int.le_ceil r
    dsimp [m]
    push_cast
    linarith
  have hrad : ordinaryRadius t ≤ ENNReal.ofReal (m : ℝ) := by
    unfold ordinaryRadius
    apply iSup_le
    intro w
    by_cases hw : w ∈ ordinaryTree t.1
    · rw [ite_eq_left hw]
      apply ENNReal.ofReal_le_ofReal
      apply (dist_pi_le_iff hm0).mpr
      intro i
      have hpos : position 0 t.2 w i < ⌈r⌉ := Int.lt_ceil.mpr (by
        simpa [signedCoordinate] using hout (i, true) w hw)
      have hneg : -position 0 t.2 w i < ⌈r⌉ := Int.lt_ceil.mpr (by
        simpa [signedCoordinate] using hout (i, false) w hw)
      simp only [Pi.zero_apply, Int.dist_eq', sub_zero]
      exact_mod_cast (show |position 0 t.2 w i| ≤ m from abs_le.mpr
        ⟨by dsimp [m]; omega, by dsimp [m]; omega⟩)
    · simp [hw]
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (show 0 < r by linarith)).mpr hm
  exact (not_lt_of_ge ht) (hrad.trans_lt hlt)

/-- The half-line estimate yields the ordinary radius tail by a ten-event union bound. -/
theorem ordinaryRadiusTail_of_zhuHalfLine (p : CriticalOffspring) (h : ZhuHalfLineBound p) :
    Cut.OrdinaryRadiusTail p := by
  obtain ⟨c, hc, hbound⟩ := h.hit_bound
  refine ⟨10 * c + 4, by positivity, ?_⟩
  intro r hr
  by_cases hlarge : 1 ≤ r
  · calc
      _ ≤ ordinarySpatialLaw p (⋃ a : Dir 5, ordinaryHitsHalfLine a r) :=
        measure_mono (radiusEvent_subset_halfLines hlarge)
      _ ≤ ∑' a : Dir 5, ordinarySpatialLaw p (ordinaryHitsHalfLine a r) := measure_iUnion_le _
      _ ≤ ∑ _a : Dir 5, ENNReal.ofReal (c / (1 + r)^2) := by
        rw [tsum_fintype]
        exact Finset.sum_le_sum (fun a _ ↦ hbound a r hlarge)
      _ = ENNReal.ofReal (10 * c / (1 + r)^2) := by
        rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10)]
        norm_num [Fintype.card_prod, nsmul_eq_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · calc
      _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply (le_div_iff₀ (by positivity)).mpr
        rw [one_mul]
        have hsmall := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) (show 1 + r ≤ 2 by linarith) 2
        linarith

/-! ### The ordinary tree split at its root -/

private theorem zipFields_preserving {I A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow A B I).symm
      ((BranchingProcess.fieldMeasure μ).prod (BranchingProcess.fieldMeasure ν))
      (BranchingProcess.fieldMeasure (μ.prod ν)) := by
  let E := MeasurableEquiv.arrowProdEquivProdArrow A B I
  refine ⟨E.symm.measurable, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  rw [Measure.map_apply E.symm.measurable (.pi s.countable_toSet fun i _ ↦ ht i)]
  let F := MeasurableEquiv.arrowProdEquivProdArrow A B s
  have hfinite := (measurePreserving_arrowProdEquivProdArrow A B s
    (fun _ ↦ μ) (fun _ ↦ ν)).symm F
  have hA : MeasurePreserving (s.restrict : (I → A) → (s → A))
      (BranchingProcess.fieldMeasure μ) (Measure.pi fun _ : s ↦ μ) :=
    ⟨s.measurable_restrict, Measure.infinitePi_map_restrict _⟩
  have hB : MeasurePreserving (s.restrict : (I → B) → (s → B))
      (BranchingProcess.fieldMeasure ν) (Measure.pi fun _ : s ↦ ν) :=
    ⟨s.measurable_restrict, Measure.infinitePi_map_restrict _⟩
  let T := (Set.univ : Set s).pi fun i ↦ t i
  have hT : MeasurableSet T := .univ_pi fun i ↦ ht i
  have he : E.symm ⁻¹' Set.pi (↑s) t =
      (F.symm ∘ Prod.map s.restrict s.restrict) ⁻¹' T := by
    ext X
    change (∀ i ∈ (↑s : Set I), (X.1 i, X.2 i) ∈ t i) ↔
      ∀ i : s, i ∈ (Set.univ : Set s) → (X.1 i, X.2 i) ∈ t i
    exact ⟨fun h i _ ↦ h i i.property, fun h i hi ↦ h ⟨i, hi⟩ (Set.mem_univ _)⟩
  rw [he, (hfinite.comp (hA.prod hB)).measure_preimage hT.nullMeasurableSet,
    Measure.pi_pi]
  exact Finset.prod_attach s (fun i ↦ (μ.prod ν) (t i))

private theorem fieldRootChildren_preserving {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun X : List ℕ → A ↦ (X [], fun j w ↦ X (j :: w)))
      (BranchingProcess.fieldMeasure μ)
      (μ.prod (BranchingProcess.fieldMeasure (BranchingProcess.fieldMeasure μ))) := by
  let I := Unit ⊕ (ℕ × List ℕ)
  let address : I → List ℕ
    | .inl _ => []
    | .inr (j, w) => j :: w
  have ha : Function.Injective address := by
    rintro (_ | ⟨j, w⟩) (_ | ⟨k, v⟩) h <;> simp_all [address]
  have hr : MeasurePreserving (fun X : List ℕ → A ↦ fun i ↦ X (address i))
      (BranchingProcess.fieldMeasure μ) (BranchingProcess.fieldMeasure μ) :=
    ⟨Measurable.of_eval (fun _ ↦ measurable_pi_apply _),
      Measure.map_infinitePi_infinitePi_of_inj ha⟩
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ↦ A)
  have hs : MeasurePreserving E.symm
      ((BranchingProcess.fieldMeasure (ι := Unit) μ).prod
        (BranchingProcess.fieldMeasure (ι := ℕ × List ℕ) μ))
      (BranchingProcess.fieldMeasure μ) := by
    refine ⟨E.symm.measurable, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
    have he : E.symm ⁻¹' Set.pi (↑s) t =
        (Set.pi (↑s.toLeft) fun i ↦ t (.inl i)) ×ˢ (Set.pi (↑s.toRight) fun i ↦ t (.inr i)) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        Finset.mem_toLeft, Finset.mem_toRight]
      constructor
      · exact fun h ↦ ⟨fun i hi ↦ h (.inl i) hi, fun i hi ↦ h (.inr i) hi⟩
      · rintro ⟨hl, hr⟩ (i | i) hi
        · exact hl i hi
        · exact hr i hi
    rw [Measure.map_apply E.symm.measurable (.pi s.countable_toSet fun i _ ↦ ht i),
      he, Measure.prod_prod]
    simp only [BranchingProcess.fieldMeasure]
    rw [Measure.infinitePi_pi _ (fun i _ ↦ ht (.inl i)),
      Measure.infinitePi_pi _ (fun i _ ↦ ht (.inr i)),
      ← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]
    simp
  let C := MeasurableEquiv.curry ℕ (List ℕ) A
  have hc : MeasurePreserving C (BranchingProcess.fieldMeasure μ)
      (BranchingProcess.fieldMeasure (BranchingProcess.fieldMeasure μ)) :=
    ⟨C.measurable, Measure.infinitePi_map_curry (fun _ _ ↦ μ)⟩
  exact ((measurePreserving_eval_infinitePi (fun _ : Unit ↦ μ) ()).prod hc).comp
    ((hs.symm E.symm).comp hr)

def Radius.childSample (t : OrdinarySample) (j : ℕ) : OrdinarySample :=
  (fun w ↦ t.1 (j :: w), fun w ↦ t.2 (j :: w))

open Radius (childSample)

abbrev RootBranches := ℕ × (ℕ → OrdinarySample)

def readBranches (t : OrdinarySample) : RootBranches := (t.1 [], childSample t)

def branchesLaw (p : CriticalOffspring) : Measure RootBranches :=
  p.μ.toMeasure.prod (BranchingProcess.fieldMeasure (ordinarySpatialLaw p))

local instance radiusBranchesProbability (p : CriticalOffspring) :
    IsProbabilityMeasure (branchesLaw p) := by
  unfold branchesLaw
  infer_instance

/-- The unused incoming direction at the root is independent of its degree and child samples. -/
private theorem readRoot_preserving (p : CriticalOffspring) :
    MeasurePreserving (fun t : OrdinarySample ↦ (t.2 [], readBranches t))
      (ordinarySpatialLaw p) ((stepLaw 5).prod (branchesLaw p)) := by
  let μ := p.μ.toMeasure.prod (stepLaw 5)
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℕ (Dir 5) (List ℕ)
  have hz : MeasurePreserving E.symm (ordinarySpatialLaw p) (BranchingProcess.fieldMeasure μ) :=
    zipFields_preserving _ _
  have hu := hz.symm E.symm
  have hc : MeasurePreserving (fun X : ℕ → List ℕ → ℕ × Dir 5 ↦ fun j ↦ E (X j))
      (BranchingProcess.fieldMeasure (BranchingProcess.fieldMeasure μ))
      (BranchingProcess.fieldMeasure (ordinarySpatialLaw p)) := by
    refine ⟨Measurable.of_eval (fun j ↦ E.measurable.comp (measurable_pi_apply j)), ?_⟩
    rw [BranchingProcess.fieldMeasure, Measure.infinitePi_map_pi _ (fun _ ↦ E.measurable)]
    exact congrArg Measure.infinitePi (funext fun _ : ℕ ↦ hu.map_eq)
  exact (measurePreserving_prodAssoc _ _ _).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
      (((MeasurePreserving.id μ).prod hc).comp ((fieldRootChildren_preserving μ).comp hz)))

private theorem readBranches_preserving (p : CriticalOffspring) :
    MeasurePreserving readBranches (ordinarySpatialLaw p) (branchesLaw p) :=
  measurePreserving_snd.comp (readRoot_preserving p)

/-! ### Hitting a half-line by a given generation -/

private def projectedStep (a b : Dir 5) : ℤ := signedCoordinate a (dirVec b)

private theorem signedCoordinate_add (a : Dir 5) (x y : Site 5) :
    signedCoordinate a (x + y) = signedCoordinate a x + signedCoordinate a y := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [signedCoordinate, Pi.add_apply, add_comm]

private theorem mem_ordinaryTree_cons (c : OffspringField) (j : ℕ) (w : List ℕ) :
    j :: w ∈ ordinaryTree c ↔ j < c [] ∧ w ∈ ordinaryTree (fun u ↦ c (j :: u)) := by
  induction w using List.reverseRecOn with
  | nil => simpa using child_mem_ordinaryTree c [] j
  | append_singleton w k ih =>
    change (j :: w) ++ [k] ∈ ordinaryTree c ↔ _
    rw [child_mem_ordinaryTree, child_mem_ordinaryTree, ih]
    tauto

private theorem Radius.position_cons (δ : StepField 5) (j : ℕ) (w : List ℕ) :
    position 0 δ (j :: w) = dirVec (δ [j]) + position 0 (fun u ↦ δ (j :: u)) w := by
  induction w using List.reverseRecOn with
  | nil =>
    change position 0 δ ([] ++ [j]) = _
    rw [position_child, position_nil, position_nil, zero_add, add_zero]
    rfl
  | append_singleton w k ih =>
    change position 0 δ ((j :: w) ++ [k]) = _
    rw [position_child, position_child, ih, add_assoc]
    rfl

open Radius (position_cons)

private def halfLineAtDepth (a : Dir 5) (n : ℕ) (x : ℤ) : Set OrdinarySample :=
  {t | ∃ w : List ℕ, w.length ≤ n ∧ w ∈ ordinaryTree t.1 ∧
    x ≤ signedCoordinate a (position 0 t.2 w)}

private theorem measurableSet_halfLineAtDepth (a : Dir 5) (n : ℕ) (x : ℤ) :
    MeasurableSet (halfLineAtDepth a n x) := by
  simp only [halfLineAtDepth, Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro w
  have htree : MeasurableSet {t : OrdinarySample | w ∈ ordinaryTree t.1} := by
    change MeasurableSet {t : OrdinarySample | ∀ i : Fin w.length, w[i] < t.1 (w.take i)}
    rw [Set.ofPred_forall]
    exact .iInter fun i ↦ measurableSet_lt measurable_const
      ((measurable_pi_apply (w.take i)).comp measurable_fst)
  exact (MeasurableSet.const _).inter
    (htree.inter (measurableSet_le measurable_const
      ((measurable_of_countable (signedCoordinate a)).comp
        ((measurable_position 0 w).comp measurable_snd))))

private def arrivalHit (a : Dir 5) (n : ℕ) (x : ℤ) : Set OrdinarySample :=
  {t | t ∈ halfLineAtDepth a n (x - projectedStep a (t.2 []))}

private theorem measurableSet_arrivalHit (a : Dir 5) (n : ℕ) (x : ℤ) :
    MeasurableSet (arrivalHit a n x) := by
  have he : arrivalHit a n x = ⋃ b : Dir 5,
      {t : OrdinarySample | t.2 [] = b} ∩ halfLineAtDepth a n (x - projectedStep a b) := by
    ext t
    simp [arrivalHit]
  rw [he]
  exact .iUnion fun b ↦
    (measurableSet_eq_fun ((measurable_pi_apply []).comp measurable_snd) measurable_const).inter
      (measurableSet_halfLineAtDepth a n _)

private def hitThroughBranches (a : Dir 5) (n : ℕ) (x : ℤ) : Set RootBranches :=
  if x ≤ 0 then Set.univ else
    match n with
    | 0 => ∅
    | m + 1 => ⋃ j : ℕ, (Prod.fst ⁻¹' Set.Ioi j) ∩ {q | q.2 j ∈ arrivalHit a m x}

private theorem measurableSet_hitThroughBranches (a : Dir 5) (n : ℕ) (x : ℤ) :
    MeasurableSet (hitThroughBranches a n x) := by
  unfold hitThroughBranches
  split_ifs
  · exact MeasurableSet.univ
  cases n with
  | zero => exact MeasurableSet.empty
  | succ n =>
    exact .iUnion fun j ↦ (measurable_fst measurableSet_Ioi).inter
      (((measurable_pi_apply j).comp measurable_snd) (measurableSet_arrivalHit a n x))

private theorem halfLineAtDepth_eq_preimage (a : Dir 5) (n : ℕ) (x : ℤ) :
    halfLineAtDepth a n x = readBranches ⁻¹' hitThroughBranches a n x := by
  ext t
  by_cases hx : x ≤ 0
  · simp only [hitThroughBranches, ite_eq_left hx, Set.preimage_univ, Set.mem_univ, iff_true]
    exact ⟨[], Nat.zero_le _, root_mem_ordinaryTree _, by simpa [signedCoordinate] using hx⟩
  cases n with
  | zero => simp [halfLineAtDepth, hitThroughBranches, hx, signedCoordinate]
  | succ n =>
    simp only [halfLineAtDepth, hitThroughBranches, ite_eq_right hx, Set.mem_preimage,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, readBranches]
    have hcoord (j : ℕ) (w : List ℕ) :
        x ≤ signedCoordinate a (position 0 t.2 (j :: w)) ↔
          x - projectedStep a (t.2 [j]) ≤ signedCoordinate a (position 0 (childSample t j).2 w) := by
      rw [position_cons, signedCoordinate_add, sub_le_iff_le_add, add_comm]
      rfl
    constructor
    · rintro ⟨w, hn, hw, hs⟩
      cases w with
      | nil => exact (hx (by simpa [signedCoordinate] using hs)).elim
      | cons j w =>
        obtain ⟨hj, ht⟩ := (mem_ordinaryTree_cons t.1 j w).mp hw
        exact ⟨j, hj, w, by simpa using hn, ht, (hcoord j w).mp hs⟩
    · rintro ⟨j, hj, w, hn, hw, hs⟩
      exact ⟨j :: w, by simpa using hn, (mem_ordinaryTree_cons t.1 j w).mpr ⟨hj, hw⟩,
        (hcoord j w).mpr hs⟩

private def depthHitProb (p : CriticalOffspring) (a : Dir 5) (n : ℕ) (x : ℤ) : ℝ :=
  (ordinarySpatialLaw p (halfLineAtDepth a n x)).toReal

private def stepMean (a : Dir 5) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  (∑ b : Dir 5, f (x - projectedStep a b)) / 10

private theorem arrivalHit_mass (p : CriticalOffspring) (a : Dir 5) (n : ℕ) (x : ℤ) :
    ordinarySpatialLaw p (arrivalHit a n x) =
      (∑ b : Dir 5, ordinarySpatialLaw p (halfLineAtDepth a n (x - projectedStep a b))) / 10 := by
  let T : Set (Dir 5 × RootBranches) := {z | z.2 ∈ hitThroughBranches a n (x - projectedStep a z.1)}
  have hT : MeasurableSet T := by
    have he : T = ⋃ b : Dir 5, {b} ×ˢ hitThroughBranches a n (x - projectedStep a b) := by
      ext z
      simp [T]
    rw [he]
    exact .iUnion fun b ↦ (MeasurableSet.singleton b).prod
      (measurableSet_hitThroughBranches a n _)
  have he : arrivalHit a n x = (fun t : OrdinarySample ↦ (t.2 [], readBranches t)) ⁻¹' T := by
    ext t
    change t ∈ halfLineAtDepth a n (x - projectedStep a (t.2 [])) ↔
      readBranches t ∈ hitThroughBranches a n (x - projectedStep a (t.2 []))
    rw [halfLineAtDepth_eq_preimage]
    rfl
  rw [he, (readRoot_preserving p).measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply hT, lintegral_countable', tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  change branchesLaw p (hitThroughBranches a n (x - projectedStep a b)) * stepLaw 5 {b} = _
  rw [← (readBranches_preserving p).measure_preimage
      (measurableSet_hitThroughBranches a n _).nullMeasurableSet, ← halfLineAtDepth_eq_preimage,
    stepLaw_singleton]
  norm_num

private theorem arrivalHit_prob (p : CriticalOffspring) (a : Dir 5) (n : ℕ) (x : ℤ) :
    (ordinarySpatialLaw p (arrivalHit a n x)).toReal = stepMean a (depthHitProb p a n) x := by
  rw [arrivalHit_mass, ENNReal.toReal_div, ENNReal.toReal_sum]
  · simp [stepMean, depthHitProb]
  · exact fun b _ ↦ measure_ne_top _ _

private theorem branches_box_mass (p : CriticalOffspring) (A : Set ℕ) (J : Finset ℕ)
    (S : Set OrdinarySample) (hS : MeasurableSet S) :
    branchesLaw p (A ×ˢ Set.pi (↑J) (fun _ ↦ S)) = p.μ.toMeasure A * (ordinarySpatialLaw p S)^J.card := by
  rw [branchesLaw, Measure.prod_prod, BranchingProcess.fieldMeasure,
    Measure.infinitePi_pi _ (fun _ _ ↦ hS)]
  simp

private theorem offspring_tail_sum (p : CriticalOffspring) :
    (∑' j : ℕ, p.μ.toMeasure (Set.Ioi j)) = 1 := by
  simp_rw [PMF.toMeasure_apply_eq_tsum, Set.indicator_apply, Set.mem_Ioi]
  rw [ENNReal.tsum_comm, ← p.critical]
  apply tsum_congr
  intro k
  rw [tsum_eq_sum (s := Finset.range k) (fun j hj ↦ by simp [Finset.mem_range] at hj; simp [hj])]
  calc
    _ = ∑ _j ∈ Finset.range k, p.μ k :=
      Finset.sum_congr rfl fun _ hj ↦ ite_eq_left (Finset.mem_range.mp hj)
    _ = _ := by simp [nsmul_eq_mul]

private theorem measure_iUnion_add_first_inter_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : ℕ → Set Ω) (hU : MeasurableSet (U 1)) :
    μ (⋃ j, U j) + μ (U 0 ∩ U 1) ≤ ∑' j, μ (U j) := by
  let F : Finset ℕ := {0, 1}
  have he : (⋃ j, U j) = (U 0 ∪ U 1) ∪ ⋃ j : ↥(F : Set ℕ)ᶜ, U j := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      by_cases h0 : j = 0
      · exact Or.inl (Or.inl (h0 ▸ hj))
      by_cases h1 : j = 1
      · exact Or.inl (Or.inr (h1 ▸ hj))
      exact Or.inr ⟨⟨j, by simp [F, h0, h1]⟩, hj⟩
    · rintro ((h0 | h1) | ⟨j, hj⟩)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨j, hj⟩
  calc
    _ ≤ (μ (U 0 ∪ U 1) + ∑' j : ↥(F : Set ℕ)ᶜ, μ (U j)) + μ (U 0 ∩ U 1) := by
      rw [he]
      refine add_le_add ((measure_union_le (μ := μ) _ _).trans ?_) le_rfl
      exact add_le_add le_rfl (measure_iUnion_le (μ := μ) (fun j : ↥(F : Set ℕ)ᶜ ↦ U j))
    _ = (μ (U 0 ∪ U 1) + μ (U 0 ∩ U 1)) + ∑' j : ↥(F : Set ℕ)ᶜ, μ (U j) := by ac_rfl
    _ = _ := by
      rw [measure_union_add_inter _ hU]
      simpa [F] using ENNReal.sum_add_tsum_compl F (fun j ↦ μ (U j))

/-- Two successful children in a family of size `k` yield the quadratic correction. -/
private theorem depthHitProb_succ (p : CriticalOffspring) (a : Dir 5) (n : ℕ)
    {x : ℤ} (hx : 0 < x) {k : ℕ} (hk : 2 ≤ k) :
    depthHitProb p a (n + 1) x + (p.μ k).toReal * (stepMean a (depthHitProb p a n) x)^2 ≤
      stepMean a (depthHitProb p a n) x := by
  let μ := ordinarySpatialLaw p
  let M := branchesLaw p
  let S := arrivalHit a n x
  let m := μ S
  let U (j : ℕ) : Set RootBranches := Prod.fst ⁻¹' Set.Ioi j ∩ {q | q.2 j ∈ S}
  let D : Set RootBranches := {k} ×ˢ Set.pi (↑({0, 1} : Finset ℕ)) (fun _ ↦ S)
  have hS : MeasurableSet S := measurableSet_arrivalHit a n x
  have hU (j : ℕ) : MeasurableSet (U j) := (measurable_fst measurableSet_Ioi).inter
    (((measurable_pi_apply j).comp measurable_snd) hS)
  have hD : D ⊆ U 0 ∩ U 1 := by
    intro q hq
    have hdeg : q.1 = k := Set.mem_singleton_iff.mp hq.1
    exact ⟨⟨show 0 < q.1 by omega, hq.2 0 (by simp)⟩, ⟨show 1 < q.1 by omega, hq.2 1 (by simp)⟩⟩
  have hmassD : M D = p.μ k * m^2 := by
    dsimp only [D, M]
    rw [branches_box_mass p _ _ _ hS,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    simp [m, μ]
  have hmassU (j : ℕ) : M (U j) = p.μ.toMeasure (Set.Ioi j) * m := by
    have he : U j = Set.Ioi j ×ˢ Set.pi (↑({j} : Finset ℕ)) (fun _ ↦ S) := by
      ext q
      simp [U]
    change branchesLaw p (U j) = _
    rw [he, branches_box_mass p _ _ _ hS]
    simp [m, μ]
  have hmass : μ (halfLineAtDepth a (n + 1) x) = M (⋃ j, U j) := by
    rw [halfLineAtDepth_eq_preimage, (readBranches_preserving p).measure_preimage
      (measurableSet_hitThroughBranches _ _ _).nullMeasurableSet]
    simp [hitThroughBranches, hx.not_ge, M, U, S]
  have hineq : μ (halfLineAtDepth a (n + 1) x) + p.μ k * m^2 ≤ m := calc
    _ ≤ M (⋃ j, U j) + M (U 0 ∩ U 1) := by rw [hmass, ← hmassD]; gcongr
    _ ≤ ∑' j, M (U j) := measure_iUnion_add_first_inter_le _ U (hU 1)
    _ = m := by simp_rw [hmassU, ENNReal.tsum_mul_right, offspring_tail_sum, one_mul]
  have hreal := ENNReal.toReal_mono (measure_ne_top μ S) hineq
  rw [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top (p.μ.apply_ne_top k) (ENNReal.pow_ne_top (measure_ne_top μ S))),
    ENNReal.toReal_mul, ENNReal.toReal_pow] at hreal
  simpa [μ, m, S, depthHitProb, arrivalHit_prob] using hreal

/-! ### An inverse-square upper bound for the recursion -/

private theorem reciprocalPair_le {z : ℝ} (hz : 2 ≤ z) :
    (1 / (z - 1)^2 + 1 / (z + 1)^2) / 2 ≤ 1 / z^2 + 12 / z^4 := by
  have hz0 : 0 < z := by linarith
  have hm : 0 < z - 1 := by linarith
  have hp : 0 < z + 1 := by linarith
  have hsq : 4 ≤ z^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z + 2 by linarith)]
  have hpos : 0 < z^2 - 1 := by linarith
  have he : (1 / (z - 1)^2 + 1 / (z + 1)^2) / 2 =
      1 / z^2 + (3 - 1 / z^2) / (z^2 - 1)^2 := by
    field_simp [hz0.ne', hm.ne', hp.ne', hpos.ne']
    ring
  have hden : z^4 / 4 ≤ (z^2 - 1)^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ z^2 / 2)
      (show z^2 / 2 ≤ z^2 - 1 by linarith) 2
    nlinarith only [h]
  rw [he]
  calc
    _ ≤ 1 / z^2 + 3 / (z^2 - 1)^2 := by
      gcongr
      exact sub_le_self _ (by positivity)
    _ ≤ 1 / z^2 + 3 / (z^4 / 4) :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
        (by positivity : 0 < z^4 / 4) hden)
    _ = _ := by
      field_simp [hz0.ne']
      ring

private def inverseSquareBound (C : ℝ) (x : ℤ) : ℝ :=
  C / (1 + max (x : ℝ) 0)^2

private theorem inverseSquareBound_nonneg {C : ℝ} (hC : 0 ≤ C) (x : ℤ) :
    0 ≤ inverseSquareBound C x := by
  unfold inverseSquareBound
  positivity

private theorem inverseSquareBound_of_nonneg (C : ℝ) {x : ℤ} (hx : 0 ≤ x) :
    inverseSquareBound C x = C / (1 + (x : ℝ))^2 := by
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  simp [inverseSquareBound, max_eq_left hx']

private theorem inverseSquareBound_pair {C c : ℝ} (hC : 0 ≤ C) (hcC : 12 ≤ c * C)
    {x : ℤ} (hx : 0 < x) :
    (inverseSquareBound C (x - 1) + inverseSquareBound C (x + 1)) / 2 ≤
      inverseSquareBound C x + c * (inverseSquareBound C x)^2 := by
  let z : ℝ := 1 + (x : ℝ)
  have hz : 2 ≤ z := by
    have h : (1 : ℝ) ≤ x := by exact_mod_cast (show (1 : ℤ) ≤ x by omega)
    dsimp [z]
    linarith
  have hz0 : 0 < z := by linarith
  rw [inverseSquareBound_of_nonneg C (show 0 ≤ x - 1 by omega),
    inverseSquareBound_of_nonneg C (show 0 ≤ x + 1 by omega), inverseSquareBound_of_nonneg C hx.le]
  push_cast
  have hleft : (C / (1 + ((x : ℝ) - 1))^2 + C / (1 + ((x : ℝ) + 1))^2) / 2 =
      C * ((1 / (z - 1)^2 + 1 / (z + 1)^2) / 2) := by
    rw [show 1 + ((x : ℝ) - 1) = z - 1 by dsimp [z]; ring,
      show 1 + ((x : ℝ) + 1) = z + 1 by dsimp [z]; ring]
    ring
  rw [hleft]
  change _ ≤ C / z^2 + c * (C / z^2)^2
  calc
    _ ≤ C * (1 / z^2 + 12 / z^4) := mul_le_mul_of_nonneg_left (reciprocalPair_le hz) hC
    _ = C / z^2 + (12 * C) / z^4 := by ring
    _ ≤ C / z^2 + (c * C^2) / z^4 := by
      have hcoef : 12 * C ≤ c * C^2 := by nlinarith only [mul_le_mul_of_nonneg_right hcC hC]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hcoef (by positivity : 0 ≤ z^4))
    _ = _ := by field_simp [hz0.ne']

private theorem stepMean_mono (a : Dir 5) {f g : ℤ → ℝ} (h : f ≤ g) (x : ℤ) :
    stepMean a f x ≤ stepMean a g x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ ↦ h (x - projectedStep a b)) (by norm_num)

private theorem inverseSquareBound_stepMean (a : Dir 5) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hcC : 12 ≤ c * C) {x : ℤ} (hx : 0 < x) :
    stepMean a (inverseSquareBound C) x ≤ inverseSquareBound C x + c * (inverseSquareBound C x)^2 := by
  have hpair := inverseSquareBound_pair hC hcC hx
  have hnon : 0 ≤ c * (inverseSquareBound C x)^2 := by positivity
  rw [stepMean, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    _ ≤ ∑ _i : Fin 5, 2 * (inverseSquareBound C x + c * (inverseSquareBound C x)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rcases a with ⟨j, b⟩
      by_cases hij : j = i
      · subst i
        cases b <;> simp [projectedStep, signedCoordinate, dirVec] <;> linarith only [hpair]
      · cases b <;> simp [projectedStep, signedCoordinate, dirVec, hij] <;> linarith only [hnon]
    _ = _ := by
      simp [nsmul_eq_mul]
      ring

private theorem depthHitProb_le_inverseSquareBound (p : CriticalOffspring) (a : Dir 5)
    {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 1 ≤ C) (hkC : 12 ≤ (p.μ k).toReal * C)
    (n : ℕ) (x : ℤ) : depthHitProb p a n x ≤ inverseSquareBound C x := by
  have hsmall (n : ℕ) (x : ℤ) (hx : x ≤ 0) : depthHitProb p a n x ≤ inverseSquareBound C x := by
    have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ _ := by simpa [inverseSquareBound, max_eq_right hx'] using hC
  induction n generalizing x with
  | zero =>
    by_cases hx : x ≤ 0
    · exact hsmall _ _ hx
    have he : halfLineAtDepth a 0 x = ∅ := by
      ext t
      simp [halfLineAtDepth, signedCoordinate, hx]
    rw [depthHitProb, he, measure_empty, ENNReal.toReal_zero]
    exact inverseSquareBound_nonneg (zero_le_one.trans hC) x
  | succ n ih =>
    by_cases hx : x ≤ 0
    · exact hsmall _ _ hx
    have hx' : 0 < x := lt_of_not_ge hx
    let c := (p.μ k).toReal
    let m := stepMean a (depthHitProb p a n) x
    let b := inverseSquareBound C x
    have hb : 0 ≤ b := inverseSquareBound_nonneg (zero_le_one.trans hC) x
    have hc : 0 ≤ c := ENNReal.toReal_nonneg
    have hrec : depthHitProb p a (n + 1) x + c * m^2 ≤ m :=
      depthHitProb_succ p a n hx' hk
    have hmean : m ≤ b + c * b^2 := (stepMean_mono a ih x).trans
      (inverseSquareBound_stepMean a (zero_le_one.trans hC) hc hkC hx')
    change depthHitProb p a (n + 1) x ≤ b
    by_cases hm : m ≤ b
    · linarith only [hrec, hm, mul_nonneg hc (sq_nonneg m)]
    · have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (lt_of_not_ge hm).le 2) hc
      linarith only [hrec, hmean, hmul]

private theorem ordinaryHitsHalfLine_eq_iUnion (a : Dir 5) (r : ℝ) :
    ordinaryHitsHalfLine a r = ⋃ n : ℕ, halfLineAtDepth a n ⌈r⌉ := by
  ext t
  simp only [ordinaryHitsHalfLine, Set.mem_iUnion, halfLineAtDepth, Set.mem_ofPred_eq, Int.ceil_le]
  exact ⟨fun ⟨w, hw, hs⟩ ↦ ⟨w.length, w, le_rfl, hw, hs⟩, fun ⟨_, w, _, hw, hs⟩ ↦ ⟨w, hw, hs⟩⟩

private theorem zhuHalfLineBound_proved (p : CriticalOffspring) : ZhuHalfLineBound p := by
  obtain ⟨k, hk, hmass⟩ := Colonies.exists_bud_offspring_count p
  let c := (p.μ k).toReal
  have hc : 0 < c := ENNReal.toReal_pos hmass.ne' (p.μ.apply_ne_top k)
  let C := max 1 (12 / c)
  have hC : 1 ≤ C := le_max_left _ _
  have hkC : 12 ≤ (p.μ k).toReal * C := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp (le_max_right (1 : ℝ) (12 / c))
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro a r hr
  have hm : Monotone (fun n : ℕ ↦ halfLineAtDepth a n ⌈r⌉) :=
    fun _ _ h _ ⟨w, hn, hw, hs⟩ ↦ ⟨w, hn.trans h, hw, hs⟩
  rw [ordinaryHitsHalfLine_eq_iUnion, hm.measure_iUnion]
  apply iSup_le
  intro n
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ordinarySpatialLaw p) (halfLineAtDepth a n ⌈r⌉))]
  apply ENNReal.ofReal_le_ofReal
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  calc
    _ ≤ inverseSquareBound C ⌈r⌉ := depthHitProb_le_inverseSquareBound p a hk hC hkC n _
    _ = C / (1 + (↑⌈r⌉ : ℝ))^2 := inverseSquareBound_of_nonneg C (Int.ceil_nonneg hr0)
    _ ≤ _ := div_le_div_of_nonneg_left (zero_le_one.trans hC) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith [Int.le_ceil r]) 2)

/-- The ordinary spatial radius has an inverse-square tail under the critical offspring law. -/
theorem ordinaryRadiusTail_proved (p : CriticalOffspring) : Cut.OrdinaryRadiusTail p :=
  ordinaryRadiusTail_of_zhuHalfLine p (zhuHalfLineBound_proved p)

end BRW
