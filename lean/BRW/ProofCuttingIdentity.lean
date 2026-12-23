module

public import BRW.SpineCandidates
public import BRW.RecurrencePrefixEnumeration

@[expose] public section

/-! The spatial and matching laws used in Proposition 3.6. -/

noncomputable section

open MeasureTheory ProbabilityTheory LatticeProb
open scoped Classical ENNReal BigOperators

namespace BRW.Cut

variable [ambientStar : StarDimension]

/-- At the marked bond, adding an available true pair restricts the completion
to draws containing it and multiplies the measure by the bond conductance
(`critical_brw.tex`, line 680). -/
theorem conditionedLaw_insert_pair {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [DecidableEq (L × R)]
    (m : Finset (L × R)) (e : L × R) (hm : Shearer.IsMatching m)
    (he : e ∉ m) (hinsert : Shearer.IsMatching (insert e m)) :
    Shearer.conditionedLaw (insert e m) =
      (4 * (Shearer.terminalCount L R : ℝ≥0∞)) •
        (Shearer.conditionedLaw m).restrict {M | e ∈ M} := by
  have hL : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨e.1⟩
  have hR : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨e.2⟩
  have hN : 2 ≤ Shearer.terminalCount L R := by unfold Shearer.terminalCount; omega
  let c : ℝ≥0∞ := 4 * (Shearer.terminalCount L R : ℝ≥0∞)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega : Fintype.card L + Fintype.card R ≠ 0))
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
  have hs : MeasurableSet {M : Finset (L × R) | e ∈ M} := MeasurableSet.of_discrete
  have hset : {M : Finset (L × R) | e ∈ M} ∩ {M | m ⊆ M} = {M | insert e m ⊆ M} := by
    ext M
    simp [Finset.insert_subset_iff]
  simp only [Shearer.conditionedLaw, ite_eq_left hN, ProbabilityTheory.cond]
  rw [Measure.restrict_smul, Measure.restrict_restrict hs, hset, smul_smul,
    Shearer.bondLaw_contains _ hm hN, Shearer.bondLaw_contains _ hinsert hN,
    Finset.card_insert_of_notMem he, pow_succ]
  change (c⁻¹ ^ m.card * c⁻¹)⁻¹ • _ = (c * (c⁻¹ ^ m.card)⁻¹) • _
  rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hct))) (Or.inl (by simp [hc])),
    inv_inv, mul_comm c]

section Completion

variable {B : Type*} {L R : B → Type*} [∀ b, Fintype (L b)] [∀ b, Fintype (R b)]
  [DecidableEq B] [∀ b, DecidableEq (L b)] [∀ b, DecidableEq (R b)] [∀ b, DecidableEq (L b × R b)]

/-- The reweighting on one bond acts on the whole independent completion
without changing the law on the other bonds. -/
theorem independentCompletions_insert_pair
    (m : (b : B) → Finset (L b × R b)) (hm : ∀ b, Shearer.IsMatching (m b))
    (b : B) (e : L b × R b) (he : e ∉ m b) (hi : Shearer.IsMatching (insert e (m b))) :
    Shearer.independentCompletions (Function.update m b (insert e (m b))) =
      (4 * (Shearer.terminalCount (L b) (R b) : ℝ≥0∞)) •
        (Shearer.independentCompletions m).restrict {M | e ∈ M b} := by
  let m' := Function.update m b (insert e (m b))
  let μ (i : B) := Shearer.conditionedLaw (m i)
  let μ' (i : B) := Shearer.conditionedLaw (m' i)
  let E : Set (Finset (L b × R b)) := {M | e ∈ M}
  let c : ℝ≥0∞ := 4 * (Shearer.terminalCount (L b) (R b) : ℝ≥0∞)
  let (i : B) : IsProbabilityMeasure (μ i) := Shearer.conditionedLaw_probability _ (hm i)
  let (i : B) : IsProbabilityMeasure (μ' i) := by
    by_cases h : i = b
    · subst i
      exact Shearer.conditionedLaw_probability _ (by simpa [m'] using hi)
    · exact Shearer.conditionedLaw_probability _ (by simpa [m', Function.update_of_ne h] using hm i)
  have hd : μ' b = c • (μ b).restrict E := by
    simpa only [μ', m', Function.update_self] using conditionedLaw_insert_pair (m b) e (hm b) he hi
  have ho (i : B) (h : i ≠ b) : μ' i = μ i := by
    simp [μ', m', μ, Function.update_of_ne h]
  symm
  change c • (Measure.infinitePi μ).restrict ((fun M ↦ M b) ⁻¹' E) = Measure.infinitePi μ'
  apply Measure.eq_infinitePi
  intro s t ht
  let u := Function.update t b (t b ∩ E)
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hu (i : B) : MeasurableSet (u i) := by
    by_cases h : i = b
    · subst i
      simpa [u] using (ht b).inter hE
    · simpa [u, Function.update_of_ne h] using ht i
  have hsmeas : MeasurableSet (Set.pi (↑s) t) := .pi s.countable_toSet (fun i _ ↦ ht i)
  by_cases hb : b ∈ s
  · have hs : Set.pi (↑s) t ∩ (fun M : (i : B) → Finset (L i × R i) ↦ M b) ⁻¹' E =
        Set.pi (↑s) u := by
      ext M
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_preimage]
      constructor
      · rintro ⟨h, hE'⟩ i hi'
        by_cases heq : i = b
        · subst i
          simpa [u] using And.intro (h b hb) hE'
        · simpa [u, Function.update_of_ne heq] using h i hi'
      · intro h
        have hmark : M b ∈ t b ∩ E := by simpa [u] using h b hb
        refine ⟨fun i hi' ↦ ?_, hmark.2⟩
        by_cases heq : i = b
        · subst i
          exact hmark.1
        · simpa [u, Function.update_of_ne heq] using h i hi'
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hsmeas,
      hs, Measure.infinitePi_pi _ (fun i _ ↦ hu i),
      ← Finset.mul_prod_erase s (fun i ↦ μ i (u i)) hb,
      ← Finset.mul_prod_erase s (fun i ↦ μ' i (t i)) hb, hd, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (ht b), show u b = t b ∩ E by simp [u], ← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi'
    rw [ho i (Finset.ne_of_mem_erase hi')]
    simp [u, Function.update_of_ne (Finset.ne_of_mem_erase hi')]
  · let v := Function.update t b E
    have hv (i : B) : MeasurableSet (v i) := by
      by_cases h : i = b
      · subst i
        simpa [v] using hE
      · simpa [v, Function.update_of_ne h] using ht i
    have hs : Set.pi (↑s) t ∩ (fun M : (i : B) → Finset (L i × R i) ↦ M b) ⁻¹' E =
        Set.pi (↑(insert b s : Finset B)) v := by
      ext M
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_preimage, Finset.mem_coe, Finset.mem_insert]
      constructor
      · rintro ⟨h, hE'⟩ i (rfl | hi')
        · simpa [v] using hE'
        · have hne : i ≠ b := fun hn ↦ hb (hn ▸ hi')
          simpa [v, Function.update_of_ne hne] using h i hi'
      · intro h
        refine ⟨fun i hi' ↦ ?_, ?_⟩
        · have hne : i ≠ b := fun hn ↦ hb (hn ▸ hi')
          simpa [v, Function.update_of_ne hne] using h i (Or.inr hi')
        · simpa [v] using h b (Or.inl rfl)
    have hmass : c * μ b E = 1 := by
      have hh := congrArg (fun q : Measure (Finset (L b × R b)) ↦ q Set.univ) hd
      simpa [Measure.smul_apply, smul_eq_mul] using hh.symm
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hsmeas,
      hs, Measure.infinitePi_pi _ (fun i _ ↦ hv i), Finset.prod_insert hb,
      show v b = E by simp [v], ← mul_assoc, hmass, one_mul]
    apply Finset.prod_congr rfl
    intro i hi'
    have hne : i ≠ b := fun hn ↦ hb (hn ▸ hi')
    rw [ho i hne]
    simp [v, Function.update_of_ne hne]

end Completion

section CompletionRelabel

variable {L R L' R' : Type*}

private theorem matching_map (eL : L ≃ L') (eR : R ≃ R') {m : Finset (L × R)}
    (h : Shearer.IsMatching m) : Shearer.IsMatching ((eL.prodCongr eR).finsetCongr m) := by
  constructor
  · intro u hu v hv he
    change u ∈ m.map (eL.prodCongr eR).toEmbedding at hu
    change v ∈ m.map (eL.prodCongr eR).toEmbedding at hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact congrArg (eL.prodCongr eR) (h.1 hu' hv' (eL.injective he))
  · intro u hu v hv he
    change u ∈ m.map (eL.prodCongr eR).toEmbedding at hu
    change v ∈ m.map (eL.prodCongr eR).toEmbedding at hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact congrArg (eL.prodCongr eR) (h.2 hu' hv' (eR.injective he))

private theorem matching_map_iff (eL : L ≃ L') (eR : R ≃ R') (m : Finset (L × R)) :
    Shearer.IsMatching ((eL.prodCongr eR).finsetCongr m) ↔ Shearer.IsMatching m := by
  refine ⟨fun hm ↦ ?_, matching_map eL eR⟩
  have hh := matching_map eL.symm eR.symm hm
  change Shearer.IsMatching
    ((eL.prodCongr eR).finsetCongr.symm ((eL.prodCongr eR).finsetCongr m)) at hh
  rwa [Equiv.symm_apply_apply] at hh

variable [Fintype L] [Fintype R] [Fintype L'] [Fintype R']
  [DecidableEq L] [DecidableEq R] [DecidableEq L'] [DecidableEq R']

private theorem bondLaw_singleton_matching (m : Finset (L × R))
    (hN : 2 ≤ Shearer.terminalCount L R) :
    Shearer.bondLaw L R {m} =
      if Shearer.IsMatching m then
        ENNReal.ofReal (Shearer.atom (Shearer.pairProbability (Shearer.terminalCount L R)) m)
      else 0 := by
  rw [Shearer.bondLaw, ite_eq_left hN, Measure.finsetSum_apply]
  by_cases hm : Shearer.IsMatching m
  · rw [ite_eq_left hm, Finset.sum_eq_single (⟨m, hm⟩ : Shearer.Outcome L R)]
    · simp [Measure.smul_apply, smul_eq_mul, Set.indicator]
    · intro o _ ho
      have hne : o.val ≠ m := fun h ↦ ho (Subtype.ext h)
      simp [Measure.smul_apply, smul_eq_mul, Set.indicator, hne]
    · simp
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro o _
    have hne : o.val ≠ m := fun h ↦ hm (h ▸ o.property)
    simp [Measure.smul_apply, smul_eq_mul, Set.indicator, hne]

private theorem bondLaw_relabel (eL : L ≃ L') (eR : R ≃ R') :
    (Shearer.bondLaw L R).map (eL.prodCongr eR).finsetCongr = Shearer.bondLaw L' R' := by
  let e := (eL.prodCongr eR).finsetCongr
  have hL := Fintype.card_congr eL
  have hR := Fintype.card_congr eR
  have hN : Shearer.terminalCount L R = Shearer.terminalCount L' R' := congrArg₂ (· + ·) hL hR
  by_cases hm : 2 ≤ Shearer.terminalCount L R
  · have hm' : 2 ≤ Shearer.terminalCount L' R' := hN ▸ hm
    apply Measure.ext_of_singleton
    intro m
    have he : e ⁻¹' {m} = {e.symm m} := by
      ext q
      change e q = m ↔ q = e.symm m
      exact ⟨fun h ↦ e.injective (h.trans (e.apply_symm_apply m).symm),
        fun h ↦ (congrArg e h).trans (e.apply_symm_apply m)⟩
    rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _), he,
      bondLaw_singleton_matching _ hm, bondLaw_singleton_matching _ hm']
    have hw := (matching_map_iff eL eR (e.symm m)).symm
    change Shearer.IsMatching (e.symm m) ↔ Shearer.IsMatching (e (e.symm m)) at hw
    rw [e.apply_symm_apply] at hw
    have hc : (e.symm m).card = m.card := Finset.card_map _
    simp only [hw, hN, Shearer.atom, hc, hL, hR]
  · have hm' : ¬2 ≤ Shearer.terminalCount L' R' := hN ▸ hm
    rw [Shearer.bondLaw, ite_eq_right hm, Shearer.bondLaw, ite_eq_right hm',
      Measure.map_dirac' (measurable_of_countable e)]
    rfl

/-- Relabeling the terminals of a bond preserves its completion law, with
the true pairs relabeled by the same equivalence. -/
theorem conditionedLaw_relabel (eL : L ≃ L') (eR : R ≃ R') (m : Finset (L × R)) :
    (Shearer.conditionedLaw m).map (eL.prodCongr eR).finsetCongr =
      Shearer.conditionedLaw ((eL.prodCongr eR).finsetCongr m) := by
  let e := (eL.prodCongr eR).finsetCongr
  have hN : Shearer.terminalCount L R = Shearer.terminalCount L' R' :=
    congrArg₂ (· + ·) (Fintype.card_congr eL) (Fintype.card_congr eR)
  have he : Measurable e := measurable_of_countable e
  have hs : e ⁻¹' {s | e m ⊆ s} = {s | m ⊆ s} := by
    ext s
    exact Finset.map_subset_map
  by_cases hm : 2 ≤ Shearer.terminalCount L R
  · have hm' : 2 ≤ Shearer.terminalCount L' R' := hN ▸ hm
    rw [Shearer.conditionedLaw, ite_eq_left hm, Shearer.conditionedLaw, ite_eq_left hm']
    ext A hA
    have ht : MeasurableSet {s | e m ⊆ s} := MeasurableSet.of_discrete
    have heA := he hA
    rw [Measure.map_apply he hA, cond_apply' heA, cond_apply' hA,
      ← hs, ← Set.preimage_inter, ← Measure.map_apply he ht, ← Measure.map_apply he (ht.inter hA),
      bondLaw_relabel eL eR]
  · have hm' : ¬2 ≤ Shearer.terminalCount L' R' := hN ▸ hm
    rw [Shearer.conditionedLaw, ite_eq_right hm, Shearer.conditionedLaw, ite_eq_right hm',
      Measure.map_dirac' he]
    rfl

omit [Fintype L] [Fintype R] [Fintype L'] [Fintype R']
  [DecidableEq L] [DecidableEq R] [DecidableEq L'] [DecidableEq R'] in
theorem independentCompletions_relabel {B : Type*} {L R L' R' : B → Type*}
    [∀ b, Fintype (L b)] [∀ b, Fintype (R b)] [∀ b, Fintype (L' b)] [∀ b, Fintype (R' b)]
    [∀ b, DecidableEq (L b)] [∀ b, DecidableEq (R b)]
    [∀ b, DecidableEq (L' b)] [∀ b, DecidableEq (R' b)]
    (eL : ∀ b, L b ≃ L' b) (eR : ∀ b, R b ≃ R' b)
    (m : (b : B) → Finset (L b × R b)) (hm : ∀ b, Shearer.IsMatching (m b)) :
    (Shearer.independentCompletions m).map
        (fun M b ↦ ((eL b).prodCongr (eR b)).finsetCongr (M b)) =
      Shearer.independentCompletions (fun b ↦ ((eL b).prodCongr (eR b)).finsetCongr (m b)) := by
  let (b : B) : IsProbabilityMeasure (Shearer.conditionedLaw (m b)) :=
    Shearer.conditionedLaw_probability _ (hm b)
  unfold Shearer.independentCompletions
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
  simp_rw [conditionedLaw_relabel]

end CompletionRelabel

open Recurrence

/-- The finite component, its distinguished new leaf and all its spatial
directions. Degrees are specified on the old vertices only. -/
abbrev SpatialCutPrefix := (t : PlaneCutPrefix) × (t.steps → Dir starDim)

namespace SpatialCutPrefix

variable (c : SpatialCutPrefix)

def directions (w : List ℕ) : Dir starDim :=
  if h : w ∈ c.1.steps then c.2 ⟨w, h⟩ else (0, true)

def stepEvent : Set (StepField starDim) := Set.pi (↑c.1.steps) (fun w ↦ {c.directions w})

def kestenEvent : Set (SpatialSample starDim) := c.1.treeEvent ×ˢ c.stepEvent

def ordinaryEvent : Set OrdinarySample :=
  (Set.pi (↑(insert c.1.exitWord c.1.parents : Finset (List ℕ))) (fun w ↦ {c.1.degree w})) ×ˢ
    c.stepEvent

def weight (p : CriticalOffspring) : ℝ≥0∞ :=
  (2 * (starDim : ℝ≥0∞))⁻¹ ^ c.1.parents.card * ∏ w ∈ c.1.parents, p.μ (c.1.degree w)

theorem measurableSet_stepEvent : MeasurableSet c.stepEvent :=
  .pi c.1.steps.countable_toSet (fun _ _ ↦ measurableSet_singleton _)

theorem measurableSet_kestenEvent : MeasurableSet c.kestenEvent :=
  c.1.measurableSet_treeEvent.prod c.measurableSet_stepEvent

theorem measurableSet_ordinaryEvent : MeasurableSet c.ordinaryEvent :=
  (MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ ↦ measurableSet_singleton _)).prod
    c.measurableSet_stepEvent

theorem notMem_parents_exit : c.1.exitWord ∉ c.1.parents :=
  fun h ↦ ((c.1.rootSide _).mp h).2 (List.prefix_refl _)

theorem stepEvent_mass : edgeStepLaw starDim c.stepEvent = (2 * (starDim : ℝ≥0∞))⁻¹ ^ c.1.parents.card := by
  rw [edgeStepLaw, BranchingProcess.fieldMeasure, stepEvent,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  simp only [stepLaw_singleton, Finset.prod_const, c.1.steps_card]
  norm_num

theorem kestenEvent_mass (p : CriticalOffspring) :
    spatialLaw p starDim c.kestenEvent = c.weight p := by
  rw [kestenEvent, spatialLaw, Measure.prod_prod, c.1.treeEvent_mass, c.stepEvent_mass, weight, mul_comm]

/-- The marked family law gives the same factors as the ordinary prefix,
with one additional factor for the leaf at the outgoing address (lines 665–668). -/
theorem ordinaryEvent_mass (p : CriticalOffspring) :
    ordinarySpatialLaw p c.ordinaryEvent = p.μ 0 * c.weight p := by
  rw [ordinaryEvent, ordinarySpatialLaw, Measure.prod_prod, ordinaryLaw,
    BranchingProcess.fieldMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _),
    Finset.prod_insert c.notMem_parents_exit, c.1.zero_outside _ c.notMem_parents_exit, c.stepEvent_mass,
    weight]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  ac_rfl

/-- The continuation uses the product coordinate shift from the existing
decorated prefix construction. -/
def continuation : SpatialSample starDim → SpatialSample starDim :=
  Prod.map (Prod.map (fun m n ↦ m (c.1.exitWord.length + n)) (fun f w ↦ f (c.1.exitWord ++ w)))
    (fun δ w ↦ δ (if w = [] then [] else c.1.exitWord ++ w))

theorem measurable_continuation : Measurable c.continuation := by
  unfold continuation
  repeat' first | apply Measurable.prodMap | exact Measurable.of_eval (fun _ ↦ measurable_pi_apply _)

/-- Given the finite spatial prefix, the far component still has the
spatial Kesten law at its new starting site. -/
theorem kestenEvent_continuation (p : CriticalOffspring) :
    ((spatialLaw p starDim).restrict c.kestenEvent).map c.continuation =
      c.weight p • spatialLaw p starDim := by
  let C : Set MarkFields :=
    (Set.pi (↑c.1.parents) fun _ ↦ ({false} : Set Bool)) ×ˢ Set.univ
  have hC : markLaw C = (2 : ℝ≥0∞)⁻¹ ^ c.1.parents.card := by
    simp only [C, markLaw, Measure.prod_prod, measure_univ, mul_one, Colonies.budCoinLaw,
      BranchingProcess.fieldMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Colonies.fairCoin_apply, Finset.prod_const]
  have hne : markLaw C ≠ 0 := by
    rw [hC]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))
  have htop : markLaw C ≠ ∞ := measure_ne_top _ _
  have he : c.1.decoratedEvent c.directions (fun _ ↦ false) = c.kestenEvent ×ˢ C := rfl
  have hmap : Prod.fst ∘ (c.1.continuation (d := starDim)) = c.continuation ∘ Prod.fst := rfl
  have hcont : Measurable (c.1.continuation (d := starDim)) := by
    unfold PlaneCutPrefix.continuation
    repeat' first | apply Measurable.prodMap | exact Measurable.of_eval (fun _ ↦ measurable_pi_apply _)
  have hh := congrArg (fun q : Measure (MarkedSample starDim) ↦ q.map Prod.fst)
    (c.1.decoratedEvent_continuation p c.directions (fun _ ↦ false))
  rw [Measure.map_map measurable_fst hcont, hmap, ← Measure.map_map c.measurable_continuation measurable_fst,
    he, markedLaw, ← Measure.prod_restrict, Measure.map_fst_prod, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Measure.map_smul _ c.measurable_continuation.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ, one_smul] at hh
  have hmass : ((spatialLaw p starDim).prod markLaw) (c.kestenEvent ×ˢ C) =
      markLaw C * c.weight p := by
    rw [Measure.prod_prod, c.kestenEvent_mass, mul_comm]
  rw [hmass, ← smul_smul] at hh
  have hc := congrArg (fun q : Measure (SpatialSample starDim) ↦ (markLaw C)⁻¹ • q) hh
  simpa [smul_smul, ← mul_assoc, ENNReal.inv_mul_cancel hne htop] using hc

end SpatialCutPrefix

private theorem leaf_prefix_eq {f : OffspringField} {a w : List ℕ}
    (ha : f a = 0) (hw : w ∈ ordinaryTree f) (h : a <+: w) : w = a := by
  obtain ⟨z, rfl⟩ := h
  cases z with
  | nil => simp
  | cons j z =>
    have hchild : a ++ [j] ∈ ordinaryTree f :=
      Descriptive.Tree.mem_of_append (y := z) (by simpa [List.append_assoc] using hw)
    have := (child_mem_ordinaryTree f a j).mp hchild
    simp [ha] at this

private theorem ordinaryTree_congr_on_vertices {f g : OffspringField}
    (h : ∀ v ∈ ordinaryTree f, f v = g v) :
    (ordinaryTree f : Set (List ℕ)) = ordinaryTree g := by
  ext v
  induction v using List.reverseRecOn with
  | nil => exact iff_of_true (root_mem_ordinaryTree _) (root_mem_ordinaryTree _)
  | append_singleton w j ih =>
    change w ++ [j] ∈ ordinaryTree f ↔ w ++ [j] ∈ ordinaryTree g
    rw [child_mem_ordinaryTree, child_mem_ordinaryTree]
    change w ∈ ordinaryTree f ↔ w ∈ ordinaryTree g at ih
    exact ⟨fun ⟨hw, hj⟩ ↦ ⟨ih.mp hw, h w hw ▸ hj⟩,
      fun ⟨hw, hj⟩ ↦ ⟨ih.mpr hw, (h w (ih.mpr hw)).symm ▸ hj⟩⟩

/-- The ordinary-side marks in line 666 are precisely the actual nonroot
leaf addresses. -/
def OrdinaryLeaf (t : OrdinarySample) (a : List ℕ) : Prop :=
  a ≠ [] ∧ a ∈ ordinaryTree t.1 ∧ t.1 a = 0

namespace SpatialCutPrefix

variable (c : SpatialCutPrefix)

theorem tree_vertices :
    (ordinaryTree c.1.degree : Set (List ℕ)) = (↑c.1.parents : Set (List ℕ)) ∪ {c.1.exitWord} := by
  have hz := c.1.zero_outside _ c.notMem_parents_exit
  ext w
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · by_cases hp : c.1.exitWord <+: w
    · exact Or.inr (leaf_prefix_eq hz hw hp)
    · exact Or.inl ((c.1.rootSide w).mpr ⟨hw, hp⟩)
  · rintro (hw | rfl)
    · exact ((c.1.rootSide w).mp hw).1
    · exact c.1.legal

theorem mem_ordinaryEvent (t : OrdinarySample) :
    t ∈ c.ordinaryEvent ↔
      (∀ w ∈ c.1.parents, t.1 w = c.1.degree w) ∧
      t.1 c.1.exitWord = 0 ∧ ∀ i : c.1.steps, t.2 i.val = c.2 i := by
  have hz := c.1.zero_outside _ c.notMem_parents_exit
  constructor
  · rintro ⟨h, hstep⟩
    refine ⟨fun w hw ↦ h w (Finset.mem_insert_of_mem hw), ?_, fun i ↦ ?_⟩
    · exact (h _ (Finset.mem_insert_self ..)).trans hz
    · have hi := hstep i.val i.property
      simpa [directions, i.property] using hi
  · rintro ⟨hp, hz', hstep⟩
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hz'.trans hz.symm
      · exact hp w hw
    · change t.2 w = c.directions w
      have hw' : w ∈ c.1.steps := hw
      simpa [directions, hw'] using hstep ⟨w, hw'⟩

theorem ordinaryEvent_tree {t : OrdinarySample} (h : t ∈ c.ordinaryEvent) :
    (ordinaryTree t.1 : Set (List ℕ)) = ordinaryTree c.1.degree := by
  obtain ⟨hp, hz, _⟩ := (c.mem_ordinaryEvent t).mp h
  symm
  apply ordinaryTree_congr_on_vertices
  intro w hw
  change w ∈ (ordinaryTree c.1.degree : Set (List ℕ)) at hw
  rw [c.tree_vertices] at hw
  rcases hw with hw | rfl
  · exact (hp w hw).symm
  · exact (c.1.zero_outside _ c.notMem_parents_exit).trans hz.symm

theorem ordinaryEvent_leaf {t : OrdinarySample} (h : t ∈ c.ordinaryEvent) :
    OrdinaryLeaf t c.1.exitWord := by
  refine ⟨c.1.exit_nonempty, ?_, ((c.mem_ordinaryEvent t).mp h).2.1⟩
  have ht := c.ordinaryEvent_tree h
  exact (Set.ext_iff.mp ht _).mpr c.1.legal

/-- Every actual nonroot leaf of a finite ordinary tree determines one
spatial prefix. This identifies the summation index on the ordinary side. -/
theorem existsUnique_ordinary (t : OrdinarySample) {a : List ℕ} (ha : OrdinaryLeaf t a)
    (hf : (ordinaryTree t.1 : Set (List ℕ)).Finite) :
    ∃! c : SpatialCutPrefix, c.1.exitWord = a ∧ t ∈ c.ordinaryEvent := by
  let P := hf.toFinset.erase a
  let f (w : List ℕ) := if w ∈ P then t.1 w else 0
  have hP (w : List ℕ) : w ∈ P ↔ w ≠ a ∧ w ∈ ordinaryTree t.1 := by
    simp [P, hf.mem_toFinset]
  have ht : (ordinaryTree t.1 : Set (List ℕ)) = ordinaryTree f := by
    apply ordinaryTree_congr_on_vertices
    intro w hw
    by_cases h : w = a
    · subst w
      simp [f, P, ha.2.2]
    · have hm := (hP w).mpr ⟨h, hw⟩
      simp [f, hm]
  let T : PlaneCutPrefix :=
    ⟨P, a, ha.1, f, fun w hw ↦ ite_eq_right hw, (Set.ext_iff.mp ht _).mp ha.2.1, fun w ↦ by
      rw [hP]
      have hTree : w ∈ ordinaryTree t.1 ↔ w ∈ ordinaryTree f := Set.ext_iff.mp ht w
      rw [← hTree]
      exact ⟨fun ⟨h, hw⟩ ↦ ⟨hw, fun hp ↦ h (leaf_prefix_eq ha.2.2 hw hp)⟩,
        fun ⟨hw, hp⟩ ↦ ⟨fun e ↦ hp (e ▸ List.prefix_refl a), hw⟩⟩⟩
  let c : SpatialCutPrefix := ⟨T, fun i ↦ t.2 i.val⟩
  have hc : t ∈ c.ordinaryEvent := (c.mem_ordinaryEvent t).2
    ⟨fun _ hw ↦ (ite_eq_left hw).symm, ha.2.2, fun _ ↦ rfl⟩
  refine ⟨c, ⟨rfl, hc⟩, ?_⟩
  rintro ⟨T', δ⟩ ⟨hT', hδ⟩
  let c' : SpatialCutPrefix := ⟨T', δ⟩
  have heq : T'.parents = T.parents := by
    ext w
    have hTree : w ∈ ordinaryTree t.1 ↔ w ∈ ordinaryTree T'.degree :=
      Set.ext_iff.mp (c'.ordinaryEvent_tree hδ) w
    have hTree' : w ∈ ordinaryTree t.1 ↔ w ∈ ordinaryTree T.degree :=
      Set.ext_iff.mp ht w
    change T'.exitWord = a at hT'
    rw [T'.rootSide w, ← hTree, hT', T.rootSide w, ← hTree']
  have hTT : T' = T := PlaneCutPrefix.ext_fields heq hT' fun w hw ↦ by
    rw [← ((c'.mem_ordinaryEvent t).mp hδ).1 w hw]
    exact ((c.mem_ordinaryEvent t).mp hc).1 w (heq ▸ hw)
  have hdir : ∀ i : T'.steps, t.2 i.val = δ i := ((c'.mem_ordinaryEvent t).mp hδ).2.2
  clear hδ c'
  subst T'
  exact congrArg (Sigma.mk T) (funext fun i ↦ (hdir i).symm)

/-- The finite root-side prefix and the retained Kesten continuation,
summed over the cut depth as in lines 664–668. -/
theorem kesten_prefix_integral (p : CriticalOffspring)
    (F : SpatialCutPrefix → SpatialSample starDim → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    (∫⁻ ω, ∑' c : SpatialCutPrefix,
        c.kestenEvent.indicator (fun w ↦ F c (c.continuation w)) ω ∂spatialLaw p starDim) =
      ∑' c : SpatialCutPrefix, c.weight p * ∫⁻ w, F c w ∂spatialLaw p starDim := by
  have h (c : SpatialCutPrefix) : Measurable (fun ω ↦
      c.kestenEvent.indicator (fun w ↦ F c (c.continuation w)) ω) :=
    ((hF c).comp c.measurable_continuation).indicator c.measurableSet_kestenEvent
  rw [lintegral_tsum (fun c ↦ (h c).aemeasurable)]
  apply tsum_congr
  intro c
  rw [lintegral_indicator c.measurableSet_kestenEvent,
    ← lintegral_map (hF c) c.measurable_continuation, c.kestenEvent_continuation,
    lintegral_smul_measure, smul_eq_mul]

theorem ordinary_prefix_integral (p : CriticalOffspring) (F : SpatialCutPrefix → ℝ≥0∞) :
    (∫⁻ t, ∑' c : SpatialCutPrefix,
        c.ordinaryEvent.indicator (fun _ ↦ F c) t ∂ordinarySpatialLaw p) =
      p.μ 0 * ∑' c : SpatialCutPrefix, c.weight p * F c := by
  rw [lintegral_tsum (fun c ↦ (measurable_const.indicator c.measurableSet_ordinaryEvent).aemeasurable),
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro c
  rw [lintegral_indicator c.measurableSet_ordinaryEvent, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, c.ordinaryEvent_mass]
  ac_rfl

/-- The ordinary representative retained by a cut, including the marked leaf. -/
def ordinary : OrdinarySample := (c.1.degree, c.directions)

theorem ordinary_mem_event : c.ordinary ∈ c.ordinaryEvent :=
  (c.mem_ordinaryEvent _).mpr ⟨fun _ _ ↦ rfl, c.1.zero_outside _ c.notMem_parents_exit,
    fun i ↦ dite_eq_left i.property⟩

theorem mem_kestenEvent (ω : SpatialSample starDim) :
    ω ∈ c.kestenEvent ↔ ω.1 ∈ c.1.treeEvent ∧ ∀ i : c.1.steps, ω.2 i.val = c.2 i := by
  refine ⟨fun ⟨h, hd⟩ ↦ ⟨h, fun i ↦ ?_⟩, fun ⟨h, hd⟩ ↦ ⟨h, fun w hw ↦ ?_⟩⟩
  · have hi := hd i.val i.property
    simpa [directions, i.property] using hi
  · change ω.2 w = c.directions w
    have hw' : w ∈ c.1.steps := hw
    simpa [directions, hw'] using hd ⟨w, hw'⟩

theorem existsUnique_kesten (ω : SpatialSample starDim) (n : ℕ)
    (hf : {w : List ℕ | w ∈ kestenTree ω.1 ∧ ¬spine ω.1 (n + 1) <+: w}.Finite) :
    ∃! c : SpatialCutPrefix, c.1.exitWord.length = n + 1 ∧ ω ∈ c.kestenEvent := by
  obtain ⟨t, ⟨hdepth, ht⟩, unique⟩ := PlaneCutPrefix.existsUnique_of_finite ω.1 n hf
  let c : SpatialCutPrefix := ⟨t, fun i ↦ ω.2 i.val⟩
  refine ⟨c, ⟨hdepth, (c.mem_kestenEvent ω).mpr ⟨ht, fun _ ↦ rfl⟩⟩, ?_⟩
  rintro ⟨s, δ⟩ ⟨hdepth', hm⟩
  obtain ⟨hs, hd⟩ := (mem_kestenEvent ⟨s, δ⟩ ω).mp hm
  have he := unique s ⟨hdepth', hs⟩
  subst s
  exact congrArg (Sigma.mk t) (funext fun i ↦ (hd i).symm)

theorem steps_agree {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) {w : List ℕ}
    (hw : w ∈ c.1.steps) : ω.2 w = c.directions w := h.2 w hw

private theorem proper_prefix_mem_steps {v w : List ℕ} (hv : v ≠ []) (hp : v <+: w)
    (hw : w ∈ ordinaryTree c.1.degree) : v ∈ c.1.steps := by
  have hreal : v ∈ ordinaryTree c.1.degree := by
    obtain ⟨r, rfl⟩ := hp
    exact Descriptive.Tree.mem_of_append hw
  have hmem := Set.ext_iff.mp c.tree_vertices v |>.mp hreal
  simp only [PlaneCutPrefix.steps, Finset.mem_insert, Finset.mem_erase]
  rcases hmem with hparent | hexit
  · exact Or.inr ⟨hv, hparent⟩
  · exact Or.inl hexit

theorem position_rootSide {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) (w : List ℕ)
    (hw : w ∈ ordinaryTree c.1.degree) :
    position 0 ω.2 w = position 0 c.directions w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton v j ih =>
    rw [position_child, position_child, ih (Descriptive.Tree.mem_of_append hw),
      c.steps_agree h (c.proper_prefix_mem_steps (by simp) (List.prefix_refl _) hw)]

/-- The outward spine starts at the departing child after the prefix. -/
theorem continuation_spine {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) (n : ℕ) :
    c.1.exitWord ++ spine (c.continuation ω).1 n = spine ω.1 (c.1.exitWord.length + n) := by
  induction n with
  | zero => simpa [spine] using h.1.1.symm
  | succ n ih =>
    rw [spine, ← List.append_assoc, ih, show c.1.exitWord.length + (n + 1) =
      (c.1.exitWord.length + n) + 1 by omega, spine]
    rfl

theorem continuation_vertex {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) (w : List ℕ) :
    c.1.exitWord ++ w ∈ kestenTree ω.1 ↔ w ∈ kestenTree (c.continuation ω).1 := by
  have deg (v : List ℕ) :
      kestenDegree ω.1 (c.1.exitWord ++ v) = kestenDegree (c.continuation ω).1 v := by
    have hit : c.1.exitWord ++ v = spine ω.1 (c.1.exitWord.length + v.length) ↔
        v = spine (c.continuation ω).1 v.length := by
      rw [← c.continuation_spine h, List.append_right_inj]
    simp only [kestenDegree, hit, List.length_append]
    rfl
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil]
    exact iff_of_true (h.1.1 ▸ spine_mem_kestenTree ω.1 _) (root_mem_ordinaryTree _)
  | append_singleton v j ih =>
    rw [← List.append_assoc]
    change (c.1.exitWord ++ v) ++ [j] ∈ ordinaryTree (kestenDegree ω.1) ↔
      v ++ [j] ∈ ordinaryTree (kestenDegree (c.continuation ω).1)
    rw [child_mem_ordinaryTree, child_mem_ordinaryTree, deg]
    exact and_congr_left fun _ ↦ ih

theorem continuation_position (ω : SpatialSample starDim) (w : List ℕ) :
    position 0 ω.2 (c.1.exitWord ++ w) =
      position (position 0 ω.2 c.1.exitWord) (c.continuation ω).2 w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton v j ih =>
    rw [← List.append_assoc, position_child, position_child, ih]
    change _ + dirVec (ω.2 ((c.1.exitWord ++ v) ++ [j])) =
      _ + dirVec (ω.2 (if v ++ [j] = [] then [] else c.1.exitWord ++ (v ++ [j])))
    simp [List.append_assoc]

end SpatialCutPrefix

section FieldRestriction

variable {ι κ α : Type*} [MeasurableSpace α]

private theorem restrict_field_map (μ : Measure α) [IsProbabilityMeasure μ]
    (i : ι) (S : Set α) (hS : MeasurableSet S) (j : κ → ι)
    (hj : Function.Injective j) (hout : ∀ b, j b ≠ i) :
    ((BranchingProcess.fieldMeasure μ).restrict {x : ι → α | x i ∈ S}).map
      (fun x b ↦ x (j b)) = μ S • BranchingProcess.fieldMeasure μ := by
  let m (a : ι) := MeasurableSpace.comap (fun x : ι → α ↦ x a) inferInstance
  let gen (T : Set ι) := ⨆ a ∈ T, m a
  have hme : MeasurableSet[m i] {x : ι → α | x i ∈ S} := ⟨S, hS, rfl⟩
  have heval : Measurable[gen (Set.range j)] (fun (x : ι → α) (b : κ) ↦ x (j b)) := by
    let : MeasurableSpace (ι → α) := gen (Set.range j)
    apply measurable_pi_iff.mpr
    intro b
    exact (comap_measurable _).mono (le_iSup_of_le (j b) (le_iSup_of_le ⟨b, rfl⟩ le_rfl)) le_rfl
  have h_indep : Indep (m i) (gen (Set.range j)) (BranchingProcess.fieldMeasure μ) := by
    have h := indep_iSup_of_disjoint
      (fun a : ι ↦ (measurable_pi_apply (X := fun _ : ι ↦ α) a).comap_le)
      (BranchingProcess.coord_iIndepFun (ι := ι) μ)
      (S := {i}) (T := Set.range j) (Set.disjoint_left.mpr (by
        rintro k hk ⟨b, hb⟩
        have : k = i := hk
        subst k
        exact hout b hb))
    simpa [m, gen] using h
  have hread : MeasurePreserving (fun (x : ι → α) (b : κ) ↦ x (j b))
      (BranchingProcess.fieldMeasure μ) (BranchingProcess.fieldMeasure μ) :=
    ⟨Measurable.of_eval (fun b ↦ measurable_pi_apply (j b)),
      Measure.map_infinitePi_infinitePi_of_inj hj⟩
  ext A hA
  rw [Measure.map_apply hread.measurable hA, Measure.restrict_apply (hread.measurable hA),
    Set.inter_comm, (h_indep.indepSet_of_measurableSet hme (heval hA)).measure_inter_eq_mul,
    hread.measure_preimage hA.nullMeasurableSet, Measure.smul_apply, smul_eq_mul,
    show BranchingProcess.fieldMeasure μ {x : ι → α | x i ∈ S} = μ S from
      BranchingProcess.coord_law μ i hS]

end FieldRestriction

/-- Read an outward address in the eternal presentation by following the
marked children as long as they agree. The head records the ancestor level. -/
def outwardCode (m : ℕ → MarkedFamily) (n : ℕ) : List ℕ → List ℕ
  | [] => [n + 1]
  | j :: w => if j = (m n).2.val then outwardCode m (n + 1) w else (n + 1) :: j :: w

private theorem outwardCode_head (m : ℕ → MarkedFamily) (n : ℕ) (w : List ℕ) :
    ∃ a ≥ n + 1, ∃ z, outwardCode m n w = a :: z := by
  induction w generalizing n with
  | nil => exact ⟨n + 1, le_rfl, [], rfl⟩
  | cons j w ih =>
    by_cases h : j = (m n).2.val
    · obtain ⟨a, ha, z, hz⟩ := ih (n + 1)
      exact ⟨a, by omega, z, by simpa [outwardCode, h] using hz⟩
    · exact ⟨n + 1, le_rfl, j :: w, by simp [outwardCode, h]⟩

private theorem outwardCode_injective (m : ℕ → MarkedFamily) (n : ℕ) :
    Function.Injective (outwardCode m n) := by
  intro v
  induction v generalizing n with
  | nil =>
    rintro (_ | ⟨j, w⟩) hv
    · rfl
    · by_cases h : j = (m n).2.val
      · obtain ⟨a, ha, z, hz⟩ := outwardCode_head m (n + 1) w
        simp only [outwardCode, ite_eq_left h, hz, List.cons.injEq] at hv
        omega
      · simp [outwardCode, h] at hv
  | cons j v ih =>
    rintro (_ | ⟨k, w⟩) hv
    · by_cases h : j = (m n).2.val
      · obtain ⟨a, ha, z, hz⟩ := outwardCode_head m (n + 1) v
        simp only [outwardCode, ite_eq_left h, hz, List.cons.injEq] at hv
        omega
      · simp [outwardCode, h] at hv
    · by_cases hj : j = (m n).2.val <;> by_cases hk : k = (m n).2.val
      · have e := ih (n + 1) (by simpa only [outwardCode, ite_eq_left hj, ite_eq_left hk] using hv)
        simp [hj, hk, e]
      · obtain ⟨a, ha, z, hz⟩ := outwardCode_head m (n + 1) v
        simp only [outwardCode, ite_eq_left hj, ite_eq_right hk, hz, List.cons.injEq] at hv
        omega
      · obtain ⟨a, ha, z, hz⟩ := outwardCode_head m (n + 1) w
        simp only [outwardCode, ite_eq_right hj, ite_eq_left hk, hz, List.cons.injEq] at hv
        omega
      · simpa [outwardCode, hj, hk] using hv

def outwardStepCode (m : ℕ → MarkedFamily) (w : List ℕ) : List ℕ :=
  if w = [] then [] else outwardCode m 0 w

private theorem outwardStepCode_injective (m : ℕ → MarkedFamily) :
    Function.Injective (outwardStepCode m) := by
  intro v w h
  by_cases hv : v = [] <;> by_cases hw : w = []
  · exact hv.trans hw.symm
  · obtain ⟨a, _, z, hz⟩ := outwardCode_head m 0 w
    simp [outwardStepCode, hv, hw, hz] at h
  · obtain ⟨a, _, z, hz⟩ := outwardCode_head m 0 v
    simp [outwardStepCode, hv, hw, hz] at h
  · exact outwardCode_injective m 0 (by simpa [outwardStepCode, hv, hw] using h)

private theorem outwardCode_ne_root (m : ℕ → MarkedFamily) (w : List ℕ) :
    outwardCode m 0 w ≠ [0] := by
  obtain ⟨a, ha, z, hz⟩ := outwardCode_head m 0 w
  intro he
  have he' : a = 0 := (List.cons.inj (hz.symm.trans he)).1
  omega

private theorem outwardStepCode_ne_entrance (m : ℕ → MarkedFamily) (w : List ℕ) :
    outwardStepCode m w ≠ [1] := by
  cases w with
  | nil => simp [outwardStepCode]
  | cons j w =>
    intro h
    apply List.cons_ne_nil j w
    exact outwardCode_injective m 0 (by simpa [outwardStepCode, outwardCode] using h)

section OutwardMeasurability

local instance cutWordSpace : MeasurableSpace (List ℕ) := ⊤
local instance cutWordDiscrete : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ ↦ trivial⟩

private theorem measurable_outwardCode (n : ℕ) (w : List ℕ) :
    Measurable (fun m : ℕ → MarkedFamily ↦ outwardCode m n w) := by
  induction w generalizing n with
  | nil => exact measurable_const
  | cons j w ih =>
    refine (ih (n + 1)).ite ?_ measurable_const
    exact measurableSet_eq_fun measurable_const
      ((measurable_of_countable (f := fun f : MarkedFamily ↦ f.2.val)).comp (measurable_pi_apply n))

private theorem measurable_readIndex {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    {f : X → List ℕ → α} {j : X → List ℕ} (hf : Measurable f) (hj : Measurable j) :
    Measurable (fun x ↦ f x (j x)) := by
  intro S hS
  have he : (fun x ↦ f x (j x)) ⁻¹' S =
      ⋃ w : List ℕ, j ⁻¹' {w} ∩ (fun x ↦ f x w) ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨j x, rfl, h⟩, fun ⟨w, h, hw⟩ ↦ h ▸ hw⟩
  rw [he]
  exact .iUnion fun w ↦ (hj (measurableSet_singleton w)).inter
    (((measurable_pi_apply w).comp hf) hS)

/-- Read the continuation in the direction of the ancestors, dropping the
initial leaf and its incoming step. -/
def readOutward (ω : SpatialSample starDim) : SpatialSample starDim :=
  ((ω.1.1, fun w ↦ ω.1.2 (outwardCode ω.1.1 0 w)),
    fun w ↦ ω.2 (outwardStepCode ω.1.1 w))

theorem measurable_readOutward : Measurable readOutward := by
  have hm : Measurable (fun ω : SpatialSample starDim ↦ ω.1.1) := measurable_fst.comp measurable_fst
  refine (hm.prodMk (Measurable.of_eval fun w ↦ ?_)).prodMk (Measurable.of_eval fun w ↦ ?_)
  · exact measurable_readIndex (measurable_snd.comp measurable_fst)
      ((measurable_outwardCode 0 w).comp hm)
  · apply measurable_readIndex measurable_snd
    change Measurable (fun x : SpatialSample starDim ↦ outwardStepCode x.1.1 w)
    by_cases h : w = []
    · simp [outwardStepCode, h]
    · simpa only [outwardStepCode, ite_eq_right h, Function.comp_def] using
        (measurable_outwardCode 0 w).comp hm

end OutwardMeasurability

def eternalEntrance (a : Dir starDim) : Set (SpatialSample starDim) :=
  {ω | ω.1.2 [0] = 0 ∧ ω.2 [1] = a}

theorem measurableSet_eternalEntrance (a : Dir starDim) : MeasurableSet (eternalEntrance a) := by
  have hO : Measurable (fun ω : SpatialSample starDim ↦ ω.1.2 [0]) :=
    (measurable_pi_apply [0]).comp (measurable_snd.comp measurable_fst)
  have hS : Measurable (fun ω : SpatialSample starDim ↦ ω.2 [1]) :=
    (measurable_pi_apply [1]).comp measurable_snd
  exact (measurableSet_eq_fun hO measurable_const).inter (measurableSet_eq_fun hS measurable_const)

/-- Unnormalized law at the eternal root when it has no children and the
step to its parent has a prescribed direction (lines 671–673). -/
theorem eternalEntrance_integral (p : CriticalOffspring) (a : Dir starDim)
    (F : SpatialSample starDim → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω in eternalEntrance a, F (readOutward ω) ∂spatialLaw p starDim) =
      (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹) * ∫⁻ ω, F ω ∂spatialLaw p starDim := by
  let P := BranchingProcess.fieldMeasure (ι := ℕ) p.markedLaw.toMeasure
  let O := ordinaryLaw p
  let S := edgeStepLaw starDim
  let E : Set OffspringField := {f | f [0] ∈ ({0} : Set ℕ)}
  let J : Set (StepField starDim) := {δ | δ [1] ∈ ({a} : Set (Dir starDim))}
  have he : eternalEntrance a = (Set.univ ×ˢ E) ×ˢ J := by
    ext ω
    simp [eternalEntrance, E, J]
  have h readMark :
      ((O.restrict E).prod (S.restrict J)).map
        (Prod.map (fun f w ↦ f (outwardCode readMark 0 w))
          (fun δ w ↦ δ (outwardStepCode readMark w))) =
        (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹) • (O.prod S) := by
    have hO := restrict_field_map p.μ.toMeasure [0] {0} (measurableSet_singleton _)
      (outwardCode readMark 0) (outwardCode_injective readMark 0) (outwardCode_ne_root readMark)
    have hS := restrict_field_map (stepLaw starDim) [1] {a} (measurableSet_singleton _)
      (outwardStepCode readMark) (outwardStepCode_injective readMark) (outwardStepCode_ne_entrance readMark)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hO
    rw [stepLaw_singleton] at hS
    change ((O.restrict E).map _) = p.μ 0 • O at hO
    change ((S.restrict J).map _) = _ • S at hS
    rw [← Measure.map_prod_map _ _ (Measurable.of_eval (fun _ ↦ measurable_pi_apply _))
      (Measurable.of_eval (fun _ ↦ measurable_pi_apply _))]
    change ((O.restrict E).map _).prod ((S.restrict J).map _) = _
    rw [hO, hS, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    norm_num
  have hm : Measurable (fun ω ↦ F (readOutward ω)) := hF.comp measurable_readOutward
  rw [he, spatialLaw, kestenLaw, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hm.aemeasurable]
  change (∫⁻ z, ∫⁻ δ, F (readOutward (z, δ)) ∂S.restrict J ∂P.prod (O.restrict E)) = _
  have meas : Measurable (fun z : KestenSample ↦ ∫⁻ δ, F (readOutward (z, δ)) ∂S.restrict J) :=
    hm.lintegral_prod_right'
  rw [lintegral_prod _ meas.aemeasurable]
  have hF' (m : ℕ → MarkedFamily) : Measurable
      (fun w : OffspringField × StepField starDim ↦ F ((m, w.1), w.2)) :=
    hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  calc
    _ = ∫⁻ m, (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹) *
        (∫⁻ f, ∫⁻ δ, F ((m, f), δ) ∂S ∂O) ∂P := by
      apply lintegral_congr
      intro m
      have hread : Measurable (Prod.map
          (fun (f : OffspringField) w ↦ f (outwardCode m 0 w))
          (fun (δ : StepField starDim) w ↦ δ (outwardStepCode m w))) :=
        (Measurable.of_eval (fun _ ↦ measurable_pi_apply _)).prodMap
          (Measurable.of_eval (fun _ ↦ measurable_pi_apply _))
      change (∫⁻ f, ∫⁻ δ, ((fun w : OffspringField × StepField starDim ↦ F ((m, w.1), w.2)) ∘
          Prod.map (fun f w ↦ f (outwardCode m 0 w))
            (fun δ w ↦ δ (outwardStepCode m w))) (f, δ) ∂S.restrict J ∂O.restrict E) = _
      rw [← lintegral_prod _ ((hF' m).comp hread).aemeasurable]
      simp only [Function.comp_apply]
      rw [← lintegral_map (hF' m) hread, h m, lintegral_smul_measure, smul_eq_mul,
        lintegral_prod _ (hF' m).aemeasurable]
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (p.μ.apply_ne_top 0) (ENNReal.inv_ne_top.mpr starDegree_ne_zero))]
      congr 1
      rw [lintegral_prod (μ := P.prod O) (ν := S) _ hF.aemeasurable,
        lintegral_prod (μ := P) (ν := O) _ hF.lintegral_prod_right'.aemeasurable]

/-- The leaf has exactly one neighbor among the actual vertices. -/
def EternalLeaf (t : SpatialTree starDim) (v w : Address) : Prop :=
  v ∈ t.vertices ∧ w ∈ t.vertices ∧ t.graph.Adj v w ∧
    ∀ u ∈ t.vertices, t.graph.Adj v u → u = w

theorem eternalRoot_leaf_iff (x : Site starDim) (ω : SpatialSample starDim) :
    EternalLeaf (eternalTree x ω) (0, []) (1, []) ↔ ω.1.2 [0] = 0 := by
  have hbase : (0, []) ∈ (eternalTree x ω).vertices := (originVertex x ω).property
  have hparent : (1, []) ∈ (eternalTree x ω).vertices := trivial
  have ha : (eternalTree x ω).graph.Adj (0, []) (1, []) := ⟨by decide, Or.inl rfl⟩
  constructor
  · intro h
    by_contra hn
    have hlt : 0 < ω.1.2 [0] := Nat.pos_of_ne_zero hn
    have hc : (0, [0]) ∈ (eternalTree x ω).vertices :=
      (child_mem_ordinaryTree (fun w ↦ ω.1.2 (0 :: w)) [] 0).mpr ⟨root_mem_ordinaryTree _, hlt⟩
    have hh : (eternalTree x ω).graph.Adj (0, []) (0, [0]) :=
      ⟨by decide, Or.inr rfl⟩
    exact (by decide : (0, [0]) ≠ ((1, []) : Address)) (h.2.2.2 _ hc hh)
  · intro h
    refine ⟨hbase, hparent, ha, ?_⟩
    rintro ⟨n, w⟩ hw ⟨hne, hap | hap⟩
    · exact hap.symm
    · cases w with
      | nil =>
        have hn : n + 1 = 0 := congrArg Prod.fst hap
        omega
      | cons j w =>
        have hn : n = 0 := congrArg Prod.fst hap
        subst n
        have hn : List.dropLast (j :: w) = [] := congrArg Prod.snd hap
        have hword : j :: w = [(j :: w).getLast (by simp)] := by
          conv_lhs => rw [← List.dropLast_append_getLast (l := j :: w) (by simp), hn, List.nil_append]
        rw [hword] at hw
        have hh := (child_mem_ordinaryTree (fun v ↦ ω.1.2 (0 :: v)) []
          (List.getLast (j :: w) (by simp))).mp hw
        have hbad : List.getLast (j :: w) (by simp) < ω.1.2 [0] := hh.2
        omega

theorem eternalEntrance_iff (x : Site starDim) (ω : SpatialSample starDim) (a : Dir starDim) :
    ω ∈ eternalEntrance a ↔ EternalLeaf (eternalTree x ω) (0, []) (1, []) ∧
      (eternalTree x ω).site (1, []) = x + dirVec a := by
  rw [eternalRoot_leaf_iff]
  change (_ ∧ _) ↔ (_ ∧ position (ancestorSite ω.2 x 1) (fun w ↦ ω.2 (1 :: w)) [] = _)
  rw [position_nil]
  change (_ ∧ ω.2 [1] = a) ↔ (_ ∧ x + dirVec (ω.2 [1]) = x + dirVec a)
  have hinj : ∀ b c : Dir starDim, dirVec b = dirVec c → b = c := fun _ _ h ↦ star_dir_unique h
  exact and_congr_right fun _ ↦
    ⟨congrArg (fun b : Dir starDim ↦ x + dirVec b), fun h ↦ hinj _ _ (add_left_cancel h)⟩

private def spineFrom (m : ℕ → MarkedFamily) (i : ℕ) :=
  spine (fun n ↦ m (i + n), fun _ ↦ 0)

private theorem spineFrom_succ (m : ℕ → MarkedFamily) (i n : ℕ) :
    spineFrom m i (n + 1) = (m i).2.val :: spineFrom m (i + 1) n := by
  induction n with
  | zero => simp [spineFrom, spine]
  | succ n ih =>
    change spineFrom m i (n + 1) ++ [(m (i + (n + 1))).2.val] =
      (m i).2.val :: (spineFrom m (i + 1) n ++ [(m (i + 1 + n)).2.val])
    rw [ih, List.cons_append, show i + (n + 1) = i + 1 + n by omega]

private theorem outwardCode_spineFrom (m : ℕ → MarkedFamily) (i n : ℕ) (w : List ℕ) :
    outwardCode m i (spineFrom m i n ++ w) = outwardCode m (i + n) w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [spineFrom_succ, List.cons_append, outwardCode, ite_eq_left rfl, ih]
    congr 1
    omega

theorem outwardCode_spine (ω : SpatialSample starDim) (n : ℕ) (w : List ℕ) :
    outwardCode ω.1.1 0 (spine (readOutward ω).1 n ++ w) = outwardCode ω.1.1 n w := by
  have hs (m : ℕ → MarkedFamily) (f g : OffspringField) (i : ℕ) :
      spine (m, f) i = spine (m, g) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [spine, spine, ih]
  have h : spine (readOutward ω).1 n = spineFrom ω.1.1 0 n := by
    simpa [readOutward, spineFrom] using
      hs ω.1.1 (fun w ↦ ω.1.2 (outwardCode ω.1.1 0 w)) (fun _ ↦ 0) n
  simpa [h] using outwardCode_spineFrom ω.1.1 0 n w

def outwardWord (ω : SpatialSample starDim) (a : Address) : List ℕ :=
  spine (readOutward ω).1 (a.1 - 1) ++ a.2

theorem mem_eternalVertices_iff {ω : SpatialSample starDim} {n : ℕ} {w : List ℕ}
    (h : ∀ j t, w = j :: t → j ≠ (ω.1.1 n).2.val) :
    (n + 1, w) ∈ eternalVertices ω.1 ↔
      outwardWord ω (n + 1, w) ∈ kestenTree (readOutward ω).1 := by
  cases w with
  | nil =>
    exact iff_of_true trivial (by simpa [outwardWord] using spine_mem_kestenTree (readOutward ω).1 n)
  | cons j w =>
    have hm : j ≠ (ω.1.1 n).2.val := h j w rfl
    change (j < (ω.1.1 n).1 ∧ j ≠ (ω.1.1 n).2.val ∧
      w ∈ ordinaryTree (fun t ↦ ω.1.2 ((n + 1) :: j :: t))) ↔
      spine (readOutward ω).1 n ++ j :: w ∈ kestenTree (readOutward ω).1
    have field (t : List ℕ) :
        (readOutward ω).1.2 (spine (readOutward ω).1 n ++ j :: t) =
          ω.1.2 ((n + 1) :: j :: t) := by
      change ω.1.2 (outwardCode ω.1.1 0 (spine (readOutward ω).1 n ++ j :: t)) = _
      rw [outwardCode_spine, outwardCode, ite_eq_right hm]
    refine ⟨fun ⟨hk, _, hb⟩ ↦ (side_child_ordinaryTree (readOutward ω).1 n j hk hm w).mpr (by
      simpa only [field] using hb), fun hmem ↦ ?_⟩
    have initial : spine (readOutward ω).1 n ++ [j] ∈ kestenTree (readOutward ω).1 :=
      Descriptive.Tree.mem_of_append (y := w) (by simpa [List.append_assoc] using hmem)
    have hk : j < (ω.1.1 n).1 := by
      simpa [kestenDegree, readOutward] using ((child_mem_ordinaryTree _ _ _).mp initial).2
    refine ⟨hk, hm, ?_⟩
    simpa only [field] using (side_child_ordinaryTree (readOutward ω).1 n j hk hm w).mp hmem

theorem outwardWord_code {ω : SpatialSample starDim} {a : Address}
    (ha : a ∈ eternalVertices ω.1) (hpos : a.1 ≠ 0) :
    outwardCode ω.1.1 0 (outwardWord ω a) = a.1 :: a.2 := by
  rcases a with ⟨_ | n, w⟩
  · exact (hpos rfl).elim
  · change outwardCode ω.1.1 0 (spine (readOutward ω).1 n ++ w) = (n + 1) :: w
    rw [outwardCode_spine]
    cases w with
    | nil => rfl
    | cons j w => exact ite_eq_right ha.2.1

theorem outwardWord_mem {ω : SpatialSample starDim} {a : Address}
    (ha : a ∈ eternalVertices ω.1) (hpos : a.1 ≠ 0) :
    outwardWord ω a ∈ kestenTree (readOutward ω).1 := by
  rcases a with ⟨_ | n, w⟩
  · exact (hpos rfl).elim
  · refine (mem_eternalVertices_iff (n := n) fun j v h ↦ ?_).mp ha
    subst w
    exact ha.2.1

/-- The positive-height vertices of the eternal tree, read outwards from
the parent of its root. -/
def eternalContinuationEquiv (ω : SpatialSample starDim) :
    {a : Address // a ∈ eternalVertices ω.1 ∧ a.1 ≠ 0} ≃
      {w : List ℕ // w ∈ kestenTree (readOutward ω).1} := by
  refine Equiv.ofBijective (fun a ↦ ⟨outwardWord ω a.val, outwardWord_mem a.property.1 a.property.2⟩) ⟨?_, ?_⟩
  · intro a b he
    have hcode := congrArg (fun w : {w : List ℕ // w ∈ kestenTree (readOutward ω).1} ↦
      outwardCode ω.1.1 0 w.val) he
    change outwardCode ω.1.1 0 (outwardWord ω a.val) = outwardCode ω.1.1 0 (outwardWord ω b.val) at hcode
    rw [outwardWord_code a.property.1 a.property.2, outwardWord_code b.property.1 b.property.2] at hcode
    exact Subtype.ext (Prod.ext (List.cons.inj hcode).1 (List.cons.inj hcode).2)
  · intro ⟨w, hw⟩
    obtain ⟨n, hb, _⟩ := existsUnique_bush (readOutward ω).1 hw
    obtain ⟨v, hv⟩ := hb.2.1
    have hword : outwardWord ω (n + 1, v) = w := hv
    have hmark (j : ℕ) (t : List ℕ) (he : v = j :: t) : j ≠ (ω.1.1 n).2.val := by
      intro hm
      apply hb.2.2
      refine ⟨t, ?_⟩
      rw [spine, ← hv, he, hm]
      simp [List.append_assoc, readOutward]
    have ha := (mem_eternalVertices_iff hmark).mpr (hword.symm ▸ hw)
    exact ⟨⟨(n + 1, v), ha, Nat.succ_ne_zero _⟩, Subtype.ext hword⟩

private theorem position_append_field {d : ℕ} (x : Site d) (δ : StepField d) (v w : List ℕ) :
    position x δ (v ++ w) = position (position x δ v) (fun r ↦ δ (v ++ r)) w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    rw [← List.append_assoc, position_child, position_child, ih, List.append_assoc]

private theorem outward_ancestorSite (x : Site starDim) (ω : SpatialSample starDim) (n : ℕ) :
    ancestorSite ω.2 x (n + 1) =
      position (x + dirVec (ω.2 [1])) (readOutward ω).2 (spine (readOutward ω).1 n) := by
  induction n with
  | zero => simp [spine, ancestorSite]
  | succ n ih =>
    rw [ancestorSite, ih]
    conv_rhs => rw [spine, position_child]
    have he : spine (readOutward ω).1 n ++ [((readOutward ω).1.1 n).2.val] =
        spine (readOutward ω).1 (n + 1) := rfl
    rw [he]
    change _ + dirVec (ω.2 [n + 1 + 1]) =
      _ + dirVec (ω.2 (outwardStepCode ω.1.1 (spine (readOutward ω).1 (n + 1))))
    have hne : spine (readOutward ω).1 (n + 1) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
    have hcode := outwardCode_spine ω (n + 1) []
    rw [List.append_nil, outwardCode] at hcode
    rw [outwardStepCode, ite_eq_right hne, hcode]

theorem eternalContinuation_site (x : Site starDim) (ω : SpatialSample starDim)
    (a : {a : Address // a ∈ eternalVertices ω.1 ∧ a.1 ≠ 0}) :
    (eternalTree x ω).site a.val =
      position (x + dirVec (ω.2 [1])) (readOutward ω).2 (eternalContinuationEquiv ω a).val := by
  rcases a with ⟨⟨_ | n, w⟩, hw, hn⟩
  · exact (hn rfl).elim
  change position (ancestorSite ω.2 x (n + 1)) (fun v ↦ ω.2 ((n + 1) :: v)) w =
    position (x + dirVec (ω.2 [1])) (readOutward ω).2 (spine (readOutward ω).1 n ++ w)
  rw [position_append_field, outward_ancestorSite]
  cases w with
  | nil => simp
  | cons j w =>
    have hj : j ≠ (ω.1.1 n).2.val := hw.2.1
    have eq (u : List ℕ) : (readOutward ω).2 (spine (readOutward ω).1 n ++ j :: u) =
        ω.2 ((n + 1) :: j :: u) := by
      change ω.2 (outwardStepCode ω.1.1 (spine (readOutward ω).1 n ++ j :: u)) = _
      rw [outwardStepCode, ite_eq_right (by simp), outwardCode_spine, outwardCode, ite_eq_right hj]
    generalize hx : position (x + dirVec (ω.2 [1])) (readOutward ω).2
      (spine (readOutward ω).1 n) = y
    clear hw hn hx
    induction w using List.reverseRecOn with
    | nil =>
      change position y _ ([] ++ [j]) = position y _ ([] ++ [j])
      rw [position_child, position_child, position_nil, position_nil]
      exact congrArg (fun a : Dir starDim ↦ y + dirVec a) (eq []).symm
    | append_singleton v k ih =>
      change position y _ ((j :: v) ++ [k]) = position y _ ((j :: v) ++ [k])
      rw [position_child, position_child, ih]
      exact congrArg (fun a : Dir starDim ↦ _ + dirVec a) (eq (v ++ [k])).symm

def WordAdjacent (a b : List ℕ) : Prop :=
  (a ≠ [] ∧ a.dropLast = b) ∨ (b ≠ [] ∧ b.dropLast = a)

theorem wordAdjacent_symm {a b : List ℕ} (h : WordAdjacent a b) :
    WordAdjacent b a := h.symm

private theorem dropLast_ne {w : List ℕ} (h : w ≠ []) : w.dropLast ≠ w := by
  intro he
  have hl := congrArg List.length he
  have hp : 0 < w.length := List.length_pos_iff_ne_nil.mpr h
  simp only [List.length_dropLast] at hl
  omega

theorem wordAdjacent_ne {a b : List ℕ} (h : WordAdjacent a b) : a ≠ b := by
  rintro rfl
  rcases h with ⟨h, he⟩ | ⟨h, he⟩ <;> exact dropLast_ne h he

private theorem dropLast_append_right {v w : List ℕ} (hw : w ≠ []) :
    (v ++ w).dropLast = v ++ w.dropLast := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w j _ => rw [← List.append_assoc, List.dropLast_concat, List.dropLast_concat]

private theorem outwardWord_of_parent {ω : SpatialSample starDim} {a b : Address}
    (ha : a.1 ≠ 0) (h : parent a = b) :
    WordAdjacent (outwardWord ω a) (outwardWord ω b) := by
  subst b
  rcases a with ⟨_ | n, w⟩
  · exact (ha rfl).elim
  cases w with
  | nil =>
    right
    change spine (readOutward ω).1 (n + 1) ++ [] ≠ [] ∧
      (spine (readOutward ω).1 (n + 1) ++ []).dropLast = spine (readOutward ω).1 n ++ []
    simp [spine]
  | cons j w =>
    left
    change spine (readOutward ω).1 n ++ j :: w ≠ [] ∧
      (spine (readOutward ω).1 n ++ j :: w).dropLast =
        spine (readOutward ω).1 n ++ (j :: w).dropLast
    exact ⟨by simp, dropLast_append_right (by simp)⟩

private theorem predecessor_address {ω : SpatialSample starDim} {a : Address}
    (ha : a ∈ eternalVertices ω.1) (hpos : a.1 ≠ 0) (hne : outwardWord ω a ≠ []) :
    ∃ b : {b : Address // b ∈ eternalVertices ω.1 ∧ b.1 ≠ 0},
      outwardWord ω b.val = (outwardWord ω a).dropLast ∧ (parent a = b.val ∨ parent b.val = a) := by
  rcases a with ⟨_ | n, w⟩
  · exact (hpos rfl).elim
  cases w with
  | nil =>
    cases n with
    | zero => exact (hne rfl).elim
    | succ n =>
      refine ⟨⟨(n + 1, []), trivial, Nat.succ_ne_zero _⟩, ?_, Or.inr rfl⟩
      change spine (readOutward ω).1 n ++ [] = (spine (readOutward ω).1 (n + 1) ++ []).dropLast
      simp [spine]
  | cons j w =>
    let b : Address := (n + 1, (j :: w).dropLast)
    have hb : b ∈ eternalVertices ω.1 := by
      cases w with
      | nil => trivial
      | cons k w =>
        change j < (ω.1.1 n).1 ∧ j ≠ (ω.1.1 n).2.val ∧
          (k :: w).dropLast ∈ ordinaryTree (fun t ↦ ω.1.2 ((n + 1) :: j :: t))
        obtain ⟨hs, hm, hw⟩ := ha
        have happ : (k :: w).dropLast ++ [(k :: w).getLast (by simp)] = k :: w :=
          List.dropLast_append_getLast (by simp)
        exact ⟨hs, hm, Descriptive.Tree.mem_of_append (happ.symm ▸ hw)⟩
    exact ⟨⟨b, hb, Nat.succ_ne_zero _⟩, (dropLast_append_right (by simp)).symm, Or.inl rfl⟩

private theorem eternalContinuation_adj (x : Site starDim) (ω : SpatialSample starDim)
    (a b : {a : Address // a ∈ eternalVertices ω.1 ∧ a.1 ≠ 0}) :
    (eternalTree x ω).graph.Adj a.val b.val ↔ WordAdjacent (outwardWord ω a.val) (outwardWord ω b.val) := by
  constructor
  · rintro ⟨_, hb | ha⟩
    · exact outwardWord_of_parent a.property.2 hb
    · exact wordAdjacent_symm (outwardWord_of_parent b.property.2 ha)
  · have adj_of_pred (u v : {a : Address // a ∈ eternalVertices ω.1 ∧ a.1 ≠ 0})
        (hu : outwardWord ω u.val ≠ []) (hp : (outwardWord ω u.val).dropLast = outwardWord ω v.val) :
        (eternalTree x ω).graph.Adj u.val v.val := by
      obtain ⟨w, hw, h⟩ := predecessor_address u.property.1 u.property.2 hu
      have he : w = v := (eternalContinuationEquiv ω).injective (Subtype.ext (hw.trans hp))
      subst w
      exact ⟨fun he ↦ dropLast_ne hu (hp.trans (congrArg (outwardWord ω) he.symm)), h⟩
    rintro (⟨ha, he⟩ | ⟨hb, he⟩)
    · exact adj_of_pred a b ha he
    · exact (adj_of_pred b a hb he).symm

/-- The far component of the cut. Address zero holds the replacement leaf
and address one holds the Kesten continuation started at its parent. -/
def farComponent (x y : Site starDim) (ω : SpatialSample starDim) : SpatialTree starDim where
  vertices := {a | a = (0, []) ∨ a.1 = 1 ∧ a.2 ∈ kestenTree ω.1}
  graph :=
    { Adj := fun a b ↦ (a.1 = 1 ∧ b.1 = 1 ∧ WordAdjacent a.2 b.2) ∨
        (a = (0, []) ∧ b = (1, [])) ∨ (a = (1, []) ∧ b = (0, []))
      symm := ⟨fun a b h ↦ by
        rcases h with ⟨ha, hb, hab⟩ | h | h
        · exact Or.inl ⟨hb, ha, wordAdjacent_symm hab⟩
        · exact Or.inr (Or.inr h.symm)
        · exact Or.inr (Or.inl h.symm)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨_, _, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact wordAdjacent_ne h rfl
        · cases h.symm.trans h'
        · cases h.symm.trans h'⟩ }
  site := fun a ↦ if a = (0, []) then x else position y ω.2 a.2

def farLeaf (x y : Site starDim) (ω : SpatialSample starDim) : (farComponent x y ω).vertices :=
  ⟨(0, []), Or.inl rfl⟩

private theorem eternal_leaf_zero_vertices {ω : SpatialSample starDim} (h : ω.1.2 [0] = 0)
    (w : List ℕ) : (0, w) ∈ eternalVertices ω.1 ↔ w = [] := by
  change w ∈ ordinaryTree (fun v ↦ ω.1.2 (0 :: v)) ↔ w = []
  exact ⟨fun hw ↦ leaf_prefix_eq (f := fun v ↦ ω.1.2 (0 :: v)) h hw List.nil_prefix,
    fun he ↦ he ▸ root_mem_ordinaryTree (fun v ↦ ω.1.2 (0 :: v))⟩

private theorem farComponent_adj_continuation (x y : Site starDim) (ω : SpatialSample starDim)
    (v w : List ℕ) :
    (farComponent x y ω).graph.Adj (1, v) (1, w) ↔ WordAdjacent v w := by
  change (_ ∧ _ ∧ WordAdjacent v w) ∨ _ ∨ _ ↔ _
  simp

theorem farComponent_adj_leaf (x y : Site starDim) (ω : SpatialSample starDim) (w : List ℕ) :
    (farComponent x y ω).graph.Adj (0, []) (1, w) ↔ w = [] := by
  change (_ ∧ _ ∧ WordAdjacent [] w) ∨ _ ∨ _ ↔ _
  simp

private def farVerticesEquiv (x y : Site starDim) (ω : SpatialSample starDim) :
    Unit ⊕ {v : List ℕ // v ∈ kestenTree ω.1} ≃ (farComponent x y ω).vertices :=
  { toFun := Sum.elim (fun _ ↦ farLeaf x y ω) (fun v ↦ ⟨(1, v.val), Or.inr ⟨rfl, v.property⟩⟩)
    invFun := fun v ↦ if h : v.val = (0, []) then .inl () else .inr ⟨v.val.2, (v.property.resolve_left h).2⟩
    left_inv := by
      rintro (_ | v)
      · rfl
      · exact dite_eq_right
          (fun h ↦ (by decide : (1 : ℕ) ≠ 0) (congrArg Prod.fst h))
    right_inv := fun v ↦ by
      dsimp only
      split
      · rename_i h
        exact Subtype.ext h.symm
      · rename_i h
        exact Subtype.ext (Prod.ext (v.property.resolve_left h).1.symm rfl) }

private def eternalLeafVerticesEquiv (x : Site starDim) (ω : SpatialSample starDim)
    (h : ω.1.2 [0] = 0) :
    Unit ⊕ {a : Address // a ∈ eternalVertices ω.1 ∧ a.1 ≠ 0} ≃ (eternalTree x ω).vertices where
  toFun := Sum.elim (fun _ ↦ originVertex x ω) (fun a ↦ ⟨a.val, a.property.1⟩)
  invFun v := if h : v.val.1 = 0 then .inl () else .inr ⟨v.val, v.property, h⟩
  left_inv a := by
    cases a with
    | inl => rfl
    | inr a => exact dite_eq_right a.property.2
  right_inv v := by
    dsimp only
    split
    · rename_i hz
      apply Subtype.ext
      change (0, []) = v.val
      have hv : (0, v.val.2) ∈ eternalVertices ω.1 := hz ▸ v.property
      exact Prod.ext hz.symm ((eternal_leaf_zero_vertices h _).mp hv).symm
    · rfl

/-- Omitting the root leaf of an eternal sample leaves the Kesten
continuation at its parent's site, with addresses and plane order forgotten. -/
theorem eternalEntrance_sameRooted (x : Site starDim) (ω : SpatialSample starDim) {a : Dir starDim}
    (h : ω ∈ eternalEntrance a) :
    SameRootedTree ⟨eternalTree x ω, originVertex x ω⟩
      ⟨farComponent x (x + dirVec a) (readOutward ω), farLeaf x (x + dirVec a) (readOutward ω)⟩ := by
  let y := x + dirVec a
  let V := eternalLeafVerticesEquiv x ω h.1
  let W := farVerticesEquiv x y (readOutward ω)
  let E := (Equiv.sumCongr (Equiv.refl Unit) (eternalContinuationEquiv ω)).trans W
  refine ⟨V.symm.trans E, rfl, ?_, ?_⟩
  · intro v
    obtain ⟨_ | w, rfl⟩ := V.surjective v
    · exact (origin_site _ _).symm
    · have hs := eternalContinuation_site x ω w
      rw [h.2] at hs
      change (farComponent x y (readOutward ω)).site (V.symm.trans E (V (.inr w))).val = _
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      change (if (1, (eternalContinuationEquiv ω w).val) = ((0, []) : Address) then x else
        position y (readOutward ω).2 (eternalContinuationEquiv ω w).val) = (eternalTree x ω).site w.val
      simpa using hs.symm
  · intro u v
    obtain ⟨u, rfl⟩ := V.surjective u
    obtain ⟨v, rfl⟩ := V.surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases u with
    | inl u =>
      cases v with
      | inl v => simp
      | inr v =>
        change (eternalTree x ω).graph.Adj (0, []) v.val ↔
          (farComponent x y (readOutward ω)).graph.Adj (0, []) (1, outwardWord ω v.val)
        rw [farComponent_adj_leaf]
        have hv := (eternalRoot_leaf_iff x ω).mpr h.1
        refine ⟨fun ha ↦ ?_, fun hw ↦ ?_⟩
        · rw [hv.2.2.2 _ v.property.1 ha]
          rfl
        · have he := congrArg (outwardCode ω.1.1 0) hw
          rw [outwardWord_code v.property.1 v.property.2] at he
          have hp : v.val = (1, []) := Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
          rw [hp]
          exact hv.2.2.1
    | inr u =>
      cases v with
      | inl v =>
        change (eternalTree x ω).graph.Adj u.val (0, []) ↔
          (farComponent x y (readOutward ω)).graph.Adj (1, outwardWord ω u.val) (0, [])
        rw [SimpleGraph.adj_comm (u := u.val), SimpleGraph.adj_comm (u := (1, outwardWord ω u.val)),
          farComponent_adj_leaf]
        have hv := (eternalRoot_leaf_iff x ω).mpr h.1
        refine ⟨fun ha ↦ ?_, fun hw ↦ ?_⟩
        · rw [hv.2.2.2 _ u.property.1 ha]
          rfl
        · have he := congrArg (outwardCode ω.1.1 0) hw
          rw [outwardWord_code u.property.1 u.property.2] at he
          have hp : u.val = (1, []) := Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
          rw [hp]
          exact hv.2.2.1
      | inr v =>
        change (eternalTree x ω).graph.Adj u.val v.val ↔
          (farComponent x y (readOutward ω)).graph.Adj (1, outwardWord ω u.val) (1, outwardWord ω v.val)
        rw [farComponent_adj_continuation]
        exact eternalContinuation_adj x ω u v

section LeafPalm

local instance cuttingAddressSpace : MeasurableSpace Address := ⊤
local instance cuttingAddressDiscrete : DiscreteMeasurableSpace Address := ⟨fun _ ↦ trivial⟩

private def pointedCode (q : PointedTree starDim) :=
  (q.tree.vertices, {p : Address × Address | q.tree.graph.Adj p.1 p.2}, q.tree.site, q.root.val)

private theorem measurable_pointedCode : Measurable pointedCode := comap_measurable _

private theorem measurable_farPointed (x y : Site starDim) :
    Measurable (fun ω : SpatialSample starDim ↦ (⟨farComponent x y ω, farLeaf x y ω⟩ : PointedTree starDim)) := by
  apply measurable_comap_iff.mpr
  have hV : Measurable (fun ω : SpatialSample starDim ↦ (farComponent x y ω).vertices) := by
    apply measurable_set_iff.mpr
    intro a
    apply measurableSet_setOfPred.mp
    exact (MeasurableSet.const _).union
      ((MeasurableSet.const _).inter ((measurableSet_mem_kestenTree a.2).preimage measurable_fst))
  have hS : Measurable (fun ω : SpatialSample starDim ↦ (farComponent x y ω).site) := by
    apply Measurable.of_eval
    intro a
    exact (measurable_const : Measurable (fun _ : SpatialSample starDim ↦ x)).ite
      (MeasurableSet.const (a = (0, []))) ((measurable_position y a.2).comp measurable_snd)
  have hA : Measurable (fun ω : SpatialSample starDim ↦
      {p : Address × Address | (farComponent x y ω).graph.Adj p.1 p.2}) := by
    apply measurable_set_iff.mpr
    intro p
    exact measurable_const
  exact hV.prodMk (hA.prodMk (hS.prodMk measurable_const))

def atLeafFacing (x y : Site starDim) (t : PointedTree starDim) : Prop :=
  t.tree.site t.root.val = x ∧ ∃ w,
    EternalLeaf t.tree t.root.val w ∧ t.tree.site w = y

theorem sameRootedTree_swap {t t' : PointedTree starDim} (h : SameRootedTree t t') :
    SameRootedTree t' t := by
  obtain ⟨e, hr, hs, ha⟩ := h
  exact ⟨e.symm, e.symm_apply_eq.mpr hr.symm,
    fun v ↦ by simpa only [Equiv.apply_symm_apply] using (hs (e.symm v)).symm,
    fun v w ↦ by simpa only [Equiv.apply_symm_apply] using (ha (e.symm v) (e.symm w)).symm⟩

theorem atLeafFacing_transport {x y : Site starDim} {t t' : PointedTree starDim}
    (h : SameRootedTree t t') (hl : atLeafFacing x y t) : atLeafFacing x y t' := by
  obtain ⟨e, hr, hs, ha⟩ := h
  obtain ⟨hx, w, ⟨_, hw, hadj, huniq⟩, hy⟩ := hl
  let v : t.tree.vertices := ⟨w, hw⟩
  refine ⟨?_, (e v).val, ⟨t'.root.property, (e v).property, ?_, ?_⟩, (hs v).trans hy⟩
  · exact hr ▸ (hs t.root).trans hx
  · exact hr ▸ (ha t.root v).mp hadj
  · intro u hu hU
    let r : t'.tree.vertices := ⟨u, hu⟩
    have he : (e.symm r).val = v.val := by
      apply huniq _ (e.symm r).property
      apply (ha t.root (e.symm r)).mpr
      rw [hr, e.apply_symm_apply]
      exact hU
    have hR := congrArg e (Subtype.ext he)
    rw [e.apply_symm_apply] at hR
    exact congrArg Subtype.val hR

private theorem measurableSet_atLeafFacing (x y : Site starDim) :
    MeasurableSet {t : PointedTree starDim | atLeafFacing x y t} := by
  have hV (a : Address) : Measurable (fun t : PointedTree starDim ↦ a ∈ t.tree.vertices) :=
    measurable_set_iff.mp measurable_pointedCode.fst a
  have hA (a b : Address) : Measurable (fun t : PointedTree starDim ↦ t.tree.graph.Adj a b) :=
    measurable_set_iff.mp measurable_pointedCode.snd.fst (a, b)
  have hS (a : Address) : Measurable (fun t : PointedTree starDim ↦ t.tree.site a) :=
    (measurable_pi_apply a).comp measurable_pointedCode.snd.snd.fst
  have hR : Measurable (fun t : PointedTree starDim ↦ t.root.val) :=
    measurable_pointedCode.snd.snd.snd
  have hE (v w : Address) : Measurable (fun t : PointedTree starDim ↦ EternalLeaf t.tree v w) :=
    (hV v).and ((hV w).and ((hA v w).and (.forall fun u ↦
      (hV u).imp ((hA v u).imp measurable_const))))
  have he : {t : PointedTree starDim | atLeafFacing x y t} =
      ⋃ v : Address, ⋃ w : Address,
        {t : PointedTree starDim | t.root.val = v ∧ t.tree.site v = x ∧
          EternalLeaf t.tree v w ∧ t.tree.site w = y} := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, atLeafFacing]
    exact ⟨fun ⟨hx, w, hw, hy⟩ ↦ ⟨t.root.val, w, rfl, hx, hw, hy⟩,
      fun ⟨v, w, h, hx, hw, hy⟩ ↦ ⟨h.symm ▸ hx, w, h.symm ▸ hw, hy⟩⟩
  rw [he]
  exact .iUnion fun v ↦ .iUnion fun w ↦
    (measurableSet_eq_fun hR measurable_const).inter ((measurableSet_eq_fun (hS v) measurable_const).inter
      ((measurableSet_setOfPred.mpr (hE v w)).inter (measurableSet_eq_fun (hS w) measurable_const)))

/-- Pointed tree classes having a leaf at `x` with its only neighbor at `y`. -/
def leafFacing (x y : Site starDim) : Set (RootedTreeClass starDim) :=
  {t | Quot.lift (atLeafFacing x y) (fun _ _ h ↦ propext ⟨atLeafFacing_transport h,
    atLeafFacing_transport (sameRootedTree_swap h)⟩) t}

theorem measurableSet_leafFacing (x y : Site starDim) : MeasurableSet (leafFacing x y) :=
  measurableSet_atLeafFacing x y

private theorem origin_leafFacing_iff (x z : Site starDim) (a : Dir starDim) (ω : SpatialSample starDim) :
    rootAt (eternalTree z ω) (originVertex z ω) ∈ leafFacing x (x + dirVec a) ↔
      z = x ∧ ω ∈ eternalEntrance a := by
  change atLeafFacing x (x + dirVec a) ⟨eternalTree z ω, originVertex z ω⟩ ↔ _
  unfold atLeafFacing
  change ((eternalTree z ω).site (originVertex z ω) = x ∧ ∃ w,
    EternalLeaf (eternalTree z ω) (0, []) w ∧ (eternalTree z ω).site w = x + dirVec a) ↔ _
  rw [origin_site]
  refine and_congr_right fun hz ↦ ?_
  subst z
  rw [eternalEntrance_iff x ω a]
  refine ⟨fun ⟨w, h, hs⟩ ↦ ?_, fun ⟨h, hs⟩ ↦ ⟨(1, []), h, hs⟩⟩
  have hw : (1, []) = w := h.2.2.2 _ trivial ⟨by decide, Or.inl rfl⟩
  exact ⟨hw.symm ▸ h, hw.symm ▸ hs⟩

/-- Apply the supplied Palm normalization to the far leaf, with its site
and the site of its parent prescribed (lines 670–675). -/
theorem palm_leafFacing_integral {U : Type*} [MeasurableSpace U] (p : CriticalOffspring)
    (ν : Measure U) (view : U → SpatialTree starDim) (hPalm : PalmNormalized p ν view)
    (x : Site starDim) (a : Dir starDim) (F : RootedTreeClass starDim → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u, ∑' v : (view u).vertices,
      (leafFacing x (x + dirVec a)).indicator F (rootAt (view u) v) ∂ν) =
      (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹) * ∫⁻ ω,
        F (rootAt (farComponent x (x + dirVec a) ω) (farLeaf x (x + dirVec a) ω)) ∂spatialLaw p starDim := by
  let y := x + dirVec a
  let f (ω : SpatialSample starDim) := F (rootAt (farComponent x y ω) (farLeaf x y ω))
  have hf : Measurable f := hF.comp (measurable_quot_mk.comp (measurable_farPointed x y))
  rw [hPalm _ (hF.indicator (measurableSet_leafFacing x y))]
  rw [tsum_eq_single x]
  · have he (ω : SpatialSample starDim) :
        (leafFacing x y).indicator F (rootAt (eternalTree x ω) (originVertex x ω)) =
          (eternalEntrance a).indicator (fun w ↦ f (readOutward w)) ω := by
      have hmem : rootAt (eternalTree x ω) (originVertex x ω) ∈ leafFacing x y ↔
          ω ∈ eternalEntrance a := by
        simpa only [true_and] using origin_leafFacing_iff x x a ω
      simp only [Set.indicator_apply, hmem]
      by_cases h : ω ∈ eternalEntrance a
      · have hq := Quot.sound (eternalEntrance_sameRooted x ω h)
        rw [ite_eq_left h, ite_eq_left h]
        exact congrArg F hq
      · simp [h]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_eternalEntrance a), eternalEntrance_integral p a f hf]
  · intro z hz
    have hzero (ω : SpatialSample starDim) :
        rootAt (eternalTree z ω) (originVertex z ω) ∉ leafFacing x y :=
      fun h ↦ hz ((origin_leafFacing_iff x z a ω).mp h).1
    simp [hzero]

end LeafPalm

namespace SpatialCutPrefix

variable (c : SpatialCutPrefix)

abbrev RetainedVertices (ω : SpatialSample starDim) :=
  c.1.parents ⊕ {w : List ℕ // w ∈ kestenTree (c.continuation ω).1}

def rejoinWord {ω : SpatialSample starDim} : c.RetainedVertices ω → List ℕ
  | .inl v => v.val
  | .inr v => c.1.exitWord ++ v.val

/-- The true genealogical cut separates exactly the two vertex classes
before adjoining either of the replacement leaves. -/
def vertexCutEquiv {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    c.RetainedVertices ω ≃ {w : List ℕ // w ∈ kestenTree ω.1} := by
  let e (v : c.RetainedVertices ω) : {w : List ℕ // w ∈ kestenTree ω.1} :=
    ⟨c.rejoinWord v, by
      cases v with
      | inl v => exact ((c.1.rootSide_exact h.1 v.val).mp v.property).1
      | inr v => exact (c.continuation_vertex h v.val).mpr v.property⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro u v he
    have he := congrArg Subtype.val he
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        exact (((c.1.rootSide_exact h.1 a.val).mp a.property).2
          (he.symm ▸ List.prefix_append c.1.exitWord b.val)).elim
    | inr a =>
      cases v with
      | inl b =>
        exact (((c.1.rootSide_exact h.1 b.val).mp b.property).2
          (he ▸ List.prefix_append c.1.exitWord a.val)).elim
      | inr b => exact congrArg Sum.inr (Subtype.ext (List.append_cancel_left he))
  · rintro ⟨v, hv⟩
    by_cases hprefix : c.1.exitWord <+: v
    · obtain ⟨w, rfl⟩ := hprefix
      exact ⟨.inr ⟨w, (c.continuation_vertex h w).mp hv⟩, rfl⟩
    · exact ⟨.inl ⟨v, (c.1.rootSide_exact h.1 v).mpr ⟨hv, hprefix⟩⟩, rfl⟩

private theorem exit_not_prefix_dropLast : ¬c.1.exitWord <+: c.1.exitWord.dropLast := by
  intro h
  have hlen := h.length_le
  have hpos := List.length_pos_iff_ne_nil.mpr c.1.exit_nonempty
  simp only [List.length_dropLast] at hlen
  omega

theorem exitParent_mem : c.1.exitWord.dropLast ∈ c.1.parents := by
  apply (c.1.rootSide _).mpr
  refine ⟨?_, c.exit_not_prefix_dropLast⟩
  have he := List.dropLast_append_getLast c.1.exit_nonempty
  exact Descriptive.Tree.mem_of_append (he.symm ▸ c.1.legal)

theorem across_cut_iff {ω : SpatialSample starDim} (v : c.1.parents)
    (w : {w : List ℕ // w ∈ kestenTree (c.continuation ω).1}) :
    WordAdjacent v.val (c.1.exitWord ++ w.val) ↔
      v.val = c.1.exitWord.dropLast ∧ w.val = [] := by
  have hpre := ((c.1.rootSide v.val).mp v.property).2
  have hw (a : List ℕ) : a.dropLast <+: a := by
    cases a using List.reverseRecOn with
    | nil => exact List.prefix_refl _
    | append_singleton v i => rw [List.dropLast_concat]; exact List.prefix_append _ _
  constructor
  · rintro (⟨_, he⟩ | ⟨_, he⟩)
    · exact (hpre ((he ▸ List.prefix_append c.1.exitWord w.val).trans (hw v.val))).elim
    · by_cases h0 : w.val = []
      · exact ⟨by simpa [h0] using he.symm, h0⟩
      · rw [dropLast_append_right h0] at he
        exact (hpre (he ▸ List.prefix_append c.1.exitWord w.val.dropLast)).elim
  · rintro ⟨he, hw⟩
    exact Or.inr ⟨by simpa [hw] using c.1.exit_nonempty, by simp [hw, he]⟩

theorem wordAdjacent_append (a u v : List ℕ) :
    WordAdjacent (a ++ u) (a ++ v) ↔ WordAdjacent u v := by
  have edge (u v : List ℕ) :
      (a ++ u ≠ [] ∧ (a ++ u).dropLast = a ++ v) ↔ (u ≠ [] ∧ u.dropLast = v) := by
    by_cases h : u = []
    · subst u
      refine ⟨fun ⟨hne, hp⟩ ↦ ?_, fun hn ↦ (hn.1 rfl).elim⟩
      have ha : 0 < a.length := List.length_pos_iff_ne_nil.mpr (by simpa using hne)
      have hl := congrArg List.length hp
      simp only [List.append_nil, List.length_dropLast, List.length_append] at hl
      omega
    · rw [dropLast_append_right h, List.append_right_inj]
      have hne : a ++ u ≠ [] := by simp [h]
      simp [h, hne]
  exact or_congr (edge u v) (edge v u)

theorem ordinary_adj_iff (G : Forest) {v w : List ℕ} (hv : v ∈ ordinaryTree G.ordinary.1)
    (hw : w ∈ ordinaryTree G.ordinary.1) :
    G.adjacent (.inl v) (.inl w) ↔ WordAdjacent v w := by
  change ((IsTreeEdge (ordinaryTree G.ordinary.1) w ∧ w.dropLast = v) ∨
    (IsTreeEdge (ordinaryTree G.ordinary.1) v ∧ v.dropLast = w)) ↔ _
  constructor
  · rintro (⟨h, he⟩ | ⟨h, he⟩)
    · exact Or.inr ⟨h.1, he⟩
    · exact Or.inl ⟨h.1, he⟩
  · rintro (⟨h, he⟩ | ⟨h, he⟩)
    · exact Or.inr ⟨⟨h, hv, he.symm ▸ hw⟩, he⟩
    · exact Or.inl ⟨⟨h, hw, he.symm ▸ hv⟩, he⟩

def departureSite : Site starDim := position 0 c.directions c.1.exitWord.dropLast
def arrivalSite : Site starDim := position 0 c.directions c.1.exitWord

/-- Both copies of the outgoing bond are included as edges to leaves. -/
def cutForest (ω : SpatialSample starDim) : Forest :=
  ⟨c.ordinary, farComponent c.departureSite c.arrivalSite (c.continuation ω)⟩

def retainedVertex {ω : SpatialSample starDim} : c.RetainedVertices ω → Vertex
  | .inl v => .inl v.val
  | .inr v => .inr (1, v.val)

theorem cutForest_retained_site {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (v : c.RetainedVertices ω) :
    (c.cutForest ω).site (c.retainedVertex v) = position 0 ω.2 (c.rejoinWord v) := by
  cases v with
  | inl v =>
    exact (c.position_rootSide h v.val ((c.1.rootSide v.val).mp v.property).1).symm
  | inr v =>
    have he := c.continuation_position ω v.val
    rw [c.position_rootSide h _ c.1.legal] at he
    change (if (1, v.val) = ((0, []) : Address) then c.departureSite else
      position c.arrivalSite (c.continuation ω).2 v.val) = _
    simpa [arrivalSite, rejoinWord] using he.symm

theorem cutForest_near_adj (ω : SpatialSample starDim) (v w : c.1.parents) :
    (c.cutForest ω).adjacent (.inl v.val) (.inl w.val) ↔ WordAdjacent v.val w.val :=
  ordinary_adj_iff _ ((c.1.rootSide _).mp v.property).1 ((c.1.rootSide _).mp w.property).1

theorem cutForest_far_adj (ω : SpatialSample starDim)
    (v w : {w : List ℕ // w ∈ kestenTree (c.continuation ω).1}) :
    (c.cutForest ω).adjacent (.inr (1, v.val)) (.inr (1, w.val)) ↔
      WordAdjacent (c.1.exitWord ++ v.val) (c.1.exitWord ++ w.val) := by
  change (_ ∧ _ ∧ (farComponent c.departureSite c.arrivalSite (c.continuation ω)).graph.Adj
    (1, v.val) (1, w.val)) ↔ _
  have hv : (1, v.val) ∈ (farComponent c.departureSite c.arrivalSite (c.continuation ω)).vertices :=
    Or.inr ⟨rfl, v.property⟩
  have hw : (1, w.val) ∈ (farComponent c.departureSite c.arrivalSite (c.continuation ω)).vertices :=
    Or.inr ⟨rfl, w.property⟩
  rw [farComponent_adj_continuation, wordAdjacent_append]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hv, hw, h⟩⟩

theorem cutForest_near_leaf (ω : SpatialSample starDim) :
    OrdinaryLeaf (c.cutForest ω).ordinary c.1.exitWord ∧
      (c.cutForest ω).adjacent (.inl c.1.exitWord.dropLast) (.inl c.1.exitWord) := by
  refine ⟨c.ordinaryEvent_leaf c.ordinary_mem_event, ?_⟩
  exact (ordinary_adj_iff _ ((c.1.rootSide _).mp c.exitParent_mem).1 c.1.legal).mpr
    (Or.inr ⟨c.1.exit_nonempty, rfl⟩)

theorem cutForest_far_leaf (ω : SpatialSample starDim) :
    EternalLeaf (c.cutForest ω).eternal (0, []) (1, []) := by
  have hw : (1, []) ∈ (c.cutForest ω).eternal.vertices := Or.inr ⟨rfl, root_mem_ordinaryTree _⟩
  refine ⟨Or.inl rfl, hw, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
  intro a ha he
  rcases he with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · cases h
  · exact h
  · cases h

def cutNeighbor {ω : SpatialSample starDim} :
    c.RetainedVertices ω → c.RetainedVertices ω → Vertex
  | .inl _, .inr _ => .inl c.1.exitWord
  | .inr _, .inl _ => .inr (0, [])
  | _, v => c.retainedVertex v

theorem cutNeighbor_adj {ω : SpatialSample starDim} (u v : c.RetainedVertices ω)
    (h : WordAdjacent (c.rejoinWord u) (c.rejoinWord v)) :
    (c.cutForest ω).adjacent (c.retainedVertex u) (c.cutNeighbor u v) := by
  rcases u with u | u <;> rcases v with v | v
  · exact (c.cutForest_near_adj ω u v).mpr h
  · have hu := ((c.across_cut_iff u v).mp h).1
    change (c.cutForest ω).adjacent (.inl u.val) (.inl c.1.exitWord)
    rw [hu]
    exact (c.cutForest_near_leaf ω).2
  · have hu := ((c.across_cut_iff v u).mp (wordAdjacent_symm h)).2
    have hl := c.cutForest_far_leaf ω
    change (c.cutForest ω).adjacent (.inr (1, u.val)) (.inr (0, []))
    rw [hu]
    exact ⟨hl.2.1, hl.1, hl.2.2.1.symm⟩
  · exact (c.cutForest_far_adj ω u v).mpr h

/-- Every old neighbor of a retained vertex corresponds to exactly one
neighbor after the cut. Across the cut this correspondence selects the
new leaf, so degrees and directed terminal coordinates are preserved. -/
def cutNeighborEquiv {ω : SpatialSample starDim} (u : c.RetainedVertices ω) :
    {v : c.RetainedVertices ω // WordAdjacent (c.rejoinWord u) (c.rejoinWord v)} ≃
      {v : Vertex // (c.cutForest ω).adjacent (c.retainedVertex u) v} := by
  let f (v : {v : c.RetainedVertices ω // WordAdjacent (c.rejoinWord u) (c.rejoinWord v)}) :
      {v : Vertex // (c.cutForest ω).adjacent (c.retainedVertex u) v} :=
    ⟨c.cutNeighbor u v.val, c.cutNeighbor_adj u v.val v.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩ ⟨w, hw⟩ he
    have he : c.cutNeighbor u v = c.cutNeighbor u w := congrArg Subtype.val he
    apply Subtype.ext
    rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    · exact (c.notMem_parents_exit ((Sum.inl.inj he) ▸ v.property)).elim
    · exact (c.notMem_parents_exit ((Sum.inl.inj he).symm ▸ w.property)).elim
    · have hv' := ((c.across_cut_iff u v).mp hv).2
      have hw' := ((c.across_cut_iff u w).mp hw).2
      exact congrArg Sum.inr (Subtype.ext (hv'.trans hw'.symm))
    · have hv' := ((c.across_cut_iff v u).mp (wordAdjacent_symm hv)).1
      have hw' := ((c.across_cut_iff w u).mp (wordAdjacent_symm hw)).1
      exact congrArg Sum.inl (Subtype.ext (hv'.trans hw'.symm))
    · have hh : (0, []) = ((1, w.val) : Address) := Sum.inr.inj he
      exact (by cases congrArg Prod.fst hh)
    · have hh : (1, v.val) = ((0, []) : Address) := Sum.inr.inj he
      exact (by cases congrArg Prod.fst hh)
    · exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd (Sum.inr.inj he)))
  · rintro ⟨v, hv⟩
    rcases u with u | u <;> rcases v with v | v
    · have hmem : v ∈ ordinaryTree c.1.degree := by
        rcases hv with ⟨h, _⟩ | ⟨h, he⟩
        · exact h.2.1
        · exact he ▸ h.2.2
      have h := (Set.ext_iff.mp c.tree_vertices v).mp hmem
      rcases h with h | (rfl : v = c.1.exitWord)
      · let w : c.1.parents := ⟨v, h⟩
        exact ⟨⟨.inl w, (c.cutForest_near_adj ω u w).mp hv⟩, rfl⟩
      · let w : {w : List ℕ // w ∈ kestenTree (c.continuation ω).1} :=
          ⟨[], root_mem_ordinaryTree _⟩
        refine ⟨⟨.inr w, ?_⟩, rfl⟩
        change WordAdjacent u.val (c.1.exitWord ++ [])
        rw [List.append_nil]
        exact (ordinary_adj_iff _ ((c.1.rootSide _).mp u.property).1 c.1.legal).mp hv
    · exact (hv : False).elim
    · exact (hv : False).elim
    · have hv' : v ∈ (c.cutForest ω).eternal.vertices := hv.2.1
      rcases hv' with (rfl : v = (0, [])) | ⟨hn, hword⟩
      · let w : c.1.parents := ⟨c.1.exitWord.dropLast, c.exitParent_mem⟩
        have hu := (farComponent_adj_leaf _ _ _ u.val).mp hv.2.2.symm
        exact ⟨⟨.inl w, wordAdjacent_symm ((c.across_cut_iff w u).mpr ⟨rfl, hu⟩)⟩, rfl⟩
      · let w : {w : List ℕ // w ∈ kestenTree (c.continuation ω).1} := ⟨v.2, hword⟩
        have he : (1, w.val) = v := Prod.ext hn.symm rfl
        have hadj : (c.cutForest ω).adjacent (.inr (1, u.val)) (.inr (1, w.val)) := he ▸ hv
        exact ⟨⟨.inr w, (c.cutForest_far_adj ω u w).mp hadj⟩, Subtype.ext (congrArg Sum.inr he)⟩

theorem cutNeighbor_site {ω : SpatialSample starDim} (hh : ω ∈ c.kestenEvent)
    (u : c.RetainedVertices ω)
    (v : {v : c.RetainedVertices ω // WordAdjacent (c.rejoinWord u) (c.rejoinWord v)}) :
    (c.cutForest ω).site (c.cutNeighborEquiv u v).val = position 0 ω.2 (c.rejoinWord v.val) := by
  obtain ⟨v, hv⟩ := v
  rcases u with u | u <;> rcases v with v | v
  · exact c.cutForest_retained_site hh (.inl v)
  · have hw := ((c.across_cut_iff u v).mp hv).2
    change c.arrivalSite = position 0 ω.2 (c.1.exitWord ++ v.val)
    simpa [hw, arrivalSite] using (c.position_rootSide hh _ c.1.legal).symm
  · have hw := ((c.across_cut_iff v u).mp (wordAdjacent_symm hv)).1
    change c.departureSite = position 0 ω.2 v.val
    simpa [hw, departureSite] using
      (c.position_rootSide hh _ ((c.1.rootSide _).mp c.exitParent_mem).1).symm
  · exact c.cutForest_retained_site hh (.inr v)

private theorem nontrivial_of_equiv {A B : Type*} (e : A ≃ B) :
    Nontrivial A ↔ Nontrivial B := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨e u, e v, fun he ↦ h (e.injective he)⟩
  · rintro ⟨u, v, h⟩
    exact ⟨e.symm u, e.symm v, fun he ↦ h (e.symm.injective he)⟩

abbrev WordNeighbor (f : OffspringField) (w : List ℕ) :=
  {v : List ℕ // v ∈ ordinaryTree f ∧ WordAdjacent w v}

private theorem star_iff_childCount (f : OffspringField) {w : List ℕ} (h : w ∈ ordinaryTree f) :
    IsStar (ordinaryTree f : Set (List ℕ)) w ↔ w = [] ∨ 0 < f w := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact Nat.zero_le j |>.trans_lt ((child_mem_ordinaryTree f w j).mp hj).2
  · intro hp
    exact ⟨0, (child_mem_ordinaryTree f w 0).mpr ⟨h, hp⟩⟩

private theorem star_iff_twoNeighbors (f : OffspringField) {w : List ℕ}
    (hw : w ∈ ordinaryTree f) (hne : w ≠ []) :
    IsStar (ordinaryTree f : Set (List ℕ)) w ↔ Nontrivial (WordNeighbor f w) := by
  have h₀ : w.dropLast ∈ ordinaryTree f :=
    Descriptive.Tree.mem_of_append ((List.dropLast_append_getLast hne).symm ▸ hw)
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact (hne h).elim
    · refine ⟨⟨w.dropLast, h₀, Or.inl ⟨hne, rfl⟩⟩,
        ⟨w ++ [j], hj, Or.inr ⟨by simp, List.dropLast_concat ..⟩⟩, ?_⟩
      intro he
      have hl := congrArg (fun v : WordNeighbor f w ↦ v.val.length) he
      simp at hl
  · rintro ⟨v, u, huv⟩
    by_contra hn
    have he (a : WordNeighbor f w) : a.val = w.dropLast := by
      rcases a.property.2 with ⟨_, he⟩ | ⟨hne', he⟩
      · exact he.symm
      · have happ := List.dropLast_append_getLast hne'
        rw [he] at happ
        exact (hn (Or.inr ⟨_, happ.symm ▸ a.property.1⟩)).elim
    exact huv (Subtype.ext ((he v).trans (he u).symm))

def oldNeighborEquiv {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (u : c.RetainedVertices ω) :
    {v : c.RetainedVertices ω // WordAdjacent (c.rejoinWord u) (c.rejoinWord v)} ≃
      WordNeighbor (kestenDegree ω.1) (c.rejoinWord u) := by
  let e := c.vertexCutEquiv h
  refine Equiv.ofBijective (fun v ↦ ⟨(e v.val).val, (e v.val).property, v.property⟩) ⟨?_, ?_⟩
  · intro i j h
    have he : (e i.val).val = (e j.val).val :=
      congrArg (fun v : WordNeighbor (kestenDegree ω.1) (c.rejoinWord u) ↦ v.val) h
    exact Subtype.ext (e.injective (Subtype.ext he))
  · rintro ⟨v, hv, hAdj⟩
    obtain ⟨w, hW⟩ := e.surjective ⟨v, hv⟩
    have he : c.rejoinWord w = v := congrArg Subtype.val hW
    exact ⟨⟨w, he.symm ▸ hAdj⟩, Subtype.ext he⟩

theorem cutForest_isStar_iff {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (v : c.RetainedVertices ω) :
    (c.cutForest ω).isStar (c.retainedVertex v) ↔
      IsStar (kestenTree ω.1 : Set (List ℕ)) (c.rejoinWord v) := by
  cases v with
  | inl v =>
    have hv := ((c.1.rootSide v.val).mp v.property).1
    change (v.val ∈ ordinaryTree c.1.degree ∧ IsStar (ordinaryTree c.1.degree : Set (List ℕ)) v.val) ↔
      IsStar (ordinaryTree (kestenDegree ω.1) : Set (List ℕ)) v.val
    rw [and_iff_right hv, star_iff_childCount _ hv,
      star_iff_childCount _ ((c.1.rootSide_exact h.1 _).mp v.property).1, h.1.2 _ v.property]
  | inr v =>
    let u : c.RetainedVertices ω := .inr v
    let G := c.cutForest ω
    have hmem : (1, v.val) ∈ G.eternal.vertices := Or.inr ⟨rfl, v.property⟩
    have ht : G.isStar (.inr (1, v.val)) ↔
        Nontrivial {w : Vertex // G.adjacent (.inr (1, v.val)) w} := by
      constructor
      · rintro ⟨_, a, ha, b, hb, hab, hva, hvb⟩
        refine ⟨⟨.inr a, hmem, ha, hva⟩, ⟨.inr b, hmem, hb, hvb⟩, ?_⟩
        intro he
        exact hab (Sum.inr.inj (congrArg Subtype.val he))
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
        rcases a with a | a <;> rcases b with b | b
        · exact (ha : False).elim
        · exact (ha : False).elim
        · exact (hb : False).elim
        · exact ⟨hmem, a, ha.2.1, b, hb.2.1,
            fun he ↦ hab (Subtype.ext (congrArg Sum.inr he)), ha.2.2, hb.2.2⟩
    change G.isStar (.inr (1, v.val)) ↔ IsStar (ordinaryTree (kestenDegree ω.1) : Set (List ℕ)) (c.rejoinWord u)
    have hn : c.rejoinWord u ≠ [] := by simpa [u, rejoinWord] using
      (show c.1.exitWord ++ v.val ≠ [] from fun he ↦ c.1.exit_nonempty (List.append_eq_nil_iff.mp he).1)
    have ha : c.rejoinWord u ∈ ordinaryTree (kestenDegree ω.1) := ((c.vertexCutEquiv h) u).property
    rw [ht, star_iff_twoNeighbors _ ha hn]
    exact (nontrivial_of_equiv (c.cutNeighborEquiv u)).symm.trans (nontrivial_of_equiv (c.oldNeighborEquiv h u))

/-- The actual stars of the Kesten tree and of the cut forest have the
same carriers, up to the address change for the far component. -/
def cutForestStarEquiv {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    Star (kestenTree ω.1 : Set (List ℕ)) ≃ {v : Vertex // (c.cutForest ω).isStar v} := by
  let e := c.vertexCutEquiv h
  let u (s : Star (kestenTree ω.1 : Set (List ℕ))) := e.symm ⟨s.val, s.property.1⟩
  have hu (s : Star (kestenTree ω.1 : Set (List ℕ))) : c.rejoinWord (u s) = s.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨s.val, s.property.1⟩)
  let f (s : Star (kestenTree ω.1 : Set (List ℕ))) :
      {v : Vertex // (c.cutForest ω).isStar v} :=
    ⟨c.retainedVertex (u s), (c.cutForest_isStar_iff h (u s)).mpr (hu s ▸ s.property.2)⟩
  have hret : Function.Injective (c.retainedVertex (ω := ω)) := by
    rintro (v | v) (w | w) he
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    · exact (Sum.inl_ne_inr he).elim
    · exact (Sum.inr_ne_inl he).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd (Sum.inr.inj he)))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t he
    have he' : u s = u t := hret (congrArg Subtype.val he)
    exact Subtype.ext ((hu s).symm.trans ((congrArg c.rejoinWord he').trans (hu t)))
  · have hsurj (v : c.RetainedVertices ω) (hv : (c.cutForest ω).isStar (c.retainedVertex v)) :
        ∃ s, f s = ⟨c.retainedVertex v, hv⟩ := by
      let s : Star (kestenTree ω.1 : Set (List ℕ)) :=
        ⟨c.rejoinWord v, (e v).property, (c.cutForest_isStar_iff h v).mp hv⟩
      refine ⟨s, Subtype.ext ?_⟩
      change c.retainedVertex (e.symm (e v)) = c.retainedVertex v
      rw [e.symm_apply_apply]
    rintro ⟨(w | a), hv⟩
    · have hw : w ∈ ordinaryTree c.1.degree := hv.1
      rcases (Set.ext_iff.mp c.tree_vertices w).mp hw with hp | (rfl : w = c.1.exitWord)
      · exact hsurj (.inl ⟨w, hp⟩) hv
      · rcases hv.2 with h0 | ⟨j, hj⟩
        · exact (c.1.exit_nonempty h0).elim
        · have hj' := ((child_mem_ordinaryTree c.1.degree _ _).mp hj).2
          rw [c.1.zero_outside _ c.notMem_parents_exit] at hj'
          omega
    · have ha : a ∈ (c.cutForest ω).eternal.vertices := hv.1
      rcases ha with (rfl : a = (0, [])) | ⟨hn, hw⟩
      · obtain ⟨b, hb, v, hv, hne, hba, hva⟩ := hv.2
        have hl := (c.cutForest_far_leaf ω).2.2.2
        exact (hne ((hl b hb hba).trans (hl v hv hva).symm)).elim
      · have hA : a = (1, a.2) := Prod.ext hn rfl
        have hv' : (c.cutForest ω).isStar (.inr (1, a.2)) := by rw [← hA]; exact hv
        obtain ⟨s, hs⟩ := hsurj (.inr ⟨a.2, hw⟩) hv'
        exact ⟨s, hs.trans (Subtype.ext (congrArg Sum.inr hA.symm))⟩

def wordTerminalRecord (f : OffspringField)
    (t : Terminal (ordinaryTree f : Set (List ℕ))) :
    (s : Star (ordinaryTree f : Set (List ℕ))) × WordNeighbor f s.val :=
  if h : t.val.2 = true then
    ⟨⟨t.val.1, t.property.1.2.1, t.property.2 h⟩,
      ⟨t.val.1.dropLast, t.property.1.2.2, Or.inl ⟨t.property.1.1, rfl⟩⟩⟩
  else
    ⟨⟨t.val.1.dropLast, t.property.1.2.2, t.property.1.parent_isStar⟩,
      ⟨t.val.1, t.property.1.2.1, Or.inr ⟨t.property.1.1, rfl⟩⟩⟩

theorem wordTerminalRecord_carrier (f : OffspringField)
    (t : Terminal (ordinaryTree f : Set (List ℕ))) :
    (wordTerminalRecord f t).1 = t.carrier := by
  unfold wordTerminalRecord Terminal.carrier
  split <;> simp [*]

theorem wordTerminalRecord_toward (f : OffspringField)
    (t : Terminal (ordinaryTree f : Set (List ℕ))) :
    (wordTerminalRecord f t).2.val = if t.val.2 = true then t.val.1.dropLast else t.val.1 := by
  by_cases h : t.val.2 = true
  · have hr : wordTerminalRecord f t = ⟨⟨t.val.1, t.property.1.2.1, t.property.2 h⟩,
        ⟨t.val.1.dropLast, t.property.1.2.2, Or.inl ⟨t.property.1.1, rfl⟩⟩⟩ := dite_eq_left h
    exact (congrArg (fun v : (s : Star (ordinaryTree f : Set (List ℕ))) × WordNeighbor f s.val ↦
      v.2.val) hr).trans (ite_eq_left h).symm
  · have hr : wordTerminalRecord f t = ⟨⟨t.val.1.dropLast, t.property.1.2.2, t.property.1.parent_isStar⟩,
        ⟨t.val.1, t.property.1.2.1, Or.inr ⟨t.property.1.1, rfl⟩⟩⟩ := dite_eq_right h
    exact (congrArg (fun v : (s : Star (ordinaryTree f : Set (List ℕ))) × WordNeighbor f s.val ↦
      v.2.val) hr).trans (ite_eq_right h).symm

def wordTerminalEquiv (f : OffspringField) :
    Terminal (ordinaryTree f : Set (List ℕ)) ≃
      ((s : Star (ordinaryTree f : Set (List ℕ))) × WordNeighbor f s.val) := by
  refine Equiv.ofBijective (wordTerminalRecord f) ⟨?_, ?_⟩
  · intro t s h
    have hcarrier := congrArg (fun v ↦ v.1.val) h
    have htoward := congrArg (fun v ↦ v.2.val) h
    simp only [wordTerminalRecord_carrier, wordTerminalRecord_toward] at hcarrier htoward
    have ht := List.length_pos_iff_ne_nil.mpr t.property.1.1
    have hs := List.length_pos_iff_ne_nil.mpr s.property.1.1
    cases hb : t.val.2 <;> cases hc : s.val.2
    · exact Subtype.ext (Prod.ext (by simpa [hb, hc] using htoward) (hb.trans hc.symm))
    · have h₁ := congrArg List.length (show t.val.1 = s.val.1.dropLast by simpa [hb, hc] using htoward)
      have h₂ := congrArg List.length (show t.val.1.dropLast = s.val.1 by
        simpa [Terminal.carrier, hb, hc] using hcarrier)
      simp only [List.length_dropLast] at h₁ h₂
      omega
    · have h₁ := congrArg List.length (show t.val.1.dropLast = s.val.1 by simpa [hb, hc] using htoward)
      have h₂ := congrArg List.length (show t.val.1 = s.val.1.dropLast by
        simpa [Terminal.carrier, hb, hc] using hcarrier)
      simp only [List.length_dropLast] at h₁ h₂
      omega
    · exact Subtype.ext (Prod.ext (by simpa [Terminal.carrier, hb, hc] using hcarrier) (hb.trans hc.symm))
  · rintro ⟨⟨u, hu, hs⟩, ⟨v, hv, hAdj⟩⟩
    rcases hAdj with ⟨hne, he⟩ | ⟨hne, he⟩
    · subst v
      refine ⟨childTerminal (w := u) ⟨hne, hu, hv⟩ hs, ?_⟩
      simp [wordTerminalRecord, childTerminal]
    · change v.dropLast = u at he
      subst u
      refine ⟨parentTerminal (w := v) ⟨hne, hv, hu⟩, ?_⟩
      simp [wordTerminalRecord, parentTerminal]

def forestTerminalEquiv (G : Forest) :
    ((v : {v : Vertex // G.isStar v}) × {w : Vertex // G.adjacent v.val w}) ≃ G.terminals where
  toFun v := ⟨(v.1.val, v.2.val), v.1.property, v.2.property⟩
  invFun v := ⟨⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩⟩
  left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

def cutStarNeighborEquiv {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (s : Star (kestenTree ω.1 : Set (List ℕ))) :
    WordNeighbor (kestenDegree ω.1) s.val ≃
      {v : Vertex // (c.cutForest ω).adjacent (c.cutForestStarEquiv h s).val v} := by
  let e := c.vertexCutEquiv h
  let u := e.symm ⟨s.val, s.property.1⟩
  have hu : c.rejoinWord u = s.val := congrArg Subtype.val (e.apply_symm_apply ⟨s.val, s.property.1⟩)
  let E : WordNeighbor (kestenDegree ω.1) s.val ≃ WordNeighbor (kestenDegree ω.1) (c.rejoinWord u) :=
    Equiv.cast (congrArg (WordNeighbor (kestenDegree ω.1)) hu.symm)
  exact E.trans ((c.oldNeighborEquiv h u).symm.trans (c.cutNeighborEquiv u))

/-- The terminals before the cut correspond bijectively to the terminals
in the two-tree representation with both leaf edges present. -/
def cutForestTerminalEquiv {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    Terminal (kestenTree ω.1 : Set (List ℕ)) ≃ (c.cutForest ω).terminals :=
  (wordTerminalEquiv (kestenDegree ω.1)).trans
    ((Equiv.sigmaCongr (c.cutForestStarEquiv h) (c.cutStarNeighborEquiv h)).trans
      (forestTerminalEquiv (c.cutForest ω)))

theorem cutForestTerminal_carrier {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (t : Terminal (kestenTree ω.1 : Set (List ℕ))) :
    (c.cutForestTerminalEquiv h t).val.1 = (c.cutForestStarEquiv h t.carrier).val := by
  change (c.cutForestStarEquiv h (wordTerminalRecord (kestenDegree ω.1) t).1).val = _
  exact congrArg (fun v : Star (kestenTree ω.1 : Set (List ℕ)) ↦ (c.cutForestStarEquiv h v).val)
    (wordTerminalRecord_carrier (kestenDegree ω.1) t)

theorem cutForestStar_site {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (s : Star (kestenTree ω.1 : Set (List ℕ))) :
    (c.cutForest ω).site (c.cutForestStarEquiv h s).val = position 0 ω.2 s.val := by
  let e := c.vertexCutEquiv h
  let u := e.symm ⟨s.val, s.property.1⟩
  have hu : c.rejoinWord u = s.val := congrArg Subtype.val (e.apply_symm_apply ⟨s.val, s.property.1⟩)
  change (c.cutForest ω).site (c.retainedVertex u) = _
  rw [c.cutForest_retained_site h u, hu]

private theorem cast_wordNeighbor_val {f : OffspringField} {u v : List ℕ}
    (h : u = v) (w : WordNeighbor f u) :
    (Equiv.cast (congrArg (WordNeighbor f) h) w).val = w.val := by
  subst v
  rfl

private theorem cutStarNeighbor_site {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (s : Star (kestenTree ω.1 : Set (List ℕ))) (v : WordNeighbor (kestenDegree ω.1) s.val) :
    (c.cutForest ω).site (c.cutStarNeighborEquiv h s v).val = position 0 ω.2 v.val := by
  let e := c.vertexCutEquiv h
  let u := e.symm ⟨s.val, s.property.1⟩
  have hu : c.rejoinWord u = s.val := congrArg Subtype.val (e.apply_symm_apply ⟨s.val, s.property.1⟩)
  let E := c.oldNeighborEquiv h u
  let v' := Equiv.cast (congrArg (WordNeighbor (kestenDegree ω.1)) hu.symm) v
  let w := E.symm v'
  have hv : c.rejoinWord w.val = v.val := by
    calc
      _ = v'.val := congrArg (fun t : WordNeighbor (kestenDegree ω.1) (c.rejoinWord u) ↦ t.val)
        (E.apply_symm_apply v')
      _ = _ := cast_wordNeighbor_val hu.symm v
  change (c.cutForest ω).site (c.cutNeighborEquiv u w).val = _
  rw [c.cutNeighbor_site h u w, hv]

/-- Both recorded lattice coordinates are unchanged when a terminal is
viewed in the cut forest. -/
theorem cutForestTerminal_sites {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (t : Terminal (kestenTree ω.1 : Set (List ℕ))) :
    (c.cutForest ω).site (c.cutForestTerminalEquiv h t).val.1 = t.site (position 0 ω.2) ∧
      (c.cutForest ω).site (c.cutForestTerminalEquiv h t).val.2 = t.toward (position 0 ω.2) := by
  constructor
  · rw [c.cutForestTerminal_carrier h t, c.cutForestStar_site h]
    rfl
  · let q := wordTerminalRecord (kestenDegree ω.1) t
    change (c.cutForest ω).site (c.cutStarNeighborEquiv h q.1 q.2).val = _
    refine (c.cutStarNeighbor_site h q.1 q.2).trans ?_
    have hv := congrArg (position 0 ω.2) (wordTerminalRecord_toward (kestenDegree ω.1) t)
    refine hv.trans ?_
    unfold Terminal.toward
    split <;> simp [*]

def cutNameIndex {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    Star (kestenTree ω.1 : Set (List ℕ)) ⊕ Terminal (kestenTree ω.1 : Set (List ℕ)) →
      Vertex ⊕ Incidence :=
  Sum.elim (fun s ↦ .inl (c.cutForestStarEquiv h s).val)
    (fun t ↦ .inr (c.cutForestTerminalEquiv h t).val)

def cutNamePullback {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) (f : ForestNames) :
    TreeNames (kestenTree ω.1 : Set (List ℕ)) :=
  f ∘ c.cutNameIndex h

private theorem cutNameIndex_injective {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    Function.Injective (c.cutNameIndex h) := by
  rintro (s | t) (s' | t') he
  · exact congrArg Sum.inl ((c.cutForestStarEquiv h).injective (Subtype.ext (Sum.inl.inj he)))
  · cases he
  · cases he
  · exact congrArg Sum.inr ((c.cutForestTerminalEquiv h).injective (Subtype.ext (Sum.inr.inj he)))

/-- Independent uniform names transport through the cut bijections
(line 678). -/
theorem cutNamePullback_preserving {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    MeasurePreserving (c.cutNamePullback h) (nameLaw (Vertex ⊕ Incidence))
      (nameLaw (Star (kestenTree ω.1 : Set (List ℕ)) ⊕ Terminal (kestenTree ω.1 : Set (List ℕ)))) := by
  refine ⟨Measurable.of_eval (fun i ↦ measurable_pi_apply (c.cutNameIndex h i)),
    Measure.map_infinitePi_infinitePi_of_inj (c.cutNameIndex_injective h)⟩

private def extendCutNames {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (f : TreeNames (kestenTree ω.1 : Set (List ℕ))) : ForestNames :=
  fun i ↦ if hi : i ∈ Set.range (c.cutNameIndex h) then f (Classical.choose hi) else 0

private theorem measurable_extendCutNames {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    Measurable (c.extendCutNames h) := by
  apply Measurable.of_eval
  intro i
  unfold extendCutNames
  split
  · exact measurable_pi_apply _
  · exact measurable_const

private theorem cutNamePullback_extend {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (f : TreeNames (kestenTree ω.1 : Set (List ℕ))) :
    c.cutNamePullback h (c.extendCutNames h f) = f := by
  funext i
  have hi : c.cutNameIndex h i ∈ Set.range (c.cutNameIndex h) := ⟨i, rfl⟩
  change (if he : c.cutNameIndex h i ∈ Set.range (c.cutNameIndex h) then f (Classical.choose he) else 0) = _
  rw [dite_eq_left hi]
  exact congrArg f (c.cutNameIndex_injective h (Classical.choose_spec hi))

theorem cutForest_namedTerminal {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (t : Terminal (kestenTree ω.1 : Set (List ℕ))) (f : ForestNames) :
    (c.cutForest ω).record f (c.cutForestTerminalEquiv h t).val =
      namedTerminal (position 0 ω.2) (c.cutNamePullback h f) t := by
  have hs := c.cutForestTerminal_sites h t
  change NamedTerminal.mk _ _ _ _ = NamedTerminal.mk _ _ _ _
  rw [NamedTerminal.mk.injEq]
  refine ⟨rfl, ?_, hs.1, hs.2⟩
  exact congrArg (fun v : Vertex ↦ f (.inl v)) (c.cutForestTerminal_carrier h t)

theorem cutForest_observation_geometry {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (f : ForestNames) (M : (c.cutForest ω).Draw)
    (N : BondDraw (kestenTree ω.1) (position 0 ω.2)) :
    let D := (c.cutForest ω).observe f M
    let K := observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) (c.cutNamePullback h f) N
    D.stars = K.stars ∧ D.terminals = K.terminals ∧ D.root = K.root := by
  refine ⟨?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu⟩ := (c.cutForestStarEquiv h).surjective ⟨v, hv⟩
      have he : (c.cutForestStarEquiv h u).val = v := congrArg Subtype.val hu
      refine ⟨u, Prod.ext ?_ ?_⟩
      · exact congrArg (fun v : Vertex ↦ f (.inl v)) he
      · exact (c.cutForestStar_site h u).symm.trans (congrArg (c.cutForest ω).site he)
    · rintro ⟨v, rfl⟩
      refine ⟨(c.cutForestStarEquiv h v).val, (c.cutForestStarEquiv h v).property, Prod.ext rfl ?_⟩
      exact c.cutForestStar_site h v
  · ext t
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, hu⟩ := (c.cutForestTerminalEquiv h).surjective ⟨i, hi⟩
      refine ⟨u, (c.cutForest_namedTerminal h u f).symm.trans ?_⟩
      exact congrArg (fun v : (c.cutForest ω).terminals ↦ (c.cutForest ω).record f v.val) hu
    · rintro ⟨u, rfl⟩
      exact ⟨(c.cutForestTerminalEquiv h u).val, (c.cutForestTerminalEquiv h u).property,
        c.cutForest_namedTerminal h u f⟩
  · have hr : [] ∈ c.1.parents :=
      (c.1.rootSide []).mpr ⟨root_mem_ordinaryTree _, by simpa using c.1.exit_nonempty⟩
    let v : c.RetainedVertices ω := .inl ⟨[], hr⟩
    let e := c.vertexCutEquiv h
    have he : e v = ⟨[], root_mem_ordinaryTree _⟩ := Subtype.ext rfl
    change f (.inl (.inl [])) = f (.inl (c.retainedVertex (e.symm ⟨[], root_mem_ordinaryTree _⟩)))
    rw [← he, e.symm_apply_apply]
    rfl

theorem cutForest_ordinarySide {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (n : ℕ) (hn : c.1.exitWord.length = n + 1) (f : ForestNames) :
    (c.cutForest ω).ordinarySide f = kestenRootSide ω.1 (c.cutNamePullback h f) n := by
  let e := c.vertexCutEquiv h
  have hexit : spine ω.1 (n + 1) = c.1.exitWord := hn ▸ h.1.1
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hr := hw.1
    have hp : w ∈ c.1.parents := by
      apply (c.1.rootSide w).mpr
      refine ⟨hr, ?_⟩
      intro hprefix
      have he := leaf_prefix_eq (c.1.zero_outside _ c.notMem_parents_exit) hr hprefix
      have hh : (c.cutForest ω).isStar (.inl c.1.exitWord) := by rw [← he]; exact hw
      rcases hh.2 with h0 | ⟨j, hj⟩
      · exact c.1.exit_nonempty h0
      · have hj' := ((child_mem_ordinaryTree c.1.degree _ _).mp hj).2
        rw [c.1.zero_outside _ c.notMem_parents_exit] at hj'
        omega
    let v : c.RetainedVertices ω := .inl ⟨w, hp⟩
    let s : Star (kestenTree ω.1 : Set (List ℕ)) :=
      ⟨w, (e v).property, (c.cutForest_isStar_iff h v).mp hw⟩
    refine ⟨s, ?_, ?_⟩
    · change ¬spine ω.1 (n + 1) <+: w
      rw [hexit]
      exact ((c.1.rootSide w).mp hp).2
    · have he : e v = ⟨w, s.property.1⟩ := Subtype.ext rfl
      change f (.inl (c.retainedVertex (e.symm ⟨w, s.property.1⟩))) = f (.inl (.inl w))
      rw [← he, e.symm_apply_apply]
      rfl
  · rintro ⟨s, hs, rfl⟩
    let v := e.symm ⟨s.val, s.property.1⟩
    have hv : c.rejoinWord v = s.val := congrArg Subtype.val (e.apply_symm_apply _)
    change ¬spine ω.1 (n + 1) <+: s.val at hs
    rw [hexit, ← hv] at hs
    change f (.inl (c.retainedVertex v)) ∈ (c.cutForest ω).ordinarySide f
    have hstar := (c.cutForest_isStar_iff h v).mpr (hv ▸ s.property.2)
    cases heV : v with
    | inl w =>
      rw [heV] at hstar
      exact ⟨w.val, hstar, rfl⟩
    | inr w =>
      rw [heV] at hs
      exact (hs (List.prefix_append c.1.exitWord w.val)).elim

end SpatialCutPrefix

namespace Forest

variable (G : Forest)

private def inOrdinary : Vertex → Bool
  | .inl _ => true
  | .inr _ => false

private theorem adjacent_inOrdinary {v w : Vertex} (h : G.adjacent v w) :
    inOrdinary v = inOrdinary w := by
  cases v <;> cases w <;> simp_all [inOrdinary, adjacent]

private theorem adjacent_symm {v w : Vertex} (h : G.adjacent v w) :
    G.adjacent w v := by
  cases v <;> cases w
  · exact h.symm
  · exact h.elim
  · exact h.elim
  · exact ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem carrier_mem_ordinarySide {f : ForestNames} (hf : Function.Injective f)
    {v : Vertex} (hv : G.isStar v) :
    f (.inl v) ∈ G.ordinarySide f ↔ inOrdinary v = true := by
  constructor
  · rintro ⟨w, _, he⟩
    have h := Sum.inl.inj (hf he)
    rw [← h]
    rfl
  · cases v with
    | inl w => exact fun _ ↦ ⟨w, hv, rfl⟩
    | inr a => simp [inOrdinary]

theorem opposite_sites {b : Sym2 (Site starDim)} (p : G.LocalPair b) :
    G.site p.1.val.1 = G.site p.2.val.2 ∧ G.site p.1.val.2 = G.site p.2.val.1 := by
  have hleft : G.site p.1.val.1 = (bondEnds b).1 := p.1.property.2.2
  have hright : G.site p.2.val.1 ≠ (bondEnds b).1 := p.2.property.2.2
  have hb := Sym2.eq_iff.mp (p.1.property.2.1.2.trans p.2.property.2.1.2.symm)
  exact hb.resolve_left fun he ↦ hright (he.1.symm.trans hleft)

private theorem swap_left_mem_right {b : Sym2 (Site starDim)} (p : G.LocalPair b)
    (h : G.isStar p.1.val.2) : p.1.val.swap ∈ G.side b false := by
  have hp : p.1.val ∈ G.terminals := p.1.property.2.1.1
  have hs : G.site p.1.val.2 ≠ (bondEnds b).1 :=
    (G.opposite_sites p).2 ▸ p.2.property.2.2
  exact ⟨p.1.property.1, ⟨⟨h, G.adjacent_symm hp.2⟩,
    Sym2.eq_swap.trans p.1.property.2.1.2⟩, hs⟩

private theorem swap_right_mem_left {b : Sym2 (Site starDim)} (p : G.LocalPair b)
    (h : G.isStar p.2.val.2) : p.2.val.swap ∈ G.side b true := by
  have hp : p.2.val ∈ G.terminals := p.2.property.2.1.1
  have hs : G.site p.2.val.2 = (bondEnds b).1 :=
    (G.opposite_sites p).1 ▸ p.1.property.2.2
  exact ⟨p.2.property.1, ⟨⟨h, G.adjacent_symm hp.2⟩,
    Sym2.eq_swap.trans p.2.property.2.1.2⟩, hs⟩

private theorem crossing_pair_free {b : Sym2 (Site starDim)} {M : Finset (G.LocalPair b)}
    (hm : Shearer.IsMatching M) (hkeep : G.truePairs b ⊆ M) (p : G.LocalPair b) (hp : p ∈ M)
    (hcross : inOrdinary p.1.val.1 ≠ inOrdinary p.2.val.1) :
    ¬G.isStar p.1.val.2 ∧ ¬G.isStar p.2.val.2 := by
  constructor
  · intro h
    let q : G.LocalPair b := (p.1, ⟨p.1.val.swap, G.swap_left_mem_right p h⟩)
    have hq : q ∈ G.truePairs b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have he : p.2.val.1 = p.1.val.2 :=
      congrArg (fun e : G.LocalPair b ↦ e.2.val.1) (hm.1 hp (hkeep hq) rfl)
    exact hcross ((G.adjacent_inOrdinary p.1.property.2.1.1.2).trans (congrArg inOrdinary he.symm))
  · intro h
    let q : G.LocalPair b := (⟨p.2.val.swap, G.swap_right_mem_left p h⟩, p.2)
    have hq : q ∈ G.truePairs b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.swap_swap _⟩
    have he : p.1.val.1 = p.2.val.2 :=
      congrArg (fun e : G.LocalPair b ↦ e.1.val.1) (hm.2 hp (hkeep hq) rfl)
    exact hcross ((congrArg inOrdinary he).trans (G.adjacent_inOrdinary p.2.property.2.1.1.2).symm)

private theorem ordinaryLeaf_of_free {v w : List ℕ} (h : G.adjacent (.inl v) (.inl w))
    (hfree : ¬G.isStar (.inl w)) :
    OrdinaryLeaf G.ordinary w ∧ w.dropLast = v := by
  have hchild : IsTreeEdge (ordinaryTree G.ordinary.1) w ∧ w.dropLast = v := by
    rcases h with h | ⟨h, hpar⟩
    · exact h
    · exact (hfree ⟨hpar ▸ h.2.2, hpar ▸ h.parent_isStar⟩).elim
  refine ⟨⟨hchild.1.1, hchild.1.2.1, ?_⟩, hchild.2⟩
  by_contra hn
  have hc : w ++ [0] ∈ ordinaryTree G.ordinary.1 :=
    (child_mem_ordinaryTree _ _ _).mpr ⟨hchild.1.2.1, Nat.pos_of_ne_zero hn⟩
  exact hfree ⟨hchild.1.2.1, Or.inr ⟨0, hc⟩⟩

private theorem eternalLeaf_of_free {v w : Address} (h : G.adjacent (.inr v) (.inr w))
    (hfree : ¬G.isStar (.inr w)) : EternalLeaf G.eternal w v := by
  refine ⟨h.2.1, h.1, h.2.2.symm, ?_⟩
  intro u hu ha
  by_contra hn
  exact hfree ⟨h.2.1, u, hu, v, h.1, hn, ha, h.2.2.symm⟩

/-- The two directed incidences attach to nonroot ordinary and eternal
leaves pointing toward each other's sites. -/
def FacingLeaves (p q : Incidence) : Prop :=
  ∃ (w : List ℕ) (a v : Address),
    p = (.inl w.dropLast, .inl w) ∧ q = (.inr v, .inr a) ∧
    OrdinaryLeaf G.ordinary w ∧ EternalLeaf G.eternal a v ∧
    G.isStar (.inr v) ∧ G.site p.1 = G.site q.2 ∧ G.site p.2 = G.site q.1

private theorem facingLeaves_of_free {p q : Incidence}
    (hp : p ∈ G.terminals) (hq : q ∈ G.terminals)
    (hOp : inOrdinary p.1 = true) (hOq : inOrdinary q.1 = false)
    (hfp : ¬G.isStar p.2) (hfq : ¬G.isStar q.2)
    (hs : G.site p.1 = G.site q.2 ∧ G.site p.2 = G.site q.1) :
    G.FacingLeaves p q := by
  obtain ⟨p, p'⟩ := p
  obtain ⟨q, q'⟩ := q
  cases p with
  | inr => cases hOp
  | inl v =>
    cases q with
    | inl => cases hOq
    | inr b =>
      cases p' with
      | inr => exact (hp.2 : False).elim
      | inl w =>
        cases q' with
        | inl => exact (hq.2 : False).elim
        | inr a =>
          obtain ⟨hl, he⟩ := G.ordinaryLeaf_of_free hp.2 hfp
          exact ⟨w, a, b, by simp [he], rfl, hl, G.eternalLeaf_of_free hq.2 hfq, hq.1, hs⟩

/-- Every observed crossing is supported on a pair of facing leaves
(lines 681–682). This holds simultaneously for the full randomization. -/
theorem crossing_facingLeaves_ae :
    ∀ᵐ z ∂G.randomization, ∀ e ∈ crossing (G.observe z.1 z.2) (G.ordinarySide z.1),
      ∃ (b : Sym2 (Site starDim)) (p : G.LocalPair b), p ∈ z.2 b ∧
        e = (G.record z.1 p.1.val, G.record z.1 p.2.val) ∧
          (G.FacingLeaves p.1.val p.2.val ∨ G.FacingLeaves p.2.val p.1.val) := by
  filter_upwards [G.randomization_good] with z hz e he
  obtain ⟨b, p, hp, rfl⟩ := he.1
  refine ⟨b, p, hp, rfl, ?_⟩
  have hL := G.carrier_mem_ordinarySide hz.1 p.1.property.2.1.1.1
  have hR := G.carrier_mem_ordinarySide hz.1 p.2.property.2.1.1.1
  have hcross : (inOrdinary p.1.val.1 = true ∧ inOrdinary p.2.val.1 ≠ true) ∨
      (inOrdinary p.2.val.1 = true ∧ inOrdinary p.1.val.1 ≠ true) := by
    simpa only [record, hL, hR] using he.2
  have hneq : inOrdinary p.1.val.1 ≠ inOrdinary p.2.val.1 := by
    intro h
    rcases hcross with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · exact hr (h.symm.trans hl)
    · exact hl (h.trans hr)
  obtain ⟨hfreeL, hfreeR⟩ := G.crossing_pair_free (hz.2 b).1 (hz.2 b).2 p hp hneq
  have hs := G.opposite_sites p
  rcases hcross with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact Or.inl (G.facingLeaves_of_free p.1.property.2.1.1 p.2.property.2.1.1 hl
      (Bool.eq_false_iff.mpr hr) hfreeL hfreeR hs)
  · exact Or.inr (G.facingLeaves_of_free p.2.property.2.1.1 p.1.property.2.1.1 hr
      (Bool.eq_false_iff.mpr hl) hfreeR hfreeL ⟨hs.2.symm, hs.1.symm⟩)

private theorem facingLeaves_components {p q : Incidence} (h : G.FacingLeaves p q) :
    inOrdinary p.1 = true ∧ inOrdinary q.1 = false := by
  obtain ⟨_, _, _, rfl, rfl, _⟩ := h
  exact ⟨rfl, rfl⟩

private theorem facingLeaves_free {p q : Incidence} (h : G.FacingLeaves p q) :
    ¬G.isStar p.2 ∧ ¬G.isStar q.2 := by
  obtain ⟨w, a, v, rfl, rfl, hw, ha, _⟩ := h
  constructor
  · rintro ⟨_, rfl | ⟨j, hj⟩⟩
    · exact hw.1 rfl
    · have hj' := (child_mem_ordinaryTree _ _ _).mp hj
      have hj'' : j < G.ordinary.1 w := hj'.2
      rw [hw.2.2] at hj''
      omega
  · rintro ⟨_, u, hu, z, hz, hne, h₁, h₂⟩
    exact hne ((ha.2.2.2 u hu h₁).trans (ha.2.2.2 z hz h₂).symm)

private theorem facingLeaves_terminals {p q : Incidence} (h : G.FacingLeaves p q) :
    p ∈ G.terminals ∧ q ∈ G.terminals := by
  obtain ⟨w, a, v, rfl, rfl, hw, ha, hs, _⟩ := h
  have hpar : w.dropLast ∈ ordinaryTree G.ordinary.1 := by
    have happ := List.dropLast_append_getLast hw.1
    exact Descriptive.Tree.mem_of_append (happ.symm ▸ hw.2.1)
  have he : IsTreeEdge (ordinaryTree G.ordinary.1) w := ⟨hw.1, hw.2.1, hpar⟩
  exact ⟨⟨⟨hpar, he.parent_isStar⟩, Or.inl ⟨he, rfl⟩⟩, ⟨hs, ha.2.1, ha.1, ha.2.2.1.symm⟩⟩

/-- Reconnect the two exposed terminals by pointing each at the other's
carrier. The two removed leaves have no terminals of their own. -/
def rejoinIncidence (p q i : Incidence) : Incidence :=
  if i = p then (p.1, q.1) else if i = q then (q.1, p.1) else i

private theorem rejoinIncidence_cases {p q : Incidence} (hpq : p ≠ q) (i : Incidence) :
    (i = p ∧ rejoinIncidence p q i = (p.1, q.1)) ∨
      (i = q ∧ rejoinIncidence p q i = (q.1, p.1)) ∨
      (i ≠ p ∧ i ≠ q ∧ rejoinIncidence p q i = i) := by
  by_cases hp : i = p
  · exact Or.inl ⟨hp, ite_eq_left hp⟩
  · by_cases hq : i = q
    · exact Or.inr (Or.inl ⟨hq, by simp [rejoinIncidence, hq, hpq.symm]⟩)
    · exact Or.inr (Or.inr ⟨hp, hq, by simp [rejoinIncidence, hp, hq]⟩)

theorem rejoinIncidence_injOn {p q : Incidence} (h : G.FacingLeaves p q) :
    Set.InjOn (rejoinIncidence p q) G.terminals := by
  obtain ⟨hp, hq⟩ := G.facingLeaves_components h
  have hneq : p.1 ≠ q.1 := by
    intro he
    simpa [hp, hq] using congrArg inOrdinary he
  have hpq : p ≠ q := fun he ↦ hneq (congrArg Prod.fst he)
  have hleft : (p.1, q.1) ∉ G.terminals := by
    intro he
    have hh := G.adjacent_inOrdinary he.2
    exact Bool.noConfusion (hp.symm.trans (hh.trans hq))
  have hright : (q.1, p.1) ∉ G.terminals := by
    intro he
    have hh := G.adjacent_inOrdinary he.2
    exact Bool.noConfusion (hp.symm.trans (hh.symm.trans hq))
  intro i hi j hj he
  rcases rejoinIncidence_cases hpq i with ⟨hip, hi'⟩ | ⟨hiq, hi'⟩ | ⟨_, _, hi'⟩ <;>
    rcases rejoinIncidence_cases hpq j with ⟨hjp, hj'⟩ | ⟨hjq, hj'⟩ | ⟨_, _, hj'⟩ <;>
    rw [hi', hj'] at he
  · exact hip.trans hjp.symm
  · exact (hneq (Prod.mk.inj he).1).elim
  · exact (hleft (he.symm ▸ hj)).elim
  · exact (hneq (Prod.mk.inj he).1.symm).elim
  · exact hiq.trans hjq.symm
  · exact (hright (he.symm ▸ hj)).elim
  · exact (hleft (he ▸ hi)).elim
  · exact (hright (he ▸ hi)).elim
  · exact he

/-- The inverse surgery gives a bijection on directed incidences.
Its image is the terminal set obtained by deleting the leaf edges and
inserting the edge between their carriers. -/
def rejoinedTerminals {p q : Incidence} (h : G.FacingLeaves p q) :
    G.terminals ≃ (rejoinIncidence p q '' G.terminals : Set Incidence) := by
  refine Equiv.ofBijective (fun i ↦ ⟨rejoinIncidence p q i.val, ⟨i.val, i.property, rfl⟩⟩) ⟨?_, ?_⟩
  · intro i j he
    exact Subtype.ext (G.rejoinIncidence_injOn h i.property j.property (congrArg Subtype.val he))
  · rintro ⟨_, i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

theorem rejoinedTerminals_record {p q : Incidence} (h : G.FacingLeaves p q)
    (i : G.terminals) :
    (G.rejoinedTerminals h i).val.1 = i.val.1 ∧
      G.site (G.rejoinedTerminals h i).val.2 = G.site i.val.2 := by
  obtain ⟨_, _, _, _, _, _, _, _, hp, hq⟩ := h
  change (rejoinIncidence p q i.val).1 = i.val.1 ∧
    G.site (rejoinIncidence p q i.val).2 = G.site i.val.2
  unfold rejoinIncidence
  split
  · rename_i he
    rw [he]
    exact ⟨rfl, hq.symm⟩
  · split
    · rename_i he
      rw [he]
      exact ⟨rfl, hp⟩
    · exact ⟨rfl, rfl⟩

/-- On the rejoined incidences the reversal relation is the old true
matching with exactly the marked pair adjoined. -/
theorem rejoinedTerminals_truePair {p q : Incidence} (h : G.FacingLeaves p q)
    (i j : G.terminals) :
    (G.rejoinedTerminals h i).val.swap = (G.rejoinedTerminals h j).val ↔
      i.val.swap = j.val ∨ (i.val = p ∧ j.val = q) ∨ (i.val = q ∧ j.val = p) := by
  obtain ⟨hp, hq⟩ := G.facingLeaves_components h
  obtain ⟨hfp, hfq⟩ := G.facingLeaves_free h
  have hne : p.1 ≠ q.1 := by
    intro he
    simpa [hp, hq] using congrArg inOrdinary he
  have hpq : p ≠ q := fun he ↦ hne (congrArg Prod.fst he)
  have rawp (t : G.terminals) : p.swap ≠ t.val := by
    intro he
    have hh : p.2 = t.val.1 := congrArg Prod.fst he
    apply hfp
    rw [hh]
    exact t.property.1
  have rawq (t : G.terminals) : q.swap ≠ t.val := by
    intro he
    have hh : q.2 = t.val.1 := congrArg Prod.fst he
    apply hfq
    rw [hh]
    exact t.property.1
  have rawp' (t : G.terminals) : t.val.swap ≠ p :=
    fun h ↦ rawp t (by simpa using (congrArg Prod.swap h).symm)
  have rawq' (t : G.terminals) : t.val.swap ≠ q :=
    fun h ↦ rawq t (by simpa using (congrArg Prod.swap h).symm)
  have neLeft (t : G.terminals) : (q.1, p.1) ≠ t.val := by
    intro he
    have hh := G.adjacent_inOrdinary t.property.2
    change (q.1, p.1) = t.val at he
    rw [← he] at hh
    exact Bool.noConfusion (hp.symm.trans (hh.symm.trans hq))
  have neRight (t : G.terminals) : (p.1, q.1) ≠ t.val := by
    intro he
    have hh := G.adjacent_inOrdinary t.property.2
    change (p.1, q.1) = t.val at he
    rw [← he] at hh
    exact Bool.noConfusion (hp.symm.trans (hh.trans hq))
  have neLeft' (t : G.terminals) : t.val.swap ≠ (p.1, q.1) :=
    fun he ↦ neLeft t (by simpa using (congrArg Prod.swap he).symm)
  have neRight' (t : G.terminals) : t.val.swap ≠ (q.1, p.1) :=
    fun he ↦ neRight t (by simpa using (congrArg Prod.swap he).symm)
  change (rejoinIncidence p q i.val).swap = rejoinIncidence p q j.val ↔ _
  rcases rejoinIncidence_cases hpq i.val with ⟨hip, hi'⟩ | ⟨hiq, hi'⟩ | ⟨hip, hiq, hi'⟩ <;>
    rcases rejoinIncidence_cases hpq j.val with ⟨hjp, hj'⟩ | ⟨hjq, hj'⟩ | ⟨hjp, hjq, hj'⟩ <;>
    rw [hi', hj']
  · change (q.1, p.1) = (p.1, q.1) ↔ _
    have hhold : ¬i.val.swap = j.val := by rw [hip]; exact rawp j
    rw [iff_false_intro (fun he ↦ hne (Prod.mk.inj he).1.symm)]
    refine ⟨False.elim, ?_⟩
    rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
    · exact hhold h
    · exact hpq (hjp.symm.trans h)
    · exact hpq (hip.symm.trans h)
  · exact iff_of_true rfl (Or.inr (Or.inl ⟨hip, hjq⟩))
  · change (q.1, p.1) = j.val ↔ _
    have hhold : ¬i.val.swap = j.val := by rw [hip]; exact rawp j
    simp only [neLeft j, hhold, hjq, hjp, and_false, or_false]
  · exact iff_of_true rfl (Or.inr (Or.inr ⟨hiq, hjp⟩))
  · change (p.1, q.1) = (q.1, p.1) ↔ _
    have hhold : ¬i.val.swap = j.val := by rw [hiq]; exact rawq j
    rw [iff_false_intro (fun he ↦ hne (Prod.mk.inj he).1)]
    refine ⟨False.elim, ?_⟩
    rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
    · exact hhold h
    · exact hpq (h.symm.trans hiq)
    · exact hpq (h.symm.trans hjq)
  · change (p.1, q.1) = j.val ↔ _
    have hhold : ¬i.val.swap = j.val := by rw [hiq]; exact rawq j
    simp only [neRight j, hhold, hjq, hjp, and_false, or_false]
  · have hhold : ¬i.val.swap = j.val := by rw [hjp]; exact rawp' i
    simp only [neLeft' i, hhold, hip, hiq, false_and, or_false]
  · have hhold : ¬i.val.swap = j.val := by rw [hjq]; exact rawq' i
    simp only [neRight' i, hhold, hip, hiq, false_and, or_false]
  · simp only [hip, hiq, false_and, or_false]

/-- Bond orientation retained in the observed pair, with the two possible
orders of the ordinary and eternal terminals. -/
abbrev FacingPair := {p : (b : Sym2 (Site starDim)) × G.LocalPair b //
  G.FacingLeaves p.2.1.val p.2.2.val ∨ G.FacingLeaves p.2.2.val p.2.1.val}

private theorem facingPair_free (p : G.FacingPair) :
    ¬G.isStar p.val.2.1.val.2 ∧ ¬G.isStar p.val.2.2.val.2 := by
  rcases p.property with h | h
  · exact G.facingLeaves_free h
  · exact (G.facingLeaves_free h).symm

theorem facingPair_new_matching (p : G.FacingPair) :
    p.val.2 ∉ G.truePairs p.val.1 ∧
      Shearer.IsMatching (insert p.val.2 (G.truePairs p.val.1)) := by
  let e := p.val.2
  let b := p.val.1
  have notLeft (s : G.LocalPair b) (hs : s ∈ G.truePairs b) : e.1 ≠ s.1 := by
    intro he
    have h := (Finset.mem_filter.mp hs).2
    have hsite : e.1.val.2 = s.2.val.1 :=
      (congrArg (fun t : G.side b true ↦ t.val.2) he).trans (congrArg Prod.fst h)
    exact (G.facingPair_free p).1 (hsite ▸ s.2.property.2.1.1.1)
  have notRight (s : G.LocalPair b) (hs : s ∈ G.truePairs b) : e.2 ≠ s.2 := by
    intro he
    have h := (Finset.mem_filter.mp hs).2
    have hsite : s.1.val.1 = e.2.val.2 :=
      (congrArg Prod.snd h).trans (congrArg (fun t : G.side b false ↦ t.val.2) he).symm
    exact (G.facingPair_free p).2 (hsite ▸ s.1.property.2.1.1.1)
  refine ⟨fun h ↦ notLeft e h rfl, ?_, ?_⟩
  · intro s hs q hq h
    rcases Finset.mem_insert.mp hs with rfl | hs <;> rcases Finset.mem_insert.mp hq with rfl | hq
    · rfl
    · exact (notLeft q hq h).elim
    · exact (notLeft s hs h.symm).elim
    · exact (G.truePairs_matching b).1 hs hq h
  · intro s hs q hq h
    rcases Finset.mem_insert.mp hs with rfl | hs <;> rcases Finset.mem_insert.mp hq with rfl | hq
    · rfl
    · exact (notRight q hq h).elim
    · exact (notRight s hs h.symm).elim
    · exact (G.truePairs_matching b).2 hs hq h

private theorem record_injective {f : ForestNames} (hf : Function.Injective f) :
    Function.Injective (G.record f) := fun _ _ h ↦ Sum.inr.inj (hf (congrArg NamedTerminal.name h))

private theorem record_bond {b : Sym2 (Site starDim)} {p : Incidence}
    (hp : p ∈ G.terminalFiber b) (f : ForestNames) :
    (G.record f p).bond = b := hp.2

private def sideEquiv (b : Sym2 (Site starDim)) (hb : (G.terminalFiber b).Finite) :
    (G.side b true ⊕ G.side b false) ≃ G.terminalFiber b where
  toFun := Sum.elim (fun p ↦ ⟨p.val, p.property.2.1⟩) (fun p ↦ ⟨p.val, p.property.2.1⟩)
  invFun p := if h : G.site p.val.1 = (bondEnds b).1
    then .inl ⟨p.val, hb, p.property, h⟩ else .inr ⟨p.val, hb, p.property, h⟩
  left_inv p := by
    cases p with
    | inl p => exact dite_eq_left p.property.2.2
    | inr p => exact dite_eq_right p.property.2.2
  right_inv p := by
    dsimp only
    split <;> rfl

theorem conductance_of_pair {f : ForestNames} (hf : Function.Injective f) (M : G.Draw)
    (b : Sym2 (Site starDim)) (e : G.LocalPair b) :
    ((G.observe f M).conductance (G.record f e.1.val, G.record f e.2.val) : ℝ≥0∞) =
      4 * (Shearer.terminalCount (G.side b true) (G.side b false) : ℝ≥0∞) := by
  have hb : (G.terminalFiber b).Finite := e.1.property.1
  have hset : (G.observe f M).terminalsOn b = G.record f '' G.terminalFiber b := by
    ext t
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, ht⟩
      exact ⟨q, ⟨hq, ht⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.1, rfl⟩, G.record_bond hq f⟩
  let : Fintype (G.terminalFiber b) := hb.fintype
  have hcount : (G.terminalFiber b).ncard =
      Shearer.terminalCount (G.side b true) (G.side b false) := by
    rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr (G.sideEquiv b hb), Fintype.card_sum]
  simp only [Observations.conductance, G.record_bond e.1.property.2.1 f, hset,
    (G.record_injective hf).injOn.ncard_image, hcount, Nat.cast_mul, Nat.cast_ofNat]

def markedPair (p : G.FacingPair) (f : ForestNames) : NamedEdge starDim :=
  (G.record f p.val.2.1.val, G.record f p.val.2.2.val)

private theorem markedPair_injective {f : ForestNames} (hf : Function.Injective f) :
    Function.Injective (fun p : G.FacingPair ↦ G.markedPair p f) := by
  rintro ⟨⟨b, p⟩, hp⟩ ⟨⟨b', p'⟩, hp'⟩ h
  have hb := congrArg (fun e : NamedEdge starDim ↦ e.1.bond) h
  change (G.record f p.1.val).bond = (G.record f p'.1.val).bond at hb
  rw [G.record_bond p.1.property.2.1 f, G.record_bond p'.1.property.2.1 f] at hb
  subst b'
  have he : p = p' := Prod.ext
    (Subtype.ext (G.record_injective hf (congrArg Prod.fst h)))
    (Subtype.ext (G.record_injective hf (congrArg Prod.snd h)))
  subst p'
  rfl

private theorem markedPair_mem_crossing {f : ForestNames} (hf : Function.Injective f)
    (M : G.Draw) (p : G.FacingPair) (hp : p.val.2 ∈ M p.val.1) :
    G.markedPair p f ∈ crossing (G.observe f M) (G.ordinarySide f) := by
  refine ⟨⟨p.val.1, p.val.2, hp, rfl⟩, ?_⟩
  have hL := G.carrier_mem_ordinarySide hf p.val.2.1.property.2.1.1.1
  have hR := G.carrier_mem_ordinarySide hf p.val.2.2.property.2.1.1.1
  change (f (.inl p.val.2.1.val.1) ∈ _ ∧ f (.inl p.val.2.2.val.1) ∉ _) ∨
    (f (.inl p.val.2.2.val.1) ∈ _ ∧ f (.inl p.val.2.1.val.1) ∉ _)
  rw [hL, hR]
  rcases p.property with h | h
  · obtain ⟨hL, hR⟩ := G.facingLeaves_components h
    exact Or.inl ⟨hL, by simp [hR]⟩
  · obtain ⟨hR, hL⟩ := G.facingLeaves_components h
    exact Or.inr ⟨hR, by simp [hL]⟩

section Listing

local instance cuttingNamedTerminalSpace : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap (fun t ↦ (t.name, t.carrier, t.site, t.toward)) inferInstance

def toSlots {I α : Type*} [Encodable I] (P : I → Prop) (f : I → α) : Slots α :=
  fun n ↦ match Encodable.decode (α := I) n with
    | none => .inl ()
    | some i => if P i then .inr (f i) else .inl ()

private theorem listed_toSlots {I α : Type*} [Encodable I] (P : I → Prop) (f : I → α) (a : α) :
    (∃ n, toSlots P f n = .inr a) ↔ ∃ i, P i ∧ a = f i := by
  constructor
  · rintro ⟨n, h⟩
    unfold toSlots at h
    split at h
    · cases h
    · rename_i i _
      by_cases hp : P i
      · exact ⟨i, hp, (Sum.inr.inj (by simpa only [ite_eq_left hp] using h)).symm⟩
      · simp [hp] at h
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Encodable.encode i, by simp [toSlots, hi]⟩

private theorem measurable_toSlots {I α X : Type*} [Encodable I] [MeasurableSpace α] [MeasurableSpace X]
    {P : X → I → Prop} {f : X → I → α}
    (hP : ∀ i, MeasurableSet {x | P x i}) (hf : ∀ i, Measurable (fun x ↦ f x i)) :
    Measurable (fun x ↦ toSlots (P x) (f x)) := by
  apply Measurable.of_eval
  intro n
  unfold toSlots
  split
  · exact measurable_const
  · rename_i i _
    exact (measurable_inr.comp (hf i)).ite (hP i) measurable_const

private theorem measurable_record (p : Incidence) :
    Measurable (fun f : ForestNames ↦ G.record f p) := by
  have hf (i : Vertex ⊕ Incidence) : Measurable (fun f : ForestNames ↦ f i) :=
    measurable_pi_apply i
  exact measurable_comap_iff.mpr ((hf (.inr p)).prodMk
    ((hf (.inl p.1)).prodMk (measurable_const.prodMk measurable_const)))

private theorem measurable_markedPair (p : G.FacingPair) :
    Measurable (G.markedPair p) :=
  (G.measurable_record _).prodMk (G.measurable_record _)

/-- At a fixed forest the observations have a measurable listing in
the variables for names and bond completions. -/
theorem measurable_facingPair_test (p : G.FacingPair) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    Measurable (fun z : ForestNames × G.Draw ↦
      Φ ⟨G.observe z.1 z.2, G.ordinarySide z.1, G.markedPair p z.1⟩) := by
  let B := (b : Sym2 (Site starDim)) × G.LocalPair b
  let : Encodable B := Encodable.ofCountable B
  let : Encodable Vertex := Encodable.ofCountable Vertex
  let : Encodable Incidence := Encodable.ofCountable Incidence
  let code (z : ForestNames × G.Draw) : TestCode :=
    (toSlots G.isStar (fun v ↦ (z.1 (.inl v), G.site v)),
      toSlots (· ∈ G.terminals) (G.record z.1), z.1 (.inl (.inl [])),
      toSlots (fun v : B ↦ v.2 ∈ z.2 v.1) (fun v ↦ (G.record z.1 v.2.1.val, G.record z.1 v.2.2.val)),
      toSlots (fun w : List ℕ ↦ G.isStar (.inl w)) (fun w ↦ z.1 (.inl (.inl w))),
      G.markedPair p z.1)
  have hm : Measurable code := by
    have hname (i : Vertex ⊕ Incidence) : Measurable (fun z : ForestNames × G.Draw ↦ z.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hstar : Measurable (fun z : ForestNames × G.Draw ↦
        toSlots G.isStar (fun v ↦ (z.1 (.inl v), G.site v))) :=
      measurable_toSlots (fun v ↦ MeasurableSet.const (G.isStar v)) (fun v ↦
        (hname (.inl v)).prodMk measurable_const)
    have hterminal : Measurable (fun z : ForestNames × G.Draw ↦
        toSlots (· ∈ G.terminals) (G.record z.1)) :=
      measurable_toSlots (fun v ↦ MeasurableSet.const (v ∈ G.terminals)) (fun v ↦
        (G.measurable_record v).comp measurable_fst)
    have hdraw : Measurable (fun z : ForestNames × G.Draw ↦
        toSlots (fun v : B ↦ v.2 ∈ z.2 v.1)
          (fun v ↦ (G.record z.1 v.2.1.val, G.record z.1 v.2.2.val))) := by
      apply measurable_toSlots
      · intro v
        have hv : Measurable (fun z : ForestNames × G.Draw ↦ z.2 v.1) :=
          (measurable_pi_apply v.1).comp measurable_snd
        exact hv (measurableSet_mem_finset v.2)
      · intro v
        exact ((G.measurable_record v.2.1.val).comp measurable_fst).prodMk
          ((G.measurable_record v.2.2.val).comp measurable_fst)
    have hside : Measurable (fun z : ForestNames × G.Draw ↦
        toSlots (fun w : List ℕ ↦ G.isStar (.inl w)) (fun w ↦ z.1 (.inl (.inl w)))) :=
      measurable_toSlots (fun w ↦ MeasurableSet.const (G.isStar (.inl w))) (fun w ↦ hname _)
    exact hstar.prodMk (hterminal.prodMk ((hname (.inl (.inl []))).prodMk
      (hdraw.prodMk (hside.prodMk ((G.measurable_markedPair p).comp measurable_fst)))))
  have he (z : ForestNames × G.Draw) :
      decodeTest (code z) = ⟨G.observe z.1 z.2, G.ordinarySide z.1, G.markedPair p z.1⟩ := by
    change TestInput.mk (Observations.mk _ _ _ _) _ _ =
      TestInput.mk (Observations.mk _ _ _ _) _ _
    rw [TestInput.mk.injEq, Observations.mk.injEq]
    refine ⟨⟨?_, ?_, rfl, ?_⟩, ?_, rfl⟩
    · ext u
      exact (listed_toSlots _ _ u).trans (by simp only [Set.mem_image, Set.mem_ofPred_eq, eq_comm])
    · ext u
      exact (listed_toSlots _ _ u).trans (by simp only [Set.mem_image, eq_comm])
    · ext u
      refine (listed_toSlots _ _ u).trans ?_
      constructor
      · rintro ⟨⟨b, q⟩, hq, heq⟩
        exact ⟨b, q, hq, heq⟩
      · rintro ⟨b, q, hq, heq⟩
        exact ⟨⟨b, q⟩, hq, heq⟩
    · ext u
      exact (listed_toSlots _ _ u).trans (by
        simp only [ordinarySide, Set.mem_image, Set.mem_ofPred_eq, eq_comm])
  change Measurable (Φ ∘ decodeTest) at hΦ
  simpa only [Function.comp_def, he] using hΦ.comp hm

end Listing

/-- The reconnected forest experiment. The intact completion law conditions
on the marked pair in addition to the original true matching. -/
def reconnectedRandomization (p : G.FacingPair) : Measure (ForestNames × G.Draw) :=
  (nameLaw (Vertex ⊕ Incidence)).prod
    (Shearer.independentCompletions
      (Function.update G.truePairs p.val.1 (insert p.val.2 (G.truePairs p.val.1))))

theorem reconnectedRandomization_density (p : G.FacingPair) :
    G.reconnectedRandomization p =
      (4 * (Shearer.terminalCount (G.side p.val.1 true) (G.side p.val.1 false) : ℝ≥0∞)) •
        G.randomization.restrict {z | p.val.2 ∈ z.2 p.val.1} := by
  have h := G.facingPair_new_matching p
  let : IsProbabilityMeasure (Shearer.independentCompletions G.truePairs) :=
    Shearer.independentCompletions_probability _ G.truePairs_matching
  unfold reconnectedRandomization randomization completionLaw
  rw [independentCompletions_insert_pair _ G.truePairs_matching _ _ h.1 h.2, Measure.prod_smul_right]
  rw [show {z : ForestNames × G.Draw | p.val.2 ∈ z.2 p.val.1} =
      Set.univ ×ˢ {M | p.val.2 ∈ M p.val.1} by ext z; simp,
    ← Measure.prod_restrict, Measure.restrict_univ]

private theorem measurableSet_facingPair_draw (p : G.FacingPair) :
    MeasurableSet {z : ForestNames × G.Draw | p.val.2 ∈ z.2 p.val.1} := by
  have h : Measurable (fun z : ForestNames × G.Draw ↦ z.2 p.val.1) :=
    (measurable_pi_apply p.val.1).comp measurable_snd
  exact h (measurableSet_mem_finset p.val.2)

def reconnectedScore (Φ : TestInput → ℝ≥0∞) (p : G.FacingPair) : ℝ≥0∞ :=
  ∫⁻ z : ForestNames × G.Draw,
    Φ ⟨G.observe z.1 z.2, G.ordinarySide z.1, G.markedPair p z.1⟩ ∂G.reconnectedRandomization p

private theorem lintegral_markedPair (Φ : TestInput → ℝ≥0∞) (p : G.FacingPair) :
    (∫⁻ z : ForestNames × G.Draw, if p.val.2 ∈ z.2 p.val.1 then
      ((G.observe z.1 z.2).conductance (G.markedPair p z.1) : ℝ≥0∞) *
        Φ ⟨G.observe z.1 z.2, G.ordinarySide z.1, G.markedPair p z.1⟩
      else 0 ∂G.randomization) = G.reconnectedScore Φ p := by
  let c : ℝ≥0∞ := 4 * (Shearer.terminalCount (G.side p.val.1 true) (G.side p.val.1 false) : ℝ≥0∞)
  let F (z : ForestNames × G.Draw) :=
    Φ ⟨G.observe z.1 z.2, G.ordinarySide z.1, G.markedPair p z.1⟩
  let E : Set (ForestNames × G.Draw) := {z | p.val.2 ∈ z.2 p.val.1}
  have hE : MeasurableSet E := G.measurableSet_facingPair_draw p
  rw [reconnectedScore, G.reconnectedRandomization_density p, lintegral_smul_measure, smul_eq_mul]
  change _ = c * ∫⁻ z in E, F z ∂G.randomization
  rw [← lintegral_indicator hE, ← lintegral_const_mul' c _ (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.natCast_ne_top _))]
  apply lintegral_congr_ae
  filter_upwards [G.randomization_good] with z hz
  by_cases h : p.val.2 ∈ z.2 p.val.1
  · have hc : ((G.observe z.1 z.2).conductance (G.markedPair p z.1) : ℝ≥0∞) = c :=
      G.conductance_of_pair hz.1 z.2 p.val.1 p.val.2
    rw [ite_eq_left h, hc, Set.indicator_of_mem (show z ∈ E from h)]
  · simp [h, E]

/-- The crossing-weighted forest integral is a sum over pairs of facing
leaves, each evaluated under the completion with its pair adjoined
(lines 677–682). -/
theorem forestValue_eq_reconnected (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    forestValue Φ G.ordinary G.eternal = ∑' p : G.FacingPair, G.reconnectedScore Φ p := by
  let g (p : G.FacingPair) (z : ForestNames × G.Draw) :=
    ((G.observe z.1 z.2).conductance (G.markedPair p z.1) : ℝ≥0∞) *
      Φ ⟨G.observe z.1 z.2, G.ordinarySide z.1, G.markedPair p z.1⟩
  let E (p : G.FacingPair) : Set (ForestNames × G.Draw) := {z | p.val.2 ∈ z.2 p.val.1}
  have hg (p : G.FacingPair) : AEMeasurable ((E p).indicator (g p)) G.randomization := by
    let c : ℝ≥0∞ := 4 * (Shearer.terminalCount (G.side p.val.1 true) (G.side p.val.1 false) : ℝ≥0∞)
    let F (z : ForestNames × G.Draw) := Φ ⟨G.observe z.1 z.2, G.ordinarySide z.1, G.markedPair p z.1⟩
    refine (((measurable_const : Measurable (fun _ : ForestNames × G.Draw ↦ c)).mul
      (G.measurable_facingPair_test p hΦ)).indicator
      (G.measurableSet_facingPair_draw p)).aemeasurable.congr ?_
    filter_upwards [G.randomization_good] with z hz
    have hc : ((G.observe z.1 z.2).conductance (G.markedPair p z.1) : ℝ≥0∞) = c :=
      G.conductance_of_pair hz.1 z.2 p.val.1 p.val.2
    change ((E p).indicator (fun z ↦ c * F z) z) = ((E p).indicator (g p) z)
    simp only [g, hc, F, Set.indicator_apply]
  let D (z : ForestNames × G.Draw) := G.observe z.1 z.2
  let A (z : ForestNames × G.Draw) := G.ordinarySide z.1
  change (∫⁻ z, ∑' e : crossing (D z) (A z), ((D z).conductance e.val : ℝ≥0∞) *
    Φ ⟨D z, A z, e.val⟩ ∂G.randomization) = _
  calc
    _ = ∫⁻ z, ∑' p : G.FacingPair, (E p).indicator (g p) z ∂G.randomization := by
      apply lintegral_congr_ae
      filter_upwards [G.randomization_good, G.crossing_facingLeaves_ae] with z hz hfaces
      let Q : Set G.FacingPair := {p | p.val.2 ∈ z.2 p.val.1}
      let tag (p : Q) : crossing (D z) (A z) :=
        ⟨G.markedPair p.val z.1, G.markedPair_mem_crossing hz.1 z.2 p.val p.property⟩
      have hb : Function.Bijective tag := by
        refine ⟨fun p q h ↦ Subtype.ext (G.markedPair_injective hz.1 (congrArg Subtype.val h)), ?_⟩
        intro e
        obtain ⟨b, p, hp, he, hf⟩ := hfaces e.val e.property
        exact ⟨⟨⟨⟨b, p⟩, hf⟩, hp⟩, Subtype.ext he.symm⟩
      rw [← (Equiv.ofBijective tag hb).tsum_eq]
      exact tsum_subtype Q (fun p ↦ g p z)
    _ = _ := by
      rw [lintegral_tsum hg]
      apply tsum_congr
      intro p
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq, E, g] using G.lintegral_markedPair Φ p

/-- The marked leaf addresses of a candidate, regardless of its orientation
along the spatial bond. -/
def marksLeaves (p : G.FacingPair) (w : List ℕ) (a : Address) : Prop :=
  (p.val.2.1.val.2 = .inl w ∧ p.val.2.2.val.2 = .inr a) ∨
    (p.val.2.2.val.2 = .inl w ∧ p.val.2.1.val.2 = .inr a)

/-- The reconnected observation test at a prescribed pair of leaf addresses. -/
def leafScore (Φ : TestInput → ℝ≥0∞) (w : List ℕ) (a : Address) : ℝ≥0∞ :=
  ∑' p : G.FacingPair, if G.marksLeaves p w a then G.reconnectedScore Φ p else 0

private theorem existsUnique_markedLeaves (p : G.FacingPair) :
    ∃! q : {w : List ℕ // OrdinaryLeaf G.ordinary w} × G.eternal.vertices,
      G.marksLeaves p q.1.val q.2.val := by
  rcases p.property with h | h
  · obtain ⟨w, a, v, hL, hR, hw, ha, _⟩ := h
    refine ⟨(⟨w, hw⟩, ⟨a, ha.1⟩), ?_, ?_⟩
    · simp [marksLeaves, hL, hR]
    · intro q hq
      have hq' : w = q.1.val ∧ a = q.2.val := by simpa [marksLeaves, hL, hR] using hq
      exact Prod.ext (Subtype.ext hq'.1.symm) (Subtype.ext hq'.2.symm)
  · obtain ⟨w, a, v, hR, hL, hw, ha, _⟩ := h
    refine ⟨(⟨w, hw⟩, ⟨a, ha.1⟩), ?_, ?_⟩
    · simp [marksLeaves, hL, hR]
    · intro q hq
      have hq' : w = q.1.val ∧ a = q.2.val := by simpa [marksLeaves, hL, hR] using hq
      exact Prod.ext (Subtype.ext hq'.1.symm) (Subtype.ext hq'.2.symm)

private theorem markedLeaves_incidences (p : G.FacingPair) (w : List ℕ) (a : Address)
    (h : G.marksLeaves p w a) :
    ∃ v, EternalLeaf G.eternal a v ∧
      ((p.val.2.1.val = (.inl w.dropLast, .inl w) ∧ p.val.2.2.val = (.inr v, .inr a)) ∨
        (p.val.2.1.val = (.inr v, .inr a) ∧ p.val.2.2.val = (.inl w.dropLast, .inl w))) := by
  rcases p.property with hp | hp
  · obtain ⟨w', a', v, hL, hR, _, ha, _⟩ := hp
    obtain ⟨hw, ha'⟩ : w' = w ∧ a' = a := by simpa [marksLeaves, hL, hR] using h
    subst w'
    subst a'
    exact ⟨v, ha, Or.inl ⟨hL, hR⟩⟩
  · obtain ⟨w', a', v, hR, hL, _, ha, _⟩ := hp
    obtain ⟨hw, ha'⟩ : w' = w ∧ a' = a := by simpa [marksLeaves, hL, hR] using h
    subst w'
    subst a'
    exact ⟨v, ha, Or.inr ⟨hL, hR⟩⟩

theorem facingPair_eq_of_marksLeaves (p q : G.FacingPair) (w : List ℕ) (a : Address)
    (hp : G.marksLeaves p w a) (hq : G.marksLeaves q w a) : p = q := by
  have hs (p q : G.FacingPair) (hl : p.val.2.1.val = q.val.2.1.val)
      (hr : p.val.2.2.val = q.val.2.2.val) : p = q := by
    rcases p with ⟨⟨b, p⟩, hp⟩
    rcases q with ⟨⟨d, q⟩, hq⟩
    have hL : s(G.site p.1.val.1, G.site p.1.val.2) = b := p.1.property.2.1.2
    have hR : s(G.site q.1.val.1, G.site q.1.val.2) = d := q.1.property.2.1.2
    change p.1.val = q.1.val at hl
    rw [hl] at hL
    have hb := hL.symm.trans hR
    subst d
    have he : p = q := Prod.ext (Subtype.ext hl) (Subtype.ext hr)
    subst q
    rfl
  have ht (p q : G.FacingPair) : p.val.2.1.val ≠ q.val.2.2.val := by
    intro he
    have hl : s(G.site p.val.2.1.val.1, G.site p.val.2.1.val.2) = p.val.1 := p.val.2.1.property.2.1.2
    have hr : s(G.site q.val.2.2.val.1, G.site q.val.2.2.val.2) = q.val.1 := q.val.2.2.property.2.1.2
    rw [he] at hl
    have hb := hl.symm.trans hr
    have hc : G.site p.val.2.1.val.1 = (bondEnds p.val.1).1 := p.val.2.1.property.2.2
    have hd : G.site q.val.2.2.val.1 ≠ (bondEnds q.val.1).1 := q.val.2.2.property.2.2
    rw [he, hb] at hc
    exact hd hc
  obtain ⟨v, hv, hp'⟩ := G.markedLeaves_incidences p w a hp
  obtain ⟨u, hu, hq'⟩ := G.markedLeaves_incidences q w a hq
  have hUV := hv.2.2.2 u hu.2.1 hu.2.2.1
  subst u
  rcases hp' with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rcases hq' with ⟨hL', hR'⟩ | ⟨hL', hR'⟩
  · exact hs p q (hL.trans hL'.symm) (hR.trans hR'.symm)
  · exact (ht p q (hL.trans hR'.symm)).elim
  · exact (ht p q (hL.trans hR'.symm)).elim
  · exact hs p q (hL.trans hL'.symm) (hR.trans hR'.symm)

theorem leafScore_eq_of_marksLeaves (Φ : TestInput → ℝ≥0∞) {p : G.FacingPair}
    {w : List ℕ} {a : Address} (hp : G.marksLeaves p w a) :
    G.leafScore Φ w a = G.reconnectedScore Φ p := by
  rw [leafScore, tsum_eq_single p]
  · exact ite_eq_left hp
  · intro q hq
    exact ite_eq_right (fun h ↦ hq (G.facingPair_eq_of_marksLeaves q p w a h hp))

/-- Each crossing is assigned once to the ordinary leaf and the far root
in the Palm sum (lines 675 and 681–682). -/
theorem forestValue_eq_leafScores (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    forestValue Φ G.ordinary G.eternal =
      ∑' w : {w : List ℕ // OrdinaryLeaf G.ordinary w}, ∑' a : G.eternal.vertices,
        G.leafScore Φ w.val a.val := by
  let L := {w : List ℕ // OrdinaryLeaf G.ordinary w}
  let P (p : G.FacingPair) (q : L × G.eternal.vertices) :=
    if G.marksLeaves p q.1.val q.2.val then G.reconnectedScore Φ p else 0
  rw [G.forestValue_eq_reconnected Φ hΦ]
  calc
    _ = ∑' p : G.FacingPair, ∑' q : L × G.eternal.vertices, P p q := by
      apply tsum_congr
      intro p
      obtain ⟨q, hq, hu⟩ := G.existsUnique_markedLeaves p
      rw [tsum_eq_single q]
      · exact (ite_eq_left hq).symm
      · intro r hr
        exact ite_eq_right (fun h ↦ hr (hu r h))
    _ = ∑' q : L × G.eternal.vertices, ∑' p : G.FacingPair, P p q := ENNReal.tsum_comm
    _ = _ := ENNReal.tsum_prod'

end Forest

namespace SpatialCutPrefix

variable (c : SpatialCutPrefix)

def nearCutIncidence : Incidence := (.inl c.1.exitWord.dropLast, .inl c.1.exitWord)
def farCutIncidence : Incidence := (.inr (1, []), .inr (0, []))

theorem cutForest_facingLeaves {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    (c.cutForest ω).FacingLeaves c.nearCutIncidence farCutIncidence := by
  let v : c.RetainedVertices ω := .inr ⟨[], root_mem_ordinaryTree _⟩
  have hv : IsStar (kestenTree ω.1 : Set (List ℕ)) (c.rejoinWord v) := by
    change IsStar (kestenTree ω.1 : Set (List ℕ)) (c.1.exitWord ++ [])
    rw [List.append_nil, ← h.1.1]
    exact spine_isStar ω.1 _
  refine ⟨c.1.exitWord, (0, []), (1, []), rfl, rfl, (c.cutForest_near_leaf ω).1,
    c.cutForest_far_leaf ω, (c.cutForest_isStar_iff h v).mpr hv, ?_, ?_⟩
  · simp [Forest.site, nearCutIncidence, farCutIncidence, cutForest, ordinary, farComponent, departureSite]
  · simp [Forest.site, nearCutIncidence, farCutIncidence, cutForest, ordinary, farComponent, arrivalSite]

private theorem cutStarNeighbor_val {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (s : Star (kestenTree ω.1 : Set (List ℕ))) (v : WordNeighbor (kestenDegree ω.1) s.val) :
    (c.cutStarNeighborEquiv h s v).val =
      c.cutNeighbor ((c.vertexCutEquiv h).symm ⟨s.val, s.property.1⟩)
        ((c.vertexCutEquiv h).symm ⟨v.val, v.property.1⟩) := by
  let e := c.vertexCutEquiv h
  let u := e.symm ⟨s.val, s.property.1⟩
  have hu : c.rejoinWord u = s.val := congrArg Subtype.val (e.apply_symm_apply ⟨s.val, s.property.1⟩)
  let E := c.oldNeighborEquiv h u
  let v' := Equiv.cast (congrArg (WordNeighbor (kestenDegree ω.1)) hu.symm) v
  let w := E.symm v'
  have hv : c.rejoinWord w.val = v.val := by
    calc
      _ = v'.val := congrArg (fun t : WordNeighbor (kestenDegree ω.1) (c.rejoinWord u) ↦ t.val)
        (E.apply_symm_apply v')
      _ = _ := cast_wordNeighbor_val hu.symm v
  have hw : w.val = e.symm ⟨v.val, v.property.1⟩ :=
    e.eq_symm_apply.mpr (Subtype.ext hv)
  exact congrArg (c.cutNeighbor u) hw

private theorem cutNeighbor_rejoin {ω : SpatialSample starDim} (u v : c.RetainedVertices ω)
    (h : WordAdjacent (c.rejoinWord u) (c.rejoinWord v)) :
    Forest.rejoinIncidence c.nearCutIncidence farCutIncidence
      (c.retainedVertex u, c.cutNeighbor u v) = (c.retainedVertex u, c.retainedVertex v) := by
  rcases u with u | u <;> rcases v with v | v
  · have hv : v.val ≠ c.1.exitWord := fun he ↦ c.notMem_parents_exit (he ▸ v.property)
    simp [Forest.rejoinIncidence, retainedVertex, cutNeighbor, nearCutIncidence, farCutIncidence, hv]
  · obtain ⟨hu, hv⟩ := (c.across_cut_iff u v).mp h
    simp [Forest.rejoinIncidence, retainedVertex, cutNeighbor, nearCutIncidence, farCutIncidence, hu, hv]
  · obtain ⟨hv, hu⟩ := (c.across_cut_iff v u).mp (wordAdjacent_symm h)
    simp [Forest.rejoinIncidence, retainedVertex, cutNeighbor, nearCutIncidence, farCutIncidence, hu, hv]
  · simp [Forest.rejoinIncidence, retainedVertex, cutNeighbor, nearCutIncidence, farCutIncidence]

private theorem wordTerminalRecord_true_iff (f : OffspringField)
    (t u : Terminal (ordinaryTree f : Set (List ℕ))) :
    TruePair t u ↔ (wordTerminalRecord f t).1.val = (wordTerminalRecord f u).2.val ∧
      (wordTerminalRecord f t).2.val = (wordTerminalRecord f u).1.val := by
  simp only [wordTerminalRecord_carrier, wordTerminalRecord_toward]
  cases ht : t.val.2 <;> cases hu : u.val.2
  · simp only [TruePair, ht, hu, Bool.not_false, Bool.true_eq_false, and_false,
      Terminal.carrier, Bool.false_eq_true, dite_false, ite_false]
    refine ⟨False.elim, ?_⟩
    rintro ⟨he, he'⟩
    have hl := congrArg List.length he
    have hl' := congrArg List.length he'
    have hP := List.length_pos_iff_ne_nil.mpr t.property.1.1
    have hQ := List.length_pos_iff_ne_nil.mpr u.property.1.1
    simp only [List.length_dropLast] at hl hl'
    omega
  · simp [TruePair, Terminal.carrier, ht, hu, and_iff_right_of_imp fun he ↦ congrArg List.dropLast he]
  · simp [TruePair, Terminal.carrier, ht, hu, and_iff_left_of_imp fun he ↦ congrArg List.dropLast he]
  · simp only [TruePair, ht, hu, Bool.not_true, Bool.false_eq_true, and_false,
      Terminal.carrier, dite_true, ite_true]
    refine ⟨False.elim, ?_⟩
    rintro ⟨he, he'⟩
    have hl := congrArg List.length he
    have hl' := congrArg List.length he'
    have hP := List.length_pos_iff_ne_nil.mpr t.property.1.1
    have hQ := List.length_pos_iff_ne_nil.mpr u.property.1.1
    simp only [List.length_dropLast] at hl hl'
    omega

/-- In the cut coordinates, the true matching of the Kesten tree consists
of the forest's true pairs and the two terminals of the marked bond. -/
theorem cutForestTerminal_truePair {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (t u : Terminal (kestenTree ω.1 : Set (List ℕ))) :
    let i := (c.cutForestTerminalEquiv h t).val
    let j := (c.cutForestTerminalEquiv h u).val
    TruePair t u ↔ i.swap = j ∨ (i = c.nearCutIncidence ∧ j = farCutIncidence) ∨
      (i = farCutIncidence ∧ j = c.nearCutIncidence) := by
  let e := c.vertexCutEquiv h
  let G := c.cutForest ω
  let T := c.cutForestTerminalEquiv h
  let N := c.nearCutIncidence
  let P := farCutIncidence
  let face := c.cutForest_facingLeaves h
  let r (t : Terminal (kestenTree ω.1 : Set (List ℕ))) :=
    wordTerminalRecord (kestenDegree ω.1) t
  let a (t : Terminal (kestenTree ω.1 : Set (List ℕ))) := e.symm ⟨(r t).1.val, (r t).1.property.1⟩
  let b (t : Terminal (kestenTree ω.1 : Set (List ℕ))) := e.symm ⟨(r t).2.val, (r t).2.property.1⟩
  have ha (t) : c.rejoinWord (a t) = (r t).1.val := congrArg Subtype.val (e.apply_symm_apply _)
  have hb (t) : c.rejoinWord (b t) = (r t).2.val := congrArg Subtype.val (e.apply_symm_apply _)
  have hR (t) : (G.rejoinedTerminals face (T t)).val = (c.retainedVertex (a t), c.retainedVertex (b t)) := by
    have hval : (T t).val = (c.retainedVertex (a t), c.cutNeighbor (a t) (b t)) :=
      Prod.ext rfl (c.cutStarNeighbor_val h (r t).1 (r t).2)
    have hadj : WordAdjacent (c.rejoinWord (a t)) (c.rejoinWord (b t)) := by
      rw [ha, hb]
      exact (r t).2.property.2
    change Forest.rejoinIncidence N P (T t).val = _
    rw [hval]
    exact c.cutNeighbor_rejoin (a t) (b t) hadj
  have hinj : Function.Injective (c.retainedVertex (ω := ω)) := by
    rintro (v | v) (w | w) he
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    · exact (Sum.inl_ne_inr he).elim
    · exact (Sum.inr_ne_inl he).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd (Sum.inr.inj he)))
  have hword (v w : c.RetainedVertices ω) :
      c.retainedVertex v = c.retainedVertex w ↔ c.rejoinWord v = c.rejoinWord w :=
    hinj.eq_iff.trans ⟨congrArg c.rejoinWord, fun he ↦ e.injective (Subtype.ext he)⟩
  change TruePair t u ↔ _
  rw [← G.rejoinedTerminals_truePair face (T t) (T u), hR, hR]
  change TruePair t u ↔
    (c.retainedVertex (b t), c.retainedVertex (a t)) = (c.retainedVertex (a u), c.retainedVertex (b u))
  rw [Prod.mk.injEq, hword, hword, hb, ha, ha, hb, and_comm]
  exact wordTerminalRecord_true_iff (kestenDegree ω.1) t u

theorem cutForestTerminal_bond {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (t : Terminal (kestenTree ω.1 : Set (List ℕ))) :
    s((c.cutForest ω).site (c.cutForestTerminalEquiv h t).val.1,
      (c.cutForest ω).site (c.cutForestTerminalEquiv h t).val.2) =
      t.bond (position 0 ω.2) := by
  rw [(c.cutForestTerminal_sites h t).1, (c.cutForestTerminal_sites h t).2,
    t.bond_eq_site_toward]

theorem cutForest_finite_fiber {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (b : Sym2 (Site starDim)) (hf : (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite) :
    ((c.cutForest ω).terminalFiber b).Finite := by
  apply (hf.image (fun t ↦ (c.cutForestTerminalEquiv h t).val)).subset
  intro i hi
  obtain ⟨t, he⟩ := (c.cutForestTerminalEquiv h).surjective ⟨i, hi.1⟩
  have hv : (c.cutForestTerminalEquiv h t).val = i := congrArg Subtype.val he
  refine ⟨t, ?_, hv⟩
  exact (c.cutForestTerminal_bond h t).symm.trans
    ((congrArg (fun i : Incidence ↦ s((c.cutForest ω).site i.1, (c.cutForest ω).site i.2)) hv).trans hi.2)

def cutLeftTerminalEquiv {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (b : Sym2 (Site starDim)) (hf : (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite) :
    LeftTerminal (kestenTree ω.1) (position 0 ω.2) b ≃ (c.cutForest ω).side b true := by
  let G := c.cutForest ω
  let E : {i : G.terminals // i.val ∈ G.side b true} ≃ G.side b true :=
    ⟨fun i ↦ ⟨i.val.val, i.property⟩,
      fun i ↦ ⟨⟨i.val, i.property.2.1.1⟩, i.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ((c.cutForestTerminalEquiv h).subtypeEquiv (q := fun i ↦ i.val ∈ G.side b true) ?_).trans E
  intro t
  let i := (c.cutForestTerminalEquiv h t).val
  change (t.bond (position 0 ω.2) = b ∧ t.site (position 0 ω.2) = (bondEnds b).1) ↔
    ((c.cutForest ω).terminalFiber b).Finite ∧
      (i ∈ (c.cutForest ω).terminals ∧ s((c.cutForest ω).site i.1, (c.cutForest ω).site i.2) = b) ∧
      (c.cutForest ω).site i.1 = (bondEnds b).1
  have hB : s((c.cutForest ω).site i.1, (c.cutForest ω).site i.2) = t.bond (position 0 ω.2) :=
    c.cutForestTerminal_bond h t
  have hS : (c.cutForest ω).site i.1 = t.site (position 0 ω.2) :=
    (c.cutForestTerminal_sites h t).1
  rw [hB, hS]
  exact ⟨fun h ↦ ⟨c.cutForest_finite_fiber ‹ω ∈ c.kestenEvent› b hf,
    ⟨(c.cutForestTerminalEquiv ‹ω ∈ c.kestenEvent› t).property, h.1⟩, h.2⟩,
    fun h ↦ ⟨h.2.1.2, h.2.2⟩⟩

def cutRightTerminalEquiv {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (b : Sym2 (Site starDim)) (hf : (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite) :
    RightTerminal (kestenTree ω.1) (position 0 ω.2) b ≃ (c.cutForest ω).side b false := by
  let G := c.cutForest ω
  let E : {i : G.terminals // i.val ∈ G.side b false} ≃ G.side b false :=
    ⟨fun i ↦ ⟨i.val.val, i.property⟩,
      fun i ↦ ⟨⟨i.val, i.property.2.1.1⟩, i.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ((c.cutForestTerminalEquiv h).subtypeEquiv (q := fun i ↦ i.val ∈ G.side b false) ?_).trans E
  intro t
  let i := (c.cutForestTerminalEquiv h t).val
  change (t.bond (position 0 ω.2) = b ∧ t.site (position 0 ω.2) ≠ (bondEnds b).1) ↔
    ((c.cutForest ω).terminalFiber b).Finite ∧
      (i ∈ (c.cutForest ω).terminals ∧ s((c.cutForest ω).site i.1, (c.cutForest ω).site i.2) = b) ∧
      (c.cutForest ω).site i.1 ≠ (bondEnds b).1
  have hB : s((c.cutForest ω).site i.1, (c.cutForest ω).site i.2) = t.bond (position 0 ω.2) :=
    c.cutForestTerminal_bond h t
  have hS : (c.cutForest ω).site i.1 = t.site (position 0 ω.2) :=
    (c.cutForestTerminal_sites h t).1
  rw [hB, hS]
  exact ⟨fun h ↦ ⟨c.cutForest_finite_fiber ‹ω ∈ c.kestenEvent› b hf,
    ⟨(c.cutForestTerminalEquiv ‹ω ∈ c.kestenEvent› t).property, h.1⟩, h.2⟩,
    fun h ↦ ⟨h.2.1.2, h.2.2⟩⟩

/-- The bondwise relabeling preserves the spatial left and right classes. -/
def cutForestDraw {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    (M : BondDraw (kestenTree ω.1) (position 0 ω.2)) : (c.cutForest ω).Draw :=
  fun b ↦ ((c.cutLeftTerminalEquiv h b (hf b)).prodCongr (c.cutRightTerminalEquiv h b (hf b))).finsetCongr (M b)

theorem measurable_cutForestDraw {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite) :
    Measurable (c.cutForestDraw h hf) := by
  apply Measurable.of_eval
  intro b
  exact (measurable_of_countable
    ((c.cutLeftTerminalEquiv h b (hf b)).prodCongr (c.cutRightTerminalEquiv h b (hf b))).finsetCongr).comp
    (measurable_pi_apply b)

theorem cutForestDraw_law {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite) :
    (treeCompletionLaw (kestenTree ω.1) (position 0 ω.2) hf).map (c.cutForestDraw h hf) =
      Shearer.independentCompletions
        (c.cutForestDraw h hf (treeTruePairs (kestenTree ω.1) (position 0 ω.2) hf)) := by
  let (b : Sym2 (Site starDim)) : Fintype (LeftTerminal (kestenTree ω.1) (position 0 ω.2) b) :=
    leftTerminalFintype _ _ _ (hf b)
  let (b : Sym2 (Site starDim)) : Fintype (RightTerminal (kestenTree ω.1) (position 0 ω.2) b) :=
    rightTerminalFintype _ _ _ (hf b)
  exact independentCompletions_relabel (fun b ↦ c.cutLeftTerminalEquiv h b (hf b))
    (fun b ↦ c.cutRightTerminalEquiv h b (hf b)) _
    (treeTruePairs_matching (kestenTree ω.1) (position 0 ω.2) hf)

theorem cutForest_observe {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    (f : ForestNames) (M : BondDraw (kestenTree ω.1) (position 0 ω.2)) :
    (c.cutForest ω).observe f (c.cutForestDraw h hf M) =
      observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) (c.cutNamePullback h f) M := by
  let G := c.cutForest ω
  let D := G.observe f (c.cutForestDraw h hf M)
  let K := observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) (c.cutNamePullback h f) M
  have H := c.cutForest_observation_geometry h f (c.cutForestDraw h hf M) M
  have hpairs : D.pairs = K.pairs := by
    ext p
    constructor
    · rintro ⟨b, e, he, rfl⟩
      change e ∈ (M b).map
        ((c.cutLeftTerminalEquiv h b (hf b)).prodCongr (c.cutRightTerminalEquiv h b (hf b))).toEmbedding at he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      exact ⟨(e'.1.val, e'.2.val), ⟨b, e', he', rfl⟩,
        (Prod.ext (c.cutForest_namedTerminal h e'.1.val f) (c.cutForest_namedTerminal h e'.2.val f)).symm⟩
    · rintro ⟨⟨u, v⟩, ⟨b, e, he, heq⟩, rfl⟩
      change (e.1.val, e.2.val) = (u, v) at heq
      cases heq
      let e' := ((c.cutLeftTerminalEquiv h b (hf b)).prodCongr (c.cutRightTerminalEquiv h b (hf b))) e
      exact ⟨b, e', Finset.mem_map.mpr ⟨e, he, rfl⟩,
        (Prod.ext (c.cutForest_namedTerminal h e.1.val f) (c.cutForest_namedTerminal h e.2.val f)).symm⟩
  change D = K
  have extObs (d k : Observations starDim) (hs : d.stars = k.stars) (ht : d.terminals = k.terminals)
      (hr : d.root = k.root) (hp : d.pairs = k.pairs) : d = k := by
    cases d
    cases k
    rw [Observations.mk.injEq]
    exact ⟨hs, ht, hr, hp⟩
  exact extObs D K H.1 H.2.1 H.2.2 hpairs

private theorem mem_cutForestDraw_truePairs_iff {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    (b : Sym2 (Site starDim)) (q : (c.cutForest ω).LocalPair b) :
    q ∈ c.cutForestDraw h hf (treeTruePairs (kestenTree ω.1) (position 0 ω.2) hf) b ↔
      q.1.val.swap = q.2.val ∨
        (q.1.val = c.nearCutIncidence ∧ q.2.val = farCutIncidence) ∨
        (q.1.val = farCutIncidence ∧ q.2.val = c.nearCutIncidence) := by
  let (b : Sym2 (Site starDim)) : Fintype (LeftTerminal (kestenTree ω.1) (position 0 ω.2) b) :=
    leftTerminalFintype _ _ _ (hf b)
  let (b : Sym2 (Site starDim)) : Fintype (RightTerminal (kestenTree ω.1) (position 0 ω.2) b) :=
    rightTerminalFintype _ _ _ (hf b)
  let e := (c.cutLeftTerminalEquiv h b (hf b)).prodCongr (c.cutRightTerminalEquiv h b (hf b))
  obtain ⟨p, rfl⟩ := e.surjective q
  change e p ∈ (bondTruePairs (kestenTree ω.1) (position 0 ω.2) b).map e.toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_bondTruePairs]
  exact c.cutForestTerminal_truePair h p.1.val p.2.val

/-- Transporting the original true matching gives the forest matching with
the cut pair inserted on its own bond. -/
theorem cutForestDraw_truePairs {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    (p : (c.cutForest ω).FacingPair)
    (hp : (p.val.2.1.val = c.nearCutIncidence ∧ p.val.2.2.val = farCutIncidence) ∨
      (p.val.2.1.val = farCutIncidence ∧ p.val.2.2.val = c.nearCutIncidence)) :
    c.cutForestDraw h hf (treeTruePairs (kestenTree ω.1) (position 0 ω.2) hf) =
      Function.update (c.cutForest ω).truePairs p.val.1
        (insert p.val.2 ((c.cutForest ω).truePairs p.val.1)) := by
  let G := c.cutForest ω
  let b₀ := p.val.1
  let q₀ := p.val.2
  let N := c.nearCutIncidence
  let P := farCutIncidence
  let marked (b : Sym2 (Site starDim)) (q : G.LocalPair b) :=
    (q.1.val = N ∧ q.2.val = P) ∨ (q.1.val = P ∧ q.2.val = N)
  have hfiber (b : Sym2 (Site starDim)) (q : G.LocalPair b) (hq : marked b q) : b = b₀ := by
    have hb (i : G.side b true) := i.property.2.1.2
    have hL : s(G.site q₀.1.val.1, G.site q₀.1.val.2) = b₀ := q₀.1.property.2.1.2
    have hR : s(G.site q₀.2.val.1, G.site q₀.2.val.2) = b₀ := q₀.2.property.2.1.2
    change marked b₀ q₀ at hp
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hp <;> obtain ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ := hq
    · rw [h₁] at hL
      rw [← hL]
      simpa only [h₃] using (hb q.1).symm
    · rw [h₂] at hR
      rw [← hR]
      simpa only [h₃] using (hb q.1).symm
    · rw [h₂] at hR
      rw [← hR]
      simpa only [h₃] using (hb q.1).symm
    · rw [h₁] at hL
      rw [← hL]
      simpa only [h₃] using (hb q.1).symm
  have hmarked (q : G.LocalPair b₀) : marked b₀ q ↔ q = q₀ := by
    refine ⟨fun hq ↦ ?_, ?_⟩
    swap
    · rintro rfl
      exact hp
    have hor (a : G.side b₀ true) (r : G.side b₀ false) : a.val ≠ r.val := by
      intro he
      have hl : G.site a.val.1 = (bondEnds b₀).1 := a.property.2.2
      have hr : G.site r.val.1 ≠ (bondEnds b₀).1 := r.property.2.2
      exact hr (he ▸ hl)
    change marked b₀ q₀ at hp
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hp <;> obtain ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ := hq
    · exact Prod.ext (Subtype.ext (h₃.trans h₁.symm)) (Subtype.ext (h₄.trans h₂.symm))
    · exact (hor q.1 q₀.2 (h₃.trans h₂.symm)).elim
    · exact (hor q.1 q₀.2 (h₃.trans h₂.symm)).elim
    · exact Prod.ext (Subtype.ext (h₃.trans h₁.symm)) (Subtype.ext (h₄.trans h₂.symm))
  funext b
  ext q
  rw [c.mem_cutForestDraw_truePairs_iff h hf]
  change (q.1.val.swap = q.2.val ∨ marked b q) ↔ _
  by_cases he : b = b₀
  · subst b
    rw [Function.update_self, Finset.mem_insert, hmarked, or_comm]
    exact or_congr Iff.rfl (by simp [Forest.truePairs])
  · rw [Function.update_of_ne he, or_iff_left (fun h' ↦ he (hfiber b q h'))]
    simp [Forest.truePairs]

theorem cutForestDraw_reconnectedLaw {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    (p : (c.cutForest ω).FacingPair)
    (hp : (p.val.2.1.val = c.nearCutIncidence ∧ p.val.2.2.val = farCutIncidence) ∨
      (p.val.2.1.val = farCutIncidence ∧ p.val.2.2.val = c.nearCutIncidence)) :
    (nameLaw (Vertex ⊕ Incidence)).prod
      ((treeCompletionLaw (kestenTree ω.1) (position 0 ω.2) hf).map (c.cutForestDraw h hf)) =
      (c.cutForest ω).reconnectedRandomization p := by
  rw [c.cutForestDraw_law h hf, c.cutForestDraw_truePairs h hf p hp]
  rfl

theorem cutForestTerminal_spine {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (n : ℕ) (hn : c.1.exitWord.length = n + 1) :
    (c.cutForestTerminalEquiv h (spineParentTerminal ω.1 n)).val = c.nearCutIncidence ∧
      (c.cutForestTerminalEquiv h (spineChildTerminal ω.1 n)).val = farCutIncidence := by
  let e := c.vertexCutEquiv h
  let u : c.RetainedVertices ω := .inl ⟨c.1.exitWord.dropLast, c.exitParent_mem⟩
  let v : c.RetainedVertices ω := .inr ⟨[], root_mem_ordinaryTree _⟩
  let T := c.cutForestTerminalEquiv h
  let r (t : Terminal (kestenTree ω.1 : Set (List ℕ))) := wordTerminalRecord (kestenDegree ω.1) t
  have hu : (e u).val = c.1.exitWord.dropLast := rfl
  have hv : (e v).val = c.1.exitWord := List.append_nil _
  have hexit : spine ω.1 (n + 1) = c.1.exitWord := hn ▸ h.1.1
  have hshape (t : Terminal (kestenTree ω.1 : Set (List ℕ))) (a b : c.RetainedVertices ω)
      (ha : (r t).1.val = (e a).val) (hb : (r t).2.val = (e b).val) :
      (T t).val = (c.retainedVertex a, c.cutNeighbor a b) := by
    have hs : (⟨(r t).1.val, (r t).1.property.1⟩ : {w : List ℕ // w ∈ kestenTree ω.1}) = e a :=
      Subtype.ext ha
    have hw : (⟨(r t).2.val, (r t).2.property.1⟩ : {w : List ℕ // w ∈ kestenTree ω.1}) = e b :=
      Subtype.ext hb
    have hval : (T t).val = (c.retainedVertex (e.symm ⟨(r t).1.val, (r t).1.property.1⟩),
        c.cutNeighbor (e.symm ⟨(r t).1.val, (r t).1.property.1⟩)
          (e.symm ⟨(r t).2.val, (r t).2.property.1⟩)) :=
      Prod.ext rfl (c.cutStarNeighbor_val h (r t).1 (r t).2)
    rw [hval, hs, hw, e.symm_apply_apply, e.symm_apply_apply]
  constructor
  · apply hshape _ u v
    · rw [hu]
      exact (congrArg Subtype.val (wordTerminalRecord_carrier _ (spineParentTerminal ω.1 n))).trans
        (congrArg List.dropLast hexit)
    · rw [hv]
      exact (wordTerminalRecord_toward _ (spineParentTerminal ω.1 n)).trans
        ((ite_eq_right (by decide : false ≠ true)).trans hexit)
  · apply hshape _ v u
    · rw [hv]
      exact (congrArg Subtype.val (wordTerminalRecord_carrier _ (spineChildTerminal ω.1 n))).trans hexit
    · rw [hu]
      exact (wordTerminalRecord_toward _ (spineChildTerminal ω.1 n)).trans
        ((ite_eq_left rfl).trans (congrArg List.dropLast hexit))

/-- The marked candidate of the cut forest retains the oriented named
edge used by the Kesten spine sum. -/
theorem exists_cutForest_markedPair {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    (n : ℕ) (hn : c.1.exitWord.length = n + 1) :
    ∃ p : (c.cutForest ω).FacingPair,
      ((p.val.2.1.val = c.nearCutIncidence ∧ p.val.2.2.val = farCutIncidence) ∨
        (p.val.2.1.val = farCutIncidence ∧ p.val.2.2.val = c.nearCutIncidence)) ∧
      ∀ f : ForestNames,
        (c.cutForest ω).markedPair p f = namedSpineEdge ω (c.cutNamePullback h f) n := by
  let S := position 0 ω.2
  let t := spineParentTerminal ω.1 n
  let u := spineChildTerminal ω.1 n
  let G := c.cutForest ω
  let b := t.bond S
  have hT : TruePair t u := spineTerminals_truePair ω.1 n
  have hne : t.site S ≠ t.toward S := (t.site_adj_toward 0 ω.2).ne
  obtain ⟨l, r, hor⟩ := orient_opposite (hT.opposite S) (b := b) rfl hne
  let q : G.LocalPair b := (c.cutLeftTerminalEquiv h b (hf b) l, c.cutRightTerminalEquiv h b (hf b) r)
  have he := c.cutForestTerminal_spine h n hn
  have hc := c.cutForest_facingLeaves h
  have hs : (q.1.val = c.nearCutIncidence ∧ q.2.val = farCutIncidence) ∨
      (q.1.val = farCutIncidence ∧ q.2.val = c.nearCutIncidence) := by
    change ((c.cutForestTerminalEquiv h l.val).val = _ ∧ (c.cutForestTerminalEquiv h r.val).val = _) ∨
      ((c.cutForestTerminalEquiv h l.val).val = _ ∧ (c.cutForestTerminalEquiv h r.val).val = _)
    rcases hor with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact Or.inl ⟨hL.symm ▸ he.1, hR.symm ▸ he.2⟩
    · exact Or.inr ⟨hL.symm ▸ he.2, hR.symm ▸ he.1⟩
  let p : G.FacingPair := ⟨⟨b, q⟩, by
    rcases hs with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact Or.inl (hL.symm ▸ hR.symm ▸ hc)
    · exact Or.inr (hL.symm ▸ hR.symm ▸ hc)⟩
  refine ⟨p, hs, fun f ↦ ?_⟩
  let g := c.cutNamePullback h f
  have hpair : G.markedPair p f = (namedTerminal S g l.val, namedTerminal S g r.val) :=
    Prod.ext (c.cutForest_namedTerminal h l.val f) (c.cutForest_namedTerminal h r.val f)
  change _ = (if (namedTerminal S g t).site = (bondEnds (namedTerminal S g t).bond).1
    then (namedTerminal S g t, namedTerminal S g u) else (namedTerminal S g u, namedTerminal S g t))
  rw [hpair, namedTerminal_bond]
  change _ = (if t.site S = (bondEnds b).1 then _ else _)
  rcases hor with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · have hh : t.site S = (bondEnds b).1 := hL ▸ l.property.2
    rw [ite_eq_left hh, hL, hR]
  · have hh : t.site S ≠ (bondEnds b).1 := hR ▸ r.property.2
    rw [ite_eq_right hh, hL, hR]

/-- The test at one fixed Kesten cut is the marked forest test under the
completion law with the marked pair adjoined. -/
theorem cutForest_spine_test_integral {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    (n : ℕ) (hn : c.1.exitWord.length = n + 1) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    ∃ p : (c.cutForest ω).FacingPair,
      (c.cutForest ω).marksLeaves p c.1.exitWord (0, []) ∧
      Measurable (fun z : TreeNames (kestenTree ω.1) × BondDraw (kestenTree ω.1) (position 0 ω.2) ↦
        Φ ⟨observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) z.1 z.2,
          kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩) ∧
      (∫⁻ z : TreeNames (kestenTree ω.1) × BondDraw (kestenTree ω.1) (position 0 ω.2),
        Φ ⟨observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) z.1 z.2,
          kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩
        ∂treeRandomization (kestenTree ω.1) (position 0 ω.2) hf) =
      (c.cutForest ω).reconnectedScore Φ p := by
  obtain ⟨p, hp, he⟩ := c.exists_cutForest_markedPair h hf n hn
  let G := c.cutForest ω
  let S := position 0 ω.2
  let T : Set (List ℕ) := kestenTree ω.1
  let F (z : ForestNames × G.Draw) := Φ ⟨G.observe z.1 z.2, G.ordinarySide z.1, G.markedPair p z.1⟩
  let K (z : TreeNames T × BondDraw T S) :=
    Φ ⟨observeDraw S (show [] ∈ T from root_mem_ordinaryTree _) z.1 z.2,
      kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩
  have hmF : Measurable F := G.measurable_facingPair_test p hΦ
  have htest (f : ForestNames) (M : BondDraw T S) :
      F (f, c.cutForestDraw h hf M) = K (c.cutNamePullback h f, M) := by
    unfold F K
    rw [c.cutForest_observe h hf f M, c.cutForest_ordinarySide h n hn f, he f]
    rfl
  have hmK : Measurable K := by
    have H : Measurable (fun z : TreeNames T × BondDraw T S ↦
        F (c.extendCutNames h z.1, c.cutForestDraw h hf z.2)) :=
      hmF.comp ((c.measurable_extendCutNames h).prodMap (c.measurable_cutForestDraw h hf))
    have hh (z : TreeNames T × BondDraw T S) :
        F (c.extendCutNames h z.1, c.cutForestDraw h hf z.2) = K z := by
      rw [htest, c.cutNamePullback_extend h]
    simpa only [hh] using H
  refine ⟨p, ?_, hmK, ?_⟩
  · rcases hp with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact Or.inl ⟨congrArg Prod.snd hL, congrArg Prod.snd hR⟩
    · exact Or.inr ⟨congrArg Prod.snd hR, congrArg Prod.snd hL⟩
  let L := (nameLaw (Vertex ⊕ Incidence)).prod (treeCompletionLaw T S hf)
  have hname : L.map (Prod.map (c.cutNamePullback h) id) = treeRandomization T S hf := by
    rw [← Measure.map_prod_map _ _ (c.cutNamePullback_preserving h).measurable measurable_id,
      (c.cutNamePullback_preserving h).map_eq, Measure.map_id]
    rfl
  have hdraw : L.map (Prod.map id (c.cutForestDraw h hf)) = G.reconnectedRandomization p := by
    rw [← Measure.map_prod_map _ _ measurable_id (c.measurable_cutForestDraw h hf), Measure.map_id]
    exact c.cutForestDraw_reconnectedLaw h hf p hp
  change (∫⁻ z, K z ∂treeRandomization T S hf) = ∫⁻ z, F z ∂G.reconnectedRandomization p
  rw [← hname, ← hdraw, lintegral_map hmK ((c.cutNamePullback_preserving h).measurable.prodMap measurable_id),
    lintegral_map hmF (measurable_id.prodMap (c.measurable_cutForestDraw h hf))]
  exact lintegral_congr fun z ↦ (htest z.1 z.2).symm

theorem cutForest_spine_leafScore {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite)
    (n : ℕ) (hn : c.1.exitWord.length = n + 1) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    (∫⁻ z : TreeNames (kestenTree ω.1) × BondDraw (kestenTree ω.1) (position 0 ω.2),
      Φ ⟨observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) z.1 z.2,
        kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩
        ∂treeRandomization (kestenTree ω.1) (position 0 ω.2) hf) =
      (c.cutForest ω).leafScore Φ c.1.exitWord (0, []) := by
  obtain ⟨p, hp, _, he⟩ := c.cutForest_spine_test_integral h hf n hn Φ hΦ
  rw [(c.cutForest ω).leafScore_eq_of_marksLeaves Φ hp]
  exact he

end SpatialCutPrefix

/-- Replace the spine-depth sum by the countable finite-prefix partition.
Each summand is the score of its marked ordinary leaf and far root. -/
theorem kestenValue_eq_prefixLeafScores_ae (p : CriticalOffspring)
    (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    ∀ᵐ ω ∂spatialLaw p starDim,
      kestenValue Φ ω = ∑' c : SpatialCutPrefix, c.kestenEvent.indicator
        (fun z ↦ (c.cutForest z).leafScore Φ c.1.exitWord (0, [])) ω := by
  filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim),
    spatial_spine_root_sides_finite_ae p starDim] with ω hf hfin
  have hc (n : ℕ) := SpatialCutPrefix.existsUnique_kesten ω n (hfin n)
  let C : Set SpatialCutPrefix := {c | ω ∈ c.kestenEvent}
  let code (n : ℕ) : C := ⟨(hc n).choose, (hc n).choose_spec.1.2⟩
  have hdepth (n : ℕ) : (code n).val.1.exitWord.length = n + 1 := (hc n).choose_spec.1.1
  have bij : Function.Bijective code := by
    constructor
    · intro n m he
      have hh := congrArg (fun c : C ↦ c.val.1.exitWord.length) he
      simpa only [hdepth, Nat.add_right_cancel_iff] using hh
    · rintro ⟨c, hc'⟩
      let n := c.1.exitWord.length - 1
      have hl : n + 1 = c.1.exitWord.length :=
        Nat.sub_add_cancel (List.length_pos_iff_ne_nil.mpr c.1.exit_nonempty)
      exact ⟨n, Subtype.ext ((hc n).choose_spec.2 c ⟨hl.symm, hc'⟩).symm⟩
  let T : Set (List ℕ) := kestenTree ω.1
  let S := position 0 ω.2
  let test (n : ℕ) (z : TreeNames T × BondDraw T S) :=
    Φ ⟨observeDraw S (show [] ∈ T from root_mem_ordinaryTree _) z.1 z.2,
      kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩
  have hm (n : ℕ) : Measurable (test n) := by
    obtain ⟨_, _, hmeas, _⟩ :=
      (code n).val.cutForest_spine_test_integral (code n).property hf n (hdepth n) Φ hΦ
    exact hmeas
  simp only [kestenValue, dite_eq_left hf]
  change (∫⁻ z, ∑' n, test n z ∂treeRandomization T S hf) = _
  rw [lintegral_tsum (fun n ↦ (hm n).aemeasurable)]
  let L (c : SpatialCutPrefix) := (c.cutForest ω).leafScore Φ c.1.exitWord (0, [])
  calc
    _ = ∑' n, L (code n).val := by
      apply tsum_congr
      intro n
      exact (code n).val.cutForest_spine_leafScore (code n).property hf n (hdepth n) Φ hΦ
    _ = ∑' c : C, L c.val := (Equiv.ofBijective code bij).tsum_eq (fun c : C ↦ L c.val)
    _ = _ := tsum_subtype C L

/-- The two genealogical measure computations combined for tests of the
finite spatial prefix and the marked rooted class. -/
theorem prefix_leafPalm_integral {U : Type*} [MeasurableSpace U] (p : CriticalOffspring)
    (ν : Measure U) (view : U → SpatialTree starDim) (hPalm : PalmNormalized p ν view)
    (F : SpatialCutPrefix → RootedTreeClass starDim → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    (∫⁻ ω, ∑' c : SpatialCutPrefix, c.kestenEvent.indicator (fun ω' ↦
        F c (rootAt (c.cutForest ω').eternal
          (farLeaf c.departureSite c.arrivalSite (c.continuation ω')))) ω ∂spatialLaw p starDim) =
      (2 * (starDim : ℝ≥0∞)) / (p.μ 0) ^ 2 *
        ∫⁻ t, ∑' c : SpatialCutPrefix, c.ordinaryEvent.indicator (fun _ ↦
          ∫⁻ u, ∑' v : (view u).vertices,
            (leafFacing c.departureSite c.arrivalSite).indicator (F c) (rootAt (view u) v) ∂ν) t
        ∂ordinarySpatialLaw p := by
  let f (c : SpatialCutPrefix) (ω : SpatialSample starDim) :=
    F c (rootAt (farComponent c.departureSite c.arrivalSite ω)
      (farLeaf c.departureSite c.arrivalSite ω))
  have hf (c : SpatialCutPrefix) : Measurable (f c) :=
    (hF c).comp (measurable_quot_mk.comp (measurable_farPointed _ _))
  have hsites (c : SpatialCutPrefix) :
      c.arrivalSite = c.departureSite + dirVec (c.directions c.1.exitWord) := by
    unfold SpatialCutPrefix.arrivalSite SpatialCutPrefix.departureSite
    conv_lhs =>
      rw [← List.dropLast_append_getLast c.1.exit_nonempty, position_child,
        List.dropLast_append_getLast c.1.exit_nonempty]
  have hfacing (c : SpatialCutPrefix) :
      (∫⁻ u, ∑' v : (view u).vertices,
        (leafFacing c.departureSite c.arrivalSite).indicator (F c) (rootAt (view u) v) ∂ν) =
      (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹) * ∫⁻ ω, f c ω ∂spatialLaw p starDim := by
    change _ = _ * ∫⁻ ω, F c
      (rootAt (farComponent c.departureSite c.arrivalSite ω)
        (farLeaf c.departureSite c.arrivalSite ω)) ∂spatialLaw p starDim
    rw [hsites c]
    have hh := palm_leafFacing_integral p ν view hPalm c.departureSite
      (c.directions c.1.exitWord) (F c) (hF c)
    exact hh
  change (∫⁻ ω, ∑' c : SpatialCutPrefix,
    c.kestenEvent.indicator (fun w ↦ f c (c.continuation w)) ω ∂spatialLaw p starDim) = _
  rw [SpatialCutPrefix.kesten_prefix_integral p f hf, SpatialCutPrefix.ordinary_prefix_integral]
  simp_rw [hfacing]
  let a := p.μ 0
  have ha : a ≠ 0 := (leaf_probability_pos p).ne'
  have ht : a ≠ ∞ := p.μ.apply_ne_top 0
  let I (c : SpatialCutPrefix) := c.weight p * ∫⁻ ω, f c ω ∂spatialLaw p starDim
  have hs : (∑' c : SpatialCutPrefix, c.weight p * (a * (2 * (starDim : ℝ≥0∞))⁻¹ * ∫⁻ ω, f c ω ∂spatialLaw p starDim)) =
      (a * (2 * (starDim : ℝ≥0∞))⁻¹) * ∑' c, I c := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro c
    dsimp [I]
    ac_rfl
  have hc : ((2 * (starDim : ℝ≥0∞)) / a ^ 2) * (a * (a * (2 * (starDim : ℝ≥0∞))⁻¹)) = 1 := by
    rw [div_eq_mul_inv]
    calc
      _ = ((2 * (starDim : ℝ≥0∞)) * (2 * (starDim : ℝ≥0∞))⁻¹) * ((a ^ 2)⁻¹ * a ^ 2) := by
        simp only [pow_two]
        ac_rfl
      _ = 1 := by
        rw [ENNReal.mul_inv_cancel starDegree_ne_zero starDegree_ne_top,
          ENNReal.inv_mul_cancel (pow_ne_zero _ ha) (ENNReal.pow_ne_top ht), one_mul]
  rw [hs, ← mul_assoc a (a * (2 * (starDim : ℝ≥0∞))⁻¹), ← mul_assoc ((2 * (starDim : ℝ≥0∞)) / a ^ 2), hc, one_mul]

/-! Local computations for the visit version of the cut (revised §3.4). -/

/-- An available pair occurs with probability 1/(4 N_b) under the completion
conditioned on the old true pairs. This is the total-mass identity for the
density in `conditionedLaw_insert_pair`. -/
theorem conditionedLaw_available_pair {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [DecidableEq (L × R)]
    (m : Finset (L × R)) (e : L × R) (hm : Shearer.IsMatching m)
    (he : e ∉ m) (hi : Shearer.IsMatching (insert e m)) :
    Shearer.conditionedLaw m {M | e ∈ M} =
      (4 * (Shearer.terminalCount L R : ℝ≥0∞))⁻¹ := by
  let c : ℝ≥0∞ := 4 * (Shearer.terminalCount L R : ℝ≥0∞)
  have hn : 0 < Shearer.terminalCount L R :=
    Nat.add_pos_left (Fintype.card_pos_iff.mpr ⟨e.1⟩) _
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne')
  have ht : c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
  have h : Shearer.conditionedLaw (insert e m) Set.univ = 1 :=
    (Shearer.conditionedLaw_probability _ hi).measure_univ
  rw [conditionedLaw_insert_pair m e hm he hi, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  change c * Shearer.conditionedLaw m {M | e ∈ M} = 1 at h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc ht, one_mul, mul_one] using
    congrArg (c⁻¹ * ·) h

/-- At the *given* starting site, a root leaf and its specified parent
cost p₀/(2d). On this event the remaining tree is a fresh continuation. -/
theorem eternal_leafFacing_integral (p : CriticalOffspring) (x : Site starDim) (a : Dir starDim)
    (F : RootedTreeClass starDim → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, (leafFacing x (x + dirVec a)).indicator F
      (rootAt (eternalTree x ω) (originVertex x ω)) ∂spatialLaw p starDim) =
      (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹) * ∫⁻ ω,
        F (rootAt (farComponent x (x + dirVec a) ω) (farLeaf x (x + dirVec a) ω))
          ∂spatialLaw p starDim := by
  let y := x + dirVec a
  let f (ω : SpatialSample starDim) := F (rootAt (farComponent x y ω) (farLeaf x y ω))
  have hf : Measurable f := hF.comp (measurable_quot_mk.comp (measurable_farPointed x y))
  refine Eq.trans ?_ (eternalEntrance_integral p a f hf)
  rw [← lintegral_indicator (measurableSet_eternalEntrance a)]
  apply lintegral_congr
  intro ω
  have hmem : rootAt (eternalTree x ω) (originVertex x ω) ∈ leafFacing x y ↔
      ω ∈ eternalEntrance a := by
    simpa only [true_and] using origin_leafFacing_iff x x a ω
  by_cases h : ω ∈ eternalEntrance a
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    exact congrArg F (Quot.sound (eternalEntrance_sameRooted x ω h))
  · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]

/-- Localize to any finite set of starts containing the ordinary parent.
The facing condition forces all other summands to vanish. -/
theorem leafFacing_integral_finset (p : CriticalOffspring) (s : Finset (Site starDim))
    (x : Site starDim) (hx : x ∈ s) (a : Dir starDim)
    (F : RootedTreeClass starDim → ℝ≥0∞) (hF : Measurable F) :
    (∑ z ∈ s, ∫⁻ ω, (leafFacing x (x + dirVec a)).indicator F
      (rootAt (eternalTree z ω) (originVertex z ω)) ∂spatialLaw p starDim) =
      (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹) * ∫⁻ ω,
        F (rootAt (farComponent x (x + dirVec a) ω) (farLeaf x (x + dirVec a) ω))
          ∂spatialLaw p starDim := by
  rw [Finset.sum_eq_single_of_mem x hx]
  · exact eternal_leafFacing_integral p x a F hF
  · intro z _ hz
    have hzero (ω : SpatialSample starDim) :
        rootAt (eternalTree z ω) (originVertex z ω) ∉ leafFacing x (x + dirVec a) :=
      fun h ↦ hz ((origin_leafFacing_iff x z a ω).mp h).1
    simp only [Set.indicator_of_notMem (hzero _), lintegral_zero]

/-- Count both new leaves before dividing by their probabilities. Each prefix
retains its family weights ∏ pₖ and the original steps in `c.weight`.
The set of starts may depend on the entire ordinary prefix. -/
theorem prefix_leafFacing_integral (p : CriticalOffspring)
    (s : SpatialCutPrefix → Finset (Site starDim)) (hs : ∀ c, c.departureSite ∈ s c)
    (F : SpatialCutPrefix → RootedTreeClass starDim → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    (∫⁻ t, ∑' c : SpatialCutPrefix, c.ordinaryEvent.indicator (fun _ ↦
      ∑ x ∈ s c, ∫⁻ ω, (leafFacing c.departureSite c.arrivalSite).indicator (F c)
        (rootAt (eternalTree x ω) (originVertex x ω)) ∂spatialLaw p starDim) t
        ∂ordinarySpatialLaw p) =
      (p.μ 0 * (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹)) *
        ∫⁻ ω, ∑' c : SpatialCutPrefix, c.kestenEvent.indicator (fun z ↦
          F c (rootAt (c.cutForest z).eternal
            (farLeaf c.departureSite c.arrivalSite (c.continuation z)))) ω ∂spatialLaw p starDim := by
  let f (c : SpatialCutPrefix) (ω : SpatialSample starDim) := F c
    (rootAt (farComponent c.departureSite c.arrivalSite ω)
      (farLeaf c.departureSite c.arrivalSite ω))
  have hf (c : SpatialCutPrefix) : Measurable (f c) :=
    (hF c).comp (measurable_quot_mk.comp (measurable_farPointed _ _))
  change _ = _ * ∫⁻ ω, ∑' c : SpatialCutPrefix,
    c.kestenEvent.indicator (fun z ↦ f c (c.continuation z)) ω ∂spatialLaw p starDim
  rw [SpatialCutPrefix.ordinary_prefix_integral, SpatialCutPrefix.kesten_prefix_integral p f hf,
    mul_assoc (p.μ 0) (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹)]
  apply congrArg (p.μ 0 * ·)
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro c
  have hstep : c.arrivalSite = c.departureSite + dirVec (c.directions c.1.exitWord) := by
    unfold SpatialCutPrefix.arrivalSite SpatialCutPrefix.departureSite
    conv_lhs =>
      rw [← List.dropLast_append_getLast c.1.exit_nonempty, position_child,
        List.dropLast_append_getLast c.1.exit_nonempty]
  dsimp only [f]
  rw [hstep, leafFacing_integral_finset p (s c) _ (hs c) _ _ (hF c), mul_left_comm]

end BRW.Cut

#print axioms BRW.Cut.SpatialCutPrefix.cutForest_observe
#print axioms BRW.Cut.SpatialCutPrefix.cutForestTerminal_truePair
#print axioms BRW.Cut.SpatialCutPrefix.cutForestDraw_law
#print axioms BRW.Cut.SpatialCutPrefix.cutForestDraw_reconnectedLaw
#print axioms BRW.Cut.SpatialCutPrefix.cutForest_spine_test_integral
#print axioms BRW.Cut.SpatialCutPrefix.cutForest_spine_leafScore
#print axioms BRW.Cut.kestenValue_eq_prefixLeafScores_ae
#print axioms BRW.Cut.SpatialCutPrefix.kesten_prefix_integral
#print axioms BRW.Cut.SpatialCutPrefix.ordinary_prefix_integral
#print axioms BRW.Cut.palm_leafFacing_integral
#print axioms BRW.Cut.prefix_leafPalm_integral
#print axioms BRW.Cut.Forest.forestValue_eq_reconnected
#print axioms BRW.Cut.Forest.forestValue_eq_leafScores
