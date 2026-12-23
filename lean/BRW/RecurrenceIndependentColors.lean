module

public import BRW.RecurrenceColonyMarks

@[expose] public section

/-! The joint coloring law at a fixed marked tree. Independent pairs of
uniform seeds at the chosen addresses sample the prescribed finite-subset
PMFs, independently over all colonies. -/

noncomputable section

namespace BRW.Recurrence

open MeasureTheory ProbabilityTheory LatticeProb Colonies
open scoped ENNReal Classical

abbrev ColorSeedFields := (List ℕ → Name) × (List ℕ → Name)

def colorSeedLaw : Measure ColorSeedFields := (nameLaw _).prod (nameLaw _)

instance : IsProbabilityMeasure colorSeedLaw := inferInstanceAs (IsProbabilityMeasure
  ((nameLaw (List ℕ)).prod (nameLaw (List ℕ))))

private theorem seeds_at_addresses {C : Type*} (addr : C → List ℕ) (ha : Function.Injective addr) :
    MeasurePreserving (fun U : ColorSeedFields ↦ fun c ↦ (U.1 (addr c), U.2 (addr c)))
      colorSeedLaw (Measure.infinitePi (fun _ : C ↦ (volume : Measure Name).prod volume)) := by
  let f := fun (U : ColorSeedFields) c ↦ (U.1 (addr c), U.2 (addr c))
  have hm : Measurable f := Measurable.of_eval fun c ↦
    ((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)
  refine ⟨hm, Measure.eq_infinitePi _ (fun F T hT ↦ ?_)⟩
  rw [Measure.map_apply hm (.pi F.countable_toSet fun c _ ↦ hT c)]
  let r := fun (X : List ℕ → Name) (c : F) ↦ X (addr c.val)
  have hr : MeasurePreserving r (nameLaw _) (Measure.pi (fun _ : F ↦ (volume : Measure Name))) := by
    refine ⟨Measurable.of_eval (fun c ↦ measurable_pi_apply _), ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (ha.comp Subtype.val_injective)
  let e := MeasurableEquiv.arrowProdEquivProdArrow Name Name F
  have hz : MeasurePreserving (fun U : ColorSeedFields ↦ fun c : F ↦ f U c.val) colorSeedLaw
      (Measure.pi (fun _ : F ↦ (volume : Measure Name).prod volume)) :=
    ((measurePreserving_arrowProdEquivProdArrow Name Name F (fun _ ↦ volume)
      (fun _ ↦ volume)).symm e).comp (hr.prod hr)
  have he : f ⁻¹' ((F : Set C).pi T) = (fun U : ColorSeedFields ↦ fun c : F ↦ f U c.val) ⁻¹'
      Set.univ.pi (fun c : F ↦ T c.val) := by ext U; simp [Set.mem_pi]
  rw [he, hz.measure_preimage (.nullMeasurableSet (.univ_pi fun c : F ↦ hT c.val)), Measure.pi_pi]
  rw [Finset.univ_eq_attach, Finset.prod_attach _ (fun c ↦ ((volume : Measure Name).prod volume) (T c))]

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d) (z : MarkedSample d)

/-- Keep the spatial genealogy, bud coins and names fixed and supply fresh uniforms
for the choice of fixed incidences. -/
def recolor (U : ColorSeedFields) : MarkedSample d :=
  (z.1, (z.2.1, (U.1, (U.2, z.2.2.2.2))))

variable [∀ C : Colony 0 z.1 (marking p z), Finite (Incidence 0 z.1 (marking p z) C)]

def fixedSubsetDraw (C : Colony 0 z.1 (marking p z)) (U : ColorSeedFields) :
    (canonicalLabels z.1 (marking p z) C).labels.powerset :=
  let l := canonicalLabels z.1 (marking p z) C
  let addr := selectedAddress z.1 (marking p z) C
  atomSampler (W.fixedSubsetLaw l.labels l.direction).toMeasure (emptyChoice l.labels)
    (U.1 addr, U.2 addr)

theorem fixedAt_recolor (U : ColorSeedFields) (C : Colony 0 z.1 (marking p z)) :
    fixedAt W (recolor z U) C = {i | ((canonicalLabels z.1 (marking p z) C).incidence.symm i).val ∈
      (fixedSubsetDraw W z C U).val} := by
  unfold recolor fixedAt
  split
  · rfl
  · rename_i h
    exact (h (inferInstance : Finite (Incidence 0 z.1 (marking p z) C))).elim

def drawLaw (C : Colony 0 z.1 (marking p z)) :=
  (W.fixedSubsetLaw (canonicalLabels z.1 (marking p z) C).labels
    (canonicalLabels z.1 (marking p z) C).direction).toMeasure

private instance (C : Colony 0 z.1 (marking p z)) : IsProbabilityMeasure (drawLaw W z C) := by
  unfold drawLaw
  infer_instance

/-- Full product law of the labelled fixed subsets, with the tree and its bud coins fixed. -/
theorem fixedSubsetDraws_law : MeasurePreserving (fun U C ↦ fixedSubsetDraw W z C U)
    colorSeedLaw (Measure.infinitePi (drawLaw W z)) := by
  let C := Colony 0 z.1 (marking p z)
  let l := canonicalLabels z.1 (marking p z)
  let addr := selectedAddress z.1 (marking p z)
  let X := fun c : C ↦ atomSampler (drawLaw W z c) (emptyChoice (l c).labels)
  have hX (c : C) : MeasurePreserving (X c) ((volume : Measure Name).prod volume) (drawLaw W z c) :=
    atomSampler_law _ _
  have hmap : MeasurePreserving (fun (V : C → Name × Name) c ↦ X c (V c))
      (Measure.infinitePi (fun _ : C ↦ (volume : Measure Name).prod volume))
      (Measure.infinitePi (drawLaw W z)) := by
    refine ⟨Measurable.of_eval fun c ↦ (hX c).measurable.comp (measurable_pi_apply _), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun c ↦ (hX c).measurable)]
    exact congrArg Measure.infinitePi (funext fun c ↦ (hX c).map_eq)
  exact hmap.comp (seeds_at_addresses addr (selectedAddress_injective ..))

theorem fixedSubsetDraw_law (C : Colony 0 z.1 (marking p z)) :
    MeasurePreserving (fixedSubsetDraw W z C) colorSeedLaw
      (W.fixedSubsetLaw (canonicalLabels z.1 (marking p z) C).labels
        (canonicalLabels z.1 (marking p z) C).direction).toMeasure :=
  (measurePreserving_eval_infinitePi (drawLaw W z) C).comp (fixedSubsetDraws_law W z)

theorem fixedSubsetDraws_independent :
    iIndepFun (fixedSubsetDraw W z) colorSeedLaw := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun c ↦ (fixedSubsetDraw_law W z c).measurable),
    (fixedSubsetDraws_law W z).map_eq]
  exact congrArg Measure.infinitePi (funext fun c ↦ (fixedSubsetDraw_law W z c).map_eq.symm)

omit [∀ C : Colony 0 z.1 (marking p z), Finite (Incidence 0 z.1 (marking p z) C)] in
/-- Restricting the independent name field to one address per colony gives
the full product of uniform name laws, even before any colors are sampled. -/
theorem colonyNameDraws_law :
    MeasurePreserving (fun (U : List ℕ → Name) C => U (selectedAddress z.1 (marking p z) C))
      (nameLaw (List ℕ)) (nameLaw (Colony 0 z.1 (marking p z))) := by
  refine ⟨Measurable.of_eval (fun C => measurable_pi_apply _), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (selectedAddress_injective z.1 (marking p z))

/-- At fixed tree and bud coins the entire coloring field and the entire
name field have their prescribed independent product law. -/
theorem colors_and_names_law :
    MeasurePreserving (fun v : ColorSeedFields × (List ℕ → Name) =>
      ((fun C => fixedSubsetDraw W z C v.1), (fun C => v.2 (selectedAddress z.1 (marking p z) C))))
      (colorSeedLaw.prod (nameLaw (List ℕ))) ((Measure.infinitePi (drawLaw W z)).prod
        (nameLaw (Colony 0 z.1 (marking p z)))) :=
  (fixedSubsetDraws_law W z).prod (colonyNameDraws_law z)

end BRW.Recurrence
