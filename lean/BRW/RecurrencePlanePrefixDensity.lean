module

public import BRW.RecurrenceMarkedLaw
public import BRW.Bush

@[expose] public section

/-! Proposition 5.6, Step 2 at the particle (ordered plane tree) level.
A specified exit word identifies the continuing child at every spine
parent before the cut. The direction into the exit belongs to the prefix;
the exit's offspring and coin belong to the continuation. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Recurrence

structure PlaneCutPrefix where
  parents : Finset (List ℕ)
  exitWord : List ℕ
  exit_nonempty : exitWord ≠ []
  degree : List ℕ → ℕ
  zero_outside : ∀ u ∉ parents, degree u = 0
  legal : exitWord ∈ ordinaryTree degree
  rootSide : ∀ u, u ∈ parents ↔ u ∈ ordinaryTree degree ∧ ¬exitWord <+: u

namespace PlaneCutPrefix
variable (t : PlaneCutPrefix)

private def path : Finset (List ℕ) :=
  univ.image (fun i : Fin t.exitWord.length ↦ t.exitWord.take i)

private theorem take_inj : Function.Injective (fun i : Fin t.exitWord.length ↦ t.exitWord.take i) := by
  intro i j h
  apply Fin.ext
  simpa only [List.length_take, Nat.min_eq_left i.isLt.le, Nat.min_eq_left j.isLt.le] using
    congrArg List.length h

private theorem path_mem (i : Fin t.exitWord.length) : t.exitWord.take i ∈ t.path :=
  mem_image.mpr ⟨i, mem_univ _, rfl⟩

private theorem path_subset : t.path ⊆ t.parents := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  apply (t.rootSide _).mpr
  constructor
  · have hp := List.take_prefix (i : ℕ) t.exitWord
    obtain ⟨l,hl⟩ := hp
    exact Descriptive.Tree.mem_of_append (hl ▸ t.legal)
  · intro hp
    have := hp.length_le
    simp [List.length_take] at this
    omega

private theorem root_mem : [] ∈ t.parents := (t.rootSide _).mpr
  ⟨root_mem_ordinaryTree _, by simpa using t.exit_nonempty⟩

private theorem exit_not_mem : t.exitWord ∉ t.parents :=
  fun h ↦ ((t.rootSide _).mp h).2 (List.prefix_refl _)

/-- Marking outgoing particle edges with at most `N` parents uses only
the first `N` spine depths. -/
theorem exit_length_le : t.exitWord.length ≤ t.parents.card := by
  simpa [path,card_image_of_injective _ t.take_inj] using card_le_card t.path_subset

private def family (i : ℕ) : MarkedFamily :=
  if hi : i < t.exitWord.length then
    ⟨t.degree (t.exitWord.take i), ⟨t.exitWord[i], t.legal ⟨i, hi⟩⟩⟩
  else ⟨1,0⟩

private theorem family_eq {i : ℕ} (hi : i < t.exitWord.length) :
    t.family i = (⟨t.degree (t.exitWord.take i), ⟨t.exitWord[i],t.legal ⟨i,hi⟩⟩⟩ : MarkedFamily) :=
  dite_eq_left hi

private theorem prefix_at {g : KestenSample} (hg : spine g t.exitWord.length = t.exitWord)
    {i : ℕ} (hi : i ≤ t.exitWord.length) : spine g i = t.exitWord.take i := by
  have hp : spine g i <+: t.exitWord := hg ▸ spine_prefix g hi
  simpa using List.prefix_iff_eq_take.mp hp

private theorem path_degree {g : KestenSample} (hg : spine g t.exitWord.length = t.exitWord)
    {i : ℕ} (hi : i < t.exitWord.length) :
    kestenDegree g (t.exitWord.take i) = (g.1 i).1 := by
  rw [← t.prefix_at hg hi.le]
  simp [kestenDegree]

private theorem off_degree {g : KestenSample} (hg : spine g t.exitWord.length = t.exitWord)
    {u} (hu : u ∈ t.parents \ t.path) : kestenDegree g u = g.2 u := by
  have hne : u ≠ spine g u.length := by
    intro eq
    by_cases h : u.length < t.exitWord.length
    · exact (mem_sdiff.mp hu).2 (eq.trans (t.prefix_at hg h.le) ▸ t.path_mem ⟨_,h⟩)
    · exact ((t.rootSide _).mp (mem_sdiff.mp hu).1).2
        (hg ▸ eq ▸ spine_prefix g (Nat.le_of_not_gt h))
  simp [kestenDegree,hne]

/-- The prescribed offspring counts and the outgoing spine word. -/
def treeEvent : Set KestenSample :=
  {g | spine g t.exitWord.length = t.exitWord ∧ ∀ u ∈ t.parents, kestenDegree g u = t.degree u}

theorem measurableSet_treeEvent : MeasurableSet t.treeEvent := by
  have hs : MeasurableSet {g : KestenSample | spine g t.exitWord.length = t.exitWord} := by
    simpa only [eq_comm] using (measurableSet_eq_spine t.exitWord t.exitWord.length)
  refine MeasurableSet.inter hs ?_
  change MeasurableSet {g : KestenSample | ∀ u ∈ t.parents, kestenDegree g u = t.degree u}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun _ ↦
    measurable_kestenDegree u (measurableSet_singleton _)

/-- On this event the coded parents are exactly the finite root component
after removing the edge into the exit word. -/
theorem rootSide_exact {g : KestenSample} (hg : g ∈ t.treeEvent) (u : List ℕ) :
    u ∈ t.parents ↔ u ∈ kestenTree g ∧ ¬t.exitWord <+: u := by
  induction u using List.reverseRecOn with
  | nil => simp [t.root_mem, kestenTree, t.exit_nonempty]
  | append_singleton w j ih =>
    by_cases hb : t.exitWord <+: w ++ [j]
    · simp [t.rootSide,hb]
    · have hw : ¬t.exitWord <+: w := fun h ↦ hb (h.trans (List.prefix_append ..))
      have prev := (t.rootSide w).symm.trans ih
      simp only [hw, not_false_eq_true, and_true] at prev
      rw [t.rootSide, kestenTree, child_mem_ordinaryTree, child_mem_ordinaryTree]
      by_cases h : w ∈ t.parents
      · simp [prev,kestenTree,hg.2 w h]
      · have hn : w ∉ ordinaryTree t.degree := fun h' ↦ h ((t.rootSide w).mpr ⟨h',hw⟩)
        have hg' : w ∉ ordinaryTree (kestenDegree g) := mt prev.mpr hn
        simp [hn,hg']

def specified {ι α : Type*} (s : Finset ι) (v : ι → α) : Set (ι → α) :=
  Set.pi (s : Set ι) (fun i ↦ {v i})

private theorem treeEvent_eq :
    t.treeEvent = specified (range t.exitWord.length) t.family ×ˢ
      specified (t.parents \ t.path) t.degree := by
  ext g
  constructor
  · rintro ⟨he,hd⟩
    constructor
    · intro i hi
      have h := mem_range.mp hi
      have hnext := t.prefix_at he (Nat.succ_le_of_lt h)
      rw [spine,t.prefix_at he h.le, ← List.take_concat_get' _ _ h] at hnext
      have hj := (List.append_singleton_inj.mp hnext).2
      have hk := (t.path_degree he h).symm.trans (hd _ (t.path_subset (t.path_mem ⟨i,h⟩)))
      change g.1 i = t.family i
      rcases hm : g.1 i with ⟨k,j⟩
      simp only [hm] at hk hj
      subst k
      rw [t.family_eq h]
      apply congrArg (Sigma.mk _)
      apply Fin.ext
      exact (congrArg (fun m : MarkedFamily ↦ m.2.val) hm).symm.trans hj
    · intro u hu
      exact (t.off_degree he hu).symm.trans (hd _ (mem_sdiff.mp hu).1)
  · rintro ⟨hf,ho⟩
    have fam (i : ℕ) (hi : i < t.exitWord.length) : g.1 i = t.family i := hf i (mem_range.mpr hi)
    have pref (i : ℕ) (hi : i ≤ t.exitWord.length) : spine g i = t.exitWord.take i := by
      induction i with
      | zero => simp [spine]
      | succ i ih =>
        have hl : i < t.exitWord.length := hi
        rw [spine,ih hl.le,fam i hl]
        rw [t.family_eq hl]
        exact List.take_concat_get' _ _ hl
    have he : spine g t.exitWord.length = t.exitWord := by simpa using pref _ le_rfl
    refine ⟨he,fun u hu ↦ ?_⟩
    by_cases hp : u ∈ t.path
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      rw [t.path_degree he i.isLt, fam i i.isLt]
      simp [family,i.isLt]
    · have hx := mem_sdiff.mpr ⟨hu,hp⟩
      exact (t.off_degree he hx).trans (ho u hx)

private theorem field_mass {ι α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset ι) (v : ι → α) :
    BranchingProcess.fieldMeasure μ (specified s v) = ∏ i ∈ s, μ {v i} :=
  Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)

theorem treeEvent_mass (p : CriticalOffspring) :
    kestenLaw p t.treeEvent = ∏ u ∈ t.parents, p.μ (t.degree u) := by
  rw [t.treeEvent_eq, kestenLaw, Measure.prod_prod, ordinaryLaw, field_mass, field_mass]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hp : ∏ i ∈ range t.exitWord.length, p.markedLaw (t.family i) =
      ∏ u ∈ t.path, p.μ (t.degree u) := by
    rw [path,prod_image t.take_inj.injOn,prod_range]
    apply prod_congr rfl
    intro i _
    rw [t.family_eq i.isLt]
    rfl
  rw [hp,mul_comm,prod_sdiff t.path_subset]

/-- Incoming directions for the nonroot parents and the outgoing bond. -/
def steps := insert t.exitWord (t.parents.erase [])

theorem steps_card : t.steps.card = t.parents.card := by
  rw [steps,card_insert_of_notMem (fun h ↦ t.exit_not_mem (mem_of_mem_erase h)),
    card_erase_add_one t.root_mem]

def decoratedEvent {d : ℕ} (dir : StepField d) (coin : List ℕ → Bool) : Set (MarkedSample d) :=
  (t.treeEvent ×ˢ specified t.steps dir) ×ˢ
    (specified t.parents coin ×ˢ Set.univ)

theorem decoratedEvent_mass {d : ℕ} [NeZero d] (p : CriticalOffspring)
    (dir : StepField d) (coin : List ℕ → Bool) :
    markedLaw p d (t.decoratedEvent dir coin) =
      (2 : ℝ≥0∞)⁻¹ ^ t.parents.card * ((2 * d : ℝ≥0∞)⁻¹ ^ t.parents.card) *
        ∏ u ∈ t.parents, p.μ (t.degree u) := by
  simp only [decoratedEvent,markedLaw,spatialLaw,markLaw,Measure.prod_prod,t.treeEvent_mass,
    edgeStepLaw,Colonies.budCoinLaw,field_mass,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Colonies.fairCoin_apply,stepLaw_singleton,prod_const,t.steps_card,measure_univ,mul_one,Nat.cast_mul,
    Nat.cast_ofNat]
  ac_rfl

def readAt {ι κ α : Type*} (j : κ → ι) (x : ι → α) (b : κ) := x (j b)

private theorem readAt_preserving {ι κ α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {j : κ → ι} (hj : Function.Injective j) :
    MeasurePreserving (readAt (α := α) j) (BranchingProcess.fieldMeasure μ)
      (BranchingProcess.fieldMeasure μ) :=
  ⟨Measurable.of_eval (fun _ ↦ measurable_pi_apply _), Measure.map_infinitePi_infinitePi_of_inj hj⟩

/-- Restricting a product field on finitely many labels leaves any disjoint
reindexed field with its original law, times the mass of the restriction. -/
private theorem restrict_readAt_sets {ι κ α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset ι) (T : ι → Set α)
    (hT : ∀ i ∈ s, MeasurableSet (T i))
    {j : κ → ι} (hj : Function.Injective j) (disj : ∀ b, j b ∉ s) :
    ((BranchingProcess.fieldMeasure μ).restrict (Set.pi s T)).map (readAt j) =
      BranchingProcess.fieldMeasure μ (Set.pi s T) • BranchingProcess.fieldMeasure μ := by
  let m (i : ι) := MeasurableSpace.comap (fun x : ι → α ↦ x i) inferInstance
  let gen (S : Set ι) := ⨆ i ∈ S, m i
  have eval (S : Set ι) (i : ι) (hi : i ∈ S) :
      Measurable[gen S] (fun x : ι → α ↦ x i) :=
    (comap_measurable _).mono (le_iSup_of_le i (le_iSup_of_le hi le_rfl)) le_rfl
  have hs : MeasurableSet[gen s] (Set.pi s T) := by
    rw [Set.pi_def]
    exact s.measurableSet_biInter fun i hi ↦ eval s i hi (hT i hi)
  have hind : Indep (gen s) (gen (Set.range j)) (BranchingProcess.fieldMeasure μ) :=
    indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
      (BranchingProcess.coord_iIndepFun μ) (Set.disjoint_left.mpr (by
        rintro _ hb ⟨i,rfl⟩
        exact disj i hb))
  have ht : Measurable[gen (Set.range j)] (readAt (α := α) j) := by
    let : MeasurableSpace (ι → α) := gen (Set.range j)
    apply measurable_pi_iff.mpr
    exact fun i ↦ eval _ _ ⟨i,rfl⟩
  have hp := readAt_preserving μ hj
  ext S hS
  rw [Measure.map_apply hp.measurable hS, Measure.restrict_apply (hp.measurable hS), Set.inter_comm,
    (hind.indepSet_of_measurableSet hs (ht hS)).measure_inter_eq_mul,
    hp.measure_preimage hS.nullMeasurableSet, Measure.smul_apply, smul_eq_mul]

private theorem restrict_readAt {ι κ α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset ι) (v : ι → α)
    {j : κ → ι} (hj : Function.Injective j) (disj : ∀ b, j b ∉ s) :
    ((BranchingProcess.fieldMeasure μ).restrict (specified s v)).map (readAt j) =
      BranchingProcess.fieldMeasure μ (specified s v) • BranchingProcess.fieldMeasure μ :=
  restrict_readAt_sets μ s _ (fun _ _ ↦ measurableSet_singleton _) hj disj

private theorem restrict_prod_map {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} {μ' : Measure γ} {ν' : Measure δ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν']
    {s : Set α} {t : Set β} {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g)
    (hs : (μ.restrict s).map f = μ s • μ') (ht : (ν.restrict t).map g = ν t • ν') :
    ((μ.prod ν).restrict (s ×ˢ t)).map (Prod.map f g) = (μ.prod ν) (s ×ˢ t) • μ'.prod ν' := by
  rw [← Measure.prod_restrict, ← Measure.map_prod_map _ _ hf hg, hs, ht,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_prod]

/-- Reindex the infinite continuation at the far particle. The unused
direction at its empty address is supplied by the original unused root
direction, since the actual incoming direction was prescribed by the cut. -/
def stepAddress (w : List ℕ) := if w = [] then [] else t.exitWord ++ w

private theorem stepAddress_inj : Function.Injective t.stepAddress := by
  intro a b h
  by_cases ha : a = [] <;> by_cases hb : b = [] <;>
    simp_all [stepAddress]

private theorem stepAddress_out (w : List ℕ) : t.stepAddress w ∉ t.steps := by
  by_cases hw : w = []
  · simp [steps,stepAddress,hw,Ne.symm t.exit_nonempty]
  · have hpar : t.exitWord ++ w ∉ t.parents :=
      fun h ↦ ((t.rootSide _).mp h).2 (List.prefix_append ..)
    simp [steps,stepAddress,hw,hpar]

def shiftAddr (w : List ℕ) := t.exitWord ++ w
def shiftLevel (i : ℕ) := t.exitWord.length + i

def shiftNames := readAt (α := Name) t.shiftAddr

def continuation {d : ℕ} : MarkedSample d → MarkedSample d :=
  Prod.map (Prod.map (Prod.map (readAt t.shiftLevel) (readAt t.shiftAddr)) (readAt t.stepAddress))
    (Prod.map (readAt t.shiftAddr) (Prod.map t.shiftNames (Prod.map t.shiftNames t.shiftNames)))

/-- In addition to the plane data, query the two colouring seeds and the
independent name at every prefix parent. Coordinates can be left unrestricted. -/
def seedEvent {d : ℕ} (dir : StepField d) (coin : List ℕ → Bool) (U V N : List ℕ → Set Name) :
    Set (MarkedSample d) :=
  (t.treeEvent ×ˢ specified t.steps dir) ×ˢ (specified t.parents coin ×ˢ
    (Set.pi t.parents U ×ˢ (Set.pi t.parents V ×ˢ Set.pi t.parents N)))

theorem seedEvent_mass {d : ℕ} [NeZero d] (p : CriticalOffspring) (dir : StepField d)
    (coin : List ℕ → Bool) (U V N : List ℕ → Set Name)
    (hU : ∀ u ∈ t.parents, MeasurableSet (U u)) (hV : ∀ u ∈ t.parents, MeasurableSet (V u))
    (hN : ∀ u ∈ t.parents, MeasurableSet (N u)) :
    markedLaw p d (t.seedEvent dir coin U V N) = markedLaw p d (t.decoratedEvent dir coin) *
      ∏ u ∈ t.parents, volume (U u) * volume (V u) * volume (N u) := by
  let : IsProbabilityMeasure Colonies.budCoinLaw :=
    inferInstanceAs (IsProbabilityMeasure (BranchingProcess.fieldMeasure Colonies.fairCoin.toMeasure))
  simp only [seedEvent,decoratedEvent,markedLaw,markLaw,Measure.prod_prod,measure_univ,mul_one,
    nameLaw,BranchingProcess.fieldMeasure,Measure.infinitePi_pi _ hU,Measure.infinitePi_pi _ hV,
    Measure.infinitePi_pi _ hN,prod_mul_distrib]
  ac_rfl

/-- The exterior has its original law jointly with arbitrary Borel rectangle
queries on the interior uniforms, after prescribing a plane prefix. -/
theorem seedEvent_continuation {d : ℕ} [NeZero d] (p : CriticalOffspring) (dir : StepField d)
    (coin : List ℕ → Bool) (U V N : List ℕ → Set Name)
    (hU : ∀ u ∈ t.parents, MeasurableSet (U u)) (hV : ∀ u ∈ t.parents, MeasurableSet (V u))
    (hN : ∀ u ∈ t.parents, MeasurableSet (N u)) :
    ((markedLaw p d).restrict (t.seedEvent dir coin U V N)).map t.continuation =
      markedLaw p d (t.seedEvent dir coin U V N) • markedLaw p d := by
  have ha : Function.Injective t.shiftAddr := fun _ _ h ↦ List.append_cancel_left h
  have hl : Function.Injective t.shiftLevel := fun _ _ h ↦ Nat.add_left_cancel h
  have hout (w) : t.shiftAddr w ∉ t.parents :=
    fun h ↦ ((t.rootSide _).mp h).2 (List.prefix_append ..)
  have hr {ι κ α : Type} [MeasurableSpace α] (j : κ → ι) : Measurable (readAt (α := α) j) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hn := readAt_preserving (volume : Measure Name) ha
  have hn' := hn.prod (hn.prod hn)
  let : IsProbabilityMeasure Colonies.budCoinLaw :=
    inferInstanceAs (IsProbabilityMeasure (BranchingProcess.fieldMeasure Colonies.fairCoin.toMeasure))
  change ((markedLaw p d).restrict _).map (Prod.map _ _) = _
  unfold seedEvent markedLaw spatialLaw markLaw
  apply restrict_prod_map
  · exact ((hr (α := MarkedFamily) t.shiftLevel).prodMap (hr (α := ℕ) t.shiftAddr)).prodMap
      (hr (α := Dir d) t.stepAddress)
  · exact (hr (α := Bool) t.shiftAddr).prodMap hn'.measurable
  · apply restrict_prod_map ((hr (α := MarkedFamily) t.shiftLevel).prodMap (hr (α := ℕ) t.shiftAddr))
      (hr (α := Dir d) t.stepAddress)
    · rw [t.treeEvent_eq]
      apply restrict_prod_map (hr _) (hr _)
      · exact restrict_readAt _ _ _ hl (fun i h ↦ by
          have := mem_range.mp h
          dsimp [shiftLevel] at this
          omega)
      · exact restrict_readAt _ _ _ ha (fun w h ↦ hout w (mem_sdiff.mp h).1)
    · exact restrict_readAt _ _ _ t.stepAddress_inj t.stepAddress_out
  · apply restrict_prod_map (hr _) hn'.measurable
    · exact restrict_readAt _ _ _ ha hout
    · apply restrict_prod_map hn.measurable (hn.prod hn).measurable
      · exact restrict_readAt_sets _ _ _ hU ha hout
      · apply restrict_prod_map hn.measurable hn.measurable
        · exact restrict_readAt_sets _ _ _ hV ha hout
        · exact restrict_readAt_sets _ _ _ hN ha hout

/-- Exact unnormalized law of the continuation, including its auxiliary
uniform fields. This also covers a specified plane pattern of mass zero. -/
theorem decoratedEvent_continuation {d : ℕ} [NeZero d] (p : CriticalOffspring)
    (dir : StepField d) (coin : List ℕ → Bool) :
    ((markedLaw p d).restrict (t.decoratedEvent dir coin)).map t.continuation =
      markedLaw p d (t.decoratedEvent dir coin) • markedLaw p d := by
  simpa [seedEvent,decoratedEvent] using
    t.seedEvent_continuation p dir coin (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) (fun _ ↦ Set.univ)
      (fun _ _ ↦ .univ) (fun _ _ ↦ .univ) (fun _ _ ↦ .univ)

end PlaneCutPrefix
end BRW.Recurrence

#print axioms BRW.Recurrence.PlaneCutPrefix.rootSide_exact
#print axioms BRW.Recurrence.PlaneCutPrefix.exit_length_le
#print axioms BRW.Recurrence.PlaneCutPrefix.treeEvent_mass
#print axioms BRW.Recurrence.PlaneCutPrefix.decoratedEvent_mass
#print axioms BRW.Recurrence.PlaneCutPrefix.decoratedEvent_continuation
#print axioms BRW.Recurrence.PlaneCutPrefix.seedEvent_mass
#print axioms BRW.Recurrence.PlaneCutPrefix.seedEvent_continuation
