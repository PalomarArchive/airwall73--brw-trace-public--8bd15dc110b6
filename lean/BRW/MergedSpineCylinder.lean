module

public import BRW.MergedGenealogy
public import BRW.RecurrenceMarkedLaw

@[expose] public section

/-! The path argument of RecurrencePlanePrefixDensity, now stopping
at a prescribed generation. No degree at that generation is observed.
This includes the empty path. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Tree
open BRW.Recurrence

structure Path where
  exitWord : Word
  degree : OffspringField
  legal : exitWord ∈ ordinaryTree degree

namespace Path
variable (t : Path)

def parents := Tree.parents t.degree t.exitWord.length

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
  refine mem_parents.mpr ⟨?_,?_⟩
  · simpa only [List.length_take, Nat.min_eq_left i.isLt.le] using i.isLt
  · exact Descriptive.Tree.mem_of_append (show t.exitWord.take i ++
      t.exitWord.drop i ∈ ordinaryTree t.degree by simpa using t.legal)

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
    have h := (mem_parents.mp (mem_sdiff.mp hu).1).1
    exact (mem_sdiff.mp hu).2 (eq.trans (t.prefix_at hg h.le) ▸ t.path_mem ⟨_,h⟩)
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

private def specified {ι α : Type*} (s : Finset ι) (v : ι → α) : Set (ι → α) :=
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

end Path

def tipEvent (a : OffspringField) (j : ℕ) (u : ↥(tips a j)) : Set KestenSample :=
  {g | spine g j = u.val ∧ kestenDegree g ∈ config a j}

theorem tip_event_eq (a : OffspringField) (j : ℕ) (u : ↥(tips a j)) :
    tipEvent a j u = (Path.mk u.val a (mem_tips.mp u.property).2).treeEvent := by
  simp only [tipEvent, Path.treeEvent, Path.parents, (mem_tips.mp u.property).1, mem_config]

theorem tip_mass (p : CriticalOffspring) (a : OffspringField) (j : ℕ) (u : ↥(tips a j)) :
    kestenLaw p (tipEvent a j u) = ordinaryLaw p (config a j) := by
  rw [tip_event_eq,Path.treeEvent_mass,config_mass]
  simp only [Path.parents,(mem_tips.mp u.property).1]

theorem kesten_mass (p : CriticalOffspring) (a : OffspringField) (j : ℕ) :
    kestenLaw p (kestenDegree ⁻¹' config a j) =
      (tips a j).card * ordinaryLaw p (config a j) := by
  have he : kestenDegree ⁻¹' config a j = ⋃ u, tipEvent a j u := by
    ext g
    constructor
    · intro h
      have hm := (agrees h (length_spine g j).le).mp (spine_mem_kestenTree g j)
      exact Set.mem_iUnion.mpr ⟨⟨_,mem_tips.mpr ⟨length_spine g j,hm⟩⟩,rfl,h⟩
    · intro h
      obtain ⟨_,_,hc⟩ := Set.mem_iUnion.mp h
      exact hc
  have hd : Pairwise (fun u v ↦ Disjoint (tipEvent a j u) (tipEvent a j v)) :=
    fun _ _ h ↦ Set.disjoint_left.mpr fun _ hu hv ↦ h (Subtype.ext (hu.1.symm.trans hv.1))
  have hm (u) : MeasurableSet (tipEvent a j u) := by
    rw [tip_event_eq]
    exact Path.measurableSet_treeEvent _
  rw [he,measure_iUnion hd hm]
  simp [tip_mass,tsum_fintype,nsmul_eq_mul]

end BRW.Merged.Tree
