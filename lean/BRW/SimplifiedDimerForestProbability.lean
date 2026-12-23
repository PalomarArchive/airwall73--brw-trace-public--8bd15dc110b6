module

public import BRW.SimplifiedDimerEndpointProbability

@[expose] public section

/-! Probability, with both actual ordinary trees and their full mark fields
sampled once, of a prescribed marked forest on the named simplex. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A fully read ordinary component contains exactly the original particles, since it has no vacant child. -/
theorem BranchShape.closed_realWords (hd : 2≤d) (S : BranchShape d) (empty : IsEmpty S.Gaps)
    (a : S.Assignment hd) (X : Ord.Sample d) (h : X∈S.realEvent hd a) : (S.realWords hd a : Set (List ℕ))=ordinaryTree X.1 := by
  have H := S.domain hd a X h
  ext w; exact ⟨H.1 w,fun hw ↦ (H.2.2 w hw).resolve_right (fun ⟨v,_⟩ ↦ empty.false v)⟩

/-- For a complete ordinary forest the sorted names of the union determine the entire pair of assignments, with their different original entrance words. -/
theorem forest_assignment_unique (hd : 2≤d) (S T : BranchShape d) (s₀ : IsEmpty S.Gaps) (t₀ : IsEmpty T.Gaps)
    (ns : S.normalized) (nt : T.normalized) (cs : S.compatible hd) (ct : T.compatible hd)
    (x y : Site d) (sx : S.startsAt hd x) (ty : T.startsAt hd y) (X Y : Ord.Sample d)
    (a b : S.Assignment hd × T.Assignment hd) (ha : X∈S.realEvent hd a.1 ∧ Y∈T.realEvent hd a.2) (hb : X∈S.realEvent hd b.1 ∧ Y∈T.realEvent hd b.2)
    {n : ℕ} (o : Fin n ≃ S.Nodes ⊕ T.Nodes) (f : List ℕ → Name) (inj : Function.Injective f)
    (ma : StrictMono (f ∘ forestNameKey hd S T a ∘ o)) (mb : StrictMono (f ∘ forestNameKey hd S T b ∘ o)) : a=b := by
  have component (V : BranchShape d) (e : IsEmpty V.Gaps) (hn : V.normalized) (hc : V.compatible hd) (z : Site d)
      (start : V.startsAt hd z) (Z : Ord.Sample d) (c k : V.Assignment hd) (h : Z∈V.realEvent hd c) (h' : Z∈V.realEvent hd k) :
      Set.range (V.nodeKey hd c)=Set.range (V.nodeKey hd k) := by
    rw [V.owner_image hd hn hc c z start Z h,V.owner_image hd hn hc k z start Z h',V.closed_realWords hd e c Z h,V.closed_realWords hd e k Z h']
  have L := component S s₀ ns cs x sx X _ _ ha.1 hb.1
  have R := component T t₀ nt ct y ty Y _ _ ha.2 hb.2
  have keySet (c : S.Assignment hd × T.Assignment hd) : Set.range (forestNameKey hd S T c)=
      (List.cons 0 '' Set.range (S.nodeKey hd c.1)) ∪ (List.cons 1 '' Set.range (T.nodeKey hd c.2)) := by
    ext w; constructor
    · rintro ⟨i,rfl⟩; cases i with
      | inl i => exact .inl ⟨_,Set.mem_range_self i,rfl⟩
      | inr i => exact .inr ⟨_,Set.mem_range_self i,rfl⟩
    · rintro (⟨_,⟨i,rfl⟩,rfl⟩ | ⟨_,⟨j,rfl⟩,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr j,rfl⟩
  have rangeEq (c : S.Assignment hd × T.Assignment hd) : Set.range (f ∘ forestNameKey hd S T c ∘ o)=f '' Set.range (forestNameKey hd S T c) := by
    rw [Set.range_comp,Set.range_comp,o.surjective.range_eq,Set.image_univ]
  have same := (ma.range_inj_of_wellFoundedLT mb).mp (by rw [rangeEq,rangeEq,keySet,keySet,L,R])
  have key (i : S.Nodes ⊕ T.Nodes) := inj (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun same (o.symm i))
  exact Prod.ext (S.assignment_unique hd _ _ X ha.1 hb.1 (fun i ↦ (List.cons.inj (key (.inl i))).2) (fun v ↦ (s₀.false v).elim))
    (T.assignment_unique hd _ _ Y ha.2 hb.2 (fun i ↦ (List.cons.inj (key (.inr i))).2) (fun v ↦ (t₀.false v).elim))

/-- Realizing an assigned finite shape is a measurable predicate on the original ordinary sample. -/
theorem BranchShape.measurable_realEvent (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) : MeasurableSet (S.realEvent hd a) := by
  induction S with
  | vacant => exact .univ
  | colony T j J ch ih =>
    refine (measurableSet_stoppedCylinder _).inter ?_
    simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ ((measurable_pi_apply i).comp (measurable_branchTrees a.1.val.1)) (ih i (a.2 i))

/-- Two actual ordinary trees, a single name field on their tagged union, and one independent mark seed field for each component. -/
abbrev ForestDraw (d : ℕ) [NeZero d] := ((Ord.Sample d × Ord.Sample d) × (List ℕ → Name)) ×
  (((List ℕ × Table d) → Finset ℕ) × ((List ℕ × Table d) → Finset ℕ))

/-- The complete marked forest with its sorted names in a specified measurable set. -/
def markedForestEvent (hd : 2≤d) (S T : BranchShape d) {n : ℕ} (o : Fin n ≃ S.Nodes ⊕ T.Nodes) (B : Set (Fin n → Name)) :
    Set (ForestDraw d) := {Y | ∃ a : S.Assignment hd × T.Assignment hd,
      Y.1.1.1∈S.realEvent hd a.1 ∧ Y.1.1.2∈T.realEvent hd a.2 ∧
      (Y.1.2 ∘ forestNameKey hd S T a ∘ o)∈B ∧ StrictMono (Y.1.2 ∘ forestNameKey hd S T a ∘ o) ∧
      Y.2.1∈S.seedEvent hd a.1 ∧ Y.2.2∈T.seedEvent hd a.2}

/-- The probability event uses a common name order and all original mark fields measurably. -/
theorem measurable_markedForestEvent (hd : 2≤d) (S T : BranchShape d) {n : ℕ} (o : Fin n ≃ S.Nodes ⊕ T.Nodes)
    {B : Set (Fin n → Name)} (hB : MeasurableSet B) : MeasurableSet (markedForestEvent hd S T o B) := by
  unfold markedForestEvent; simp only [Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion; intro a
  let names (Y : ForestDraw d) := Y.1.2 ∘ forestNameKey hd S T a ∘ o
  have hm : Measurable names := Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  have mono : MeasurableSet {Y | StrictMono (names Y)} := by
    change MeasurableSet {Y | ∀ i j : Fin n, i<j → names Y i<names Y j}
    simp only [Set.ofPred_forall]; exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_lt ((measurable_pi_apply i).comp hm) ((measurable_pi_apply j).comp hm)
  exact ((measurable_fst.comp (measurable_fst.comp measurable_fst)) (S.measurable_realEvent hd a.1)).inter
    (((measurable_snd.comp (measurable_fst.comp measurable_fst)) (T.measurable_realEvent hd a.2)).inter
    ((hm hB).inter (mono.inter (((measurable_fst.comp measurable_snd) (S.measurable_seedEvent hd a.1)).inter
      ((measurable_snd.comp measurable_snd) (T.measurable_seedEvent hd a.2))))))

/-- Probability version of the two-ordinary-tree density, with one realization of all marks and names. Each full forest, including every repeated physical exit, is counted exactly once. -/
theorem marked_forest_probability (p : CriticalOffspring) (hd : 2≤d) (S T : BranchShape d)
    (s₀ : IsEmpty S.Gaps) (t₀ : IsEmpty T.Gaps) (ns : S.normalized) (nt : T.normalized) (cs : S.compatible hd) (ct : T.compatible hd)
    (x y : Site d) (sx : S.startsAt hd x) (ty : T.startsAt hd y) {n : ℕ} (o : Fin n ≃ S.Nodes ⊕ T.Nodes)
    {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    ((((Ord.law p d).prod (Ord.law p d)).prod (nameLaw (List ℕ))).prod ((seedLaw p hd).prod (seedLaw p hd))) (markedForestEvent hd S T o B)=
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {v | StrictMono v}) * (S.mass p hd * T.mass p hd) := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  rw [← named_forest_density p hd S T o hB,Measure.prod_apply (measurable_markedForestEvent hd S T o hB)]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (names_injective_ae (List ℕ))] with Y hf
  let C (a : S.Assignment hd × T.Assignment hd) := Y.1.1∈S.realEvent hd a.1 ∧ Y.1.2∈T.realEvent hd a.2 ∧
    (Y.2 ∘ forestNameKey hd S T a ∘ o)∈B ∧ StrictMono (Y.2 ∘ forestNameKey hd S T a ∘ o)
  have unique {a b} (ha : C a) (hb : C b) := forest_assignment_unique hd S T s₀ t₀ ns nt cs ct x y sx ty _ _ a b ⟨ha.1,ha.2.1⟩
    ⟨hb.1,hb.2.1⟩ o Y.2 hf ha.2.2.2 hb.2.2.2
  have eval (a) : orderedOccurrence p hd S T o B a Y=if C a then S.markProb p hd*T.markProb p hd else 0 := by
    unfold orderedOccurrence
    rw [S.occurrence_eq_indicator,T.occurrence_eq_indicator]
    by_cases hs : Y.1.1∈S.realEvent hd a.1 <;> by_cases ht : Y.1.2∈T.realEvent hd a.2 <;>
      by_cases names : (Y.2 ∘ forestNameKey hd S T a ∘ o)∈B ∧ StrictMono (Y.2 ∘ forestNameKey hd S T a ∘ o) <;>
      simp only [Function.comp_def] at names <;> simp [C,hs,ht,Function.comp_def,names]
  have test (U) : (Y,U)∈markedForestEvent hd S T o B ↔ ∃ a, C a ∧ U.1∈S.seedEvent hd a.1 ∧ U.2∈T.seedEvent hd a.2 := by
    constructor
    · rintro ⟨a,h,k,m,n,s,t⟩; exact ⟨a,⟨h,k,m,n⟩,s,t⟩
    · rintro ⟨a,⟨h,k,m,n⟩,s,t⟩; exact ⟨a,h,k,m,n,s,t⟩
  change (Measure.prod _ _) {U | (Y,U)∈markedForestEvent hd S T o B}=_
  simp_rw [eval]
  by_cases present : ∃ a, C a
  · obtain ⟨a,ha⟩ := present
    rw [tsum_eq_single a (fun b h ↦ ite_eq_right (fun hb ↦ h (unique hb ha))),ite_eq_left ha]
    have setEq : {U | (Y,U)∈markedForestEvent hd S T o B}=(S.seedEvent hd a.1) ×ˢ (T.seedEvent hd a.2) := by
      ext U; exact (test U).trans ⟨fun ⟨b,hb,hh⟩ ↦ unique hb ha ▸ hh,fun h ↦ ⟨a,ha,h⟩⟩
    rw [setEq,Measure.prod_prod,S.seedEvent_mass,T.seedEvent_mass]
  · have setEq : {U | (Y,U)∈markedForestEvent hd S T o B}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U h; obtain ⟨a,ha,_⟩ := (test U).mp h; exact present ⟨a,ha⟩
    rw [setEq,measure_empty,eq_comm,ENNReal.tsum_eq_zero]; exact fun a ↦ ite_eq_right (fun ha ↦ present ⟨a,ha⟩)

end BRW.Simplified.Dimer
