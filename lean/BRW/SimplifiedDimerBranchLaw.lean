module

public import BRW.SimplifiedDimerOffspring
import all BRW.RecurrencePlanePrefixDensity

@[expose] public section

/-! After a stopped inventory is read on one ordinary genealogy, its real
exit subtrees have the independent ordinary law. An unused direction at a
nonexistent child is assigned to the dummy root coordinate of each branch.
The actual incoming edge of that exit stays in the recorded inventory. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
open BRW.Recurrence.PlaneCutPrefix (specified readAt)
open private restrict_readAt restrict_prod_map from BRW.RecurrencePlanePrefixDensity
variable {d : ℕ} [NeZero d]

/-- Word indices used for the step field of each exit subtree. Distinct unvisited words supply the dummy root coordinates. -/
def branchStep {I : Finset ℕ} (g : ↥I → List ℕ) (m : ℕ) (u : ↥I × List ℕ) : List ℕ :=
  if u.2=[] then [m,u.1.val] else g u.1++u.2

/-- The tuple of descendant ordinary samples, read directly from the original tree after fixing its labelled exits. -/
def branchTrees {I : Finset ℕ} (g : ↥I → List ℕ) (X : Ord.Sample d) (i : ↥I) : Ord.Sample d :=
  (fun w ↦ X.1 (g i++w),fun w ↦ X.2 (branchStep g (X.1 []) (i,w)))

omit [NeZero d] in
/-- The entire list of ordinary trees at specified descendant words is measurable. -/
theorem measurable_branchTrees {I : Finset ℕ} (g : ↥I → List ℕ) : Measurable (branchTrees (d := d) g) := by
  apply Measurable.of_eval; intro i
  refine (Measurable.of_eval fun w ↦ (measurable_pi_apply _).comp measurable_fst).prodMk (Measurable.of_eval fun w ↦ ?_)
  by_cases hw : w=[]
  · subst w
    have hpair : Measurable (fun X : Ord.Sample d ↦ (X.1 [], X.2)) := ((measurable_pi_apply []).comp measurable_fst).prodMk measurable_snd
    have he := measurable_from_prod_countable_right (f := fun u : ℕ × StepField d ↦ u.2 [u.1,i.val]) (fun k ↦ (measurable_pi_apply [k,i.val] : Measurable (fun δ : StepField d ↦ δ [k,i.val])))
    exact he.comp hpair
  · simpa only [branchTrees,branchStep,hw,ite_false] using (show Measurable (fun X : Ord.Sample d ↦ X.2 (g i++w)) from
      (measurable_pi_apply _).comp measurable_snd)

/-- Uncurrying an independent list of ordinary trees gives independent degree and direction arrays indexed by label and word. -/
theorem ordinary_array_law (p : CriticalOffspring) (L : Type) [Fintype L] :
    MeasurePreserving (fun Y : L → Ord.Sample d ↦
      (fun u : L × List ℕ ↦ (Y u.1).1 u.2,fun u : L × List ℕ ↦ (Y u.1).2 u.2))
      (Measure.pi (fun _ ↦ Ord.law p d))
      ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod (BranchingProcess.fieldMeasure (stepLaw d))) := by
  have h := measurePreserving_arrowProdEquivProdArrow OffspringField (StepField d) L (fun _ ↦ ordinaryLaw p) (fun _ ↦ edgeStepLaw d)
  have hc {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] :
      MeasurePreserving (MeasurableEquiv.curry L (List ℕ) A).symm
        (Measure.pi (fun _ : L ↦ BranchingProcess.fieldMeasure μ)) (BranchingProcess.fieldMeasure (ι := L × List ℕ) μ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable,?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm (fun (_ : L) (_ : List ℕ) ↦ μ)
  exact ((hc p.μ.toMeasure).prod (hc (stepLaw d))).comp h

/-- On a realized stopped cylinder all the actual labelled branches in the original ordinary tree have their joint product law, with no restriction on measurable subtree tests. -/
theorem stopped_branchTrees_law (p : CriticalOffspring) {a : Site d} {P : ℕ → Port a} {I : Finset ℕ} {j : ℕ}
    {g : ↥(I.erase j) → List ℕ} {V : Finset (List ℕ)} {c : StoppedFields d V g} (hc : Realized P I j g V c) :
    ((Ord.law p d).restrict (stoppedCylinder c)).map (branchTrees g) =
      Ord.law p d (stoppedCylinder c) • Measure.pi (fun _ : ↥(I.erase j) ↦ Ord.law p d) := by
  obtain ⟨X,hX,hV,hf⟩ := hc
  let L := ↥(I.erase j)
  let m := X.1 []
  let deg (u : L × List ℕ) := g u.1 ++ u.2
  let st := branchStep g m
  have hex i : g i∈exits a (P j).inside X := hf.2.1 ▸ Set.mem_range_self i
  have hbad : [m]∉ordinaryTree X.1 := by
    change ([] : List ℕ)++[m]∉ordinaryTree X.1
    rw [child_mem_ordinaryTree]; simp [m]
  have hideg : Function.Injective deg := exit_descendants_injective hf
  have ghost (i : L) (w : List ℕ) (k : ℕ) : g i++w≠[m,k] := by
    obtain ⟨l,r,he⟩ := List.exists_cons_of_ne_nil (hex i).1
    have ht : [l]++r∈ordinaryTree X.1 := by simpa only [he,List.singleton_append] using (hex i).2.1
    intro hh
    have hl : l=m := by simpa [he] using congrArg List.head? hh
    exact hbad (hl ▸ Descriptive.Tree.mem_of_append ht)
  have his : Function.Injective st := by
    rintro ⟨i,u⟩ ⟨k,v⟩ hh
    by_cases hu : u=[] <;> by_cases hv : v=[]
    · subst u; subst v
      exact Prod.ext (Subtype.ext (by simpa [st,branchStep] using hh)) rfl
    · exact (ghost k v i (by simpa [st,branchStep,hu,hv] using hh.symm)).elim
    · exact (ghost i u k (by simpa [st,branchStep,hu,hv] using hh)).elim
    · apply hideg; simpa [st,branchStep,hu,hv,deg] using hh
  have hd (u : L × List ℕ) : deg u∉V := by
    intro h
    have hv : deg u∈interior a (P j).inside X := hV ▸ h
    exact (hex u.1).2.2.1 (hv.2 (g u.1) (List.prefix_append ..))
  have hs (u : L × List ℕ) : st u∉stoppedSteps V g := by
    intro h
    by_cases hu : u.2=[]
    · have hl : st u∈ordinaryTree X.1 := by
        rcases mem_union.mp h with h | h
        · exact (show st u∈interior a (P j).inside X from hV ▸ mem_of_mem_erase h).1
        · obtain ⟨i,_,he⟩ := mem_image.mp h; exact he ▸ (hex i).2.1
      have hb : [m]++[u.1.val]∈ordinaryTree X.1 := by simpa [st,branchStep,hu] using hl
      exact hbad (Descriptive.Tree.mem_of_append hb)
    · have he : st u=deg u := ite_eq_right hu
      rw [he] at h
      rcases mem_union.mp h with h | h
      · exact hd u (mem_of_mem_erase h)
      · obtain ⟨i,_,hh⟩ := mem_image.mp h
        have hh' : deg (i,[])=deg u := by simpa [deg] using hh
        exact hu (congrArg Prod.snd (hideg hh')).symm
  let R : Ord.Sample d → ((L × List ℕ → ℕ) × (L × List ℕ → Dir d)) := Prod.map (readAt deg) (readAt st)
  let U (W : (L × List ℕ → ℕ) × (L × List ℕ → Dir d)) (i : L) : Ord.Sample d := (fun w ↦ W.1 (i,w),fun w ↦ W.2 (i,w))
  have hU : Measurable U := Measurable.of_eval fun i ↦ (Measurable.of_eval fun w ↦ (measurable_pi_apply (i,w)).comp measurable_fst).prodMk
    (Measurable.of_eval fun w ↦ (measurable_pi_apply (i,w)).comp measurable_snd)
  have hm1 : Measurable (readAt (α := ℕ) deg) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hm2 : Measurable (readAt (α := Dir d) st) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have h1 := restrict_readAt p.μ.toMeasure V (fun w ↦ if h : w∈V then c.1 ⟨w,h⟩ else 0) hideg hd
  have h2 := restrict_readAt (stepLaw d) (stoppedSteps V g) (fun w ↦ if h : w∈stoppedSteps V g then c.2 ⟨w,h⟩ else default) his hs
  have hh : ((Ord.law p d).restrict (stoppedCylinder c)).map R = Ord.law p d (stoppedCylinder c) •
      ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod (BranchingProcess.fieldMeasure (stepLaw d))) := by
    rw [stoppedCylinder_eq]; exact restrict_prod_map hm1 hm2 h1 h2
  have heq : branchTrees g =ᵐ[(Ord.law p d).restrict (stoppedCylinder c)] U ∘ R := by
    filter_upwards [ae_restrict_mem (measurableSet_stoppedCylinder c)] with Y hY
    have hv : []∈V := by change []∈(V : Set (List ℕ)); rw [← hV]; exact root_interior (P j).inside_mem X
    have eqm := (hY.1 ⟨[],hv⟩).trans (hX.1 ⟨[],hv⟩).symm
    funext i
    change (fun w ↦ Y.1 (g i++w),fun w ↦ Y.2 (branchStep g (Y.1 []) (i,w))) =
      (fun w ↦ Y.1 (g i++w),fun w ↦ Y.2 (branchStep g (X.1 []) (i,w)))
    rw [show Y.1 []=X.1 [] from eqm]
  have hinv := ordinary_array_law (d := d) p L
  rw [Measure.map_congr heq,← Measure.map_map hU (hm1.prodMap hm2),hh,Measure.map_smul _ hU.aemeasurable,← hinv.map_eq,
    Measure.map_map hU hinv.measurable]
  exact congrArg (Ord.law p d (stoppedCylinder c) • ·) (Measure.map_id (μ := Measure.pi fun _ : L ↦ Ord.law p d))

end BRW.Simplified.Dimer
