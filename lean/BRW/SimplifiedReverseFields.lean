module

public import BRW.SimplifiedSpineReversal

@[expose] public section

/-! Reversing the finite path of an ordinary field. Internal path edges reverse
their signed steps. The two distinguished external ports may use any steps.
All side children keep their own directions and their parents' child slots. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical
namespace BRW.Simplified

/-- Change an incoming-edge address when the internal edges of the marked path turn around. -/
def reverseEdge (v w : List ℕ) : List ℕ :=
  match SpineAddress.locate v w with
  | .below t => v.reverse++t
  | .side l k r t _ _ => if t=[] then (if l=[] then [] else (k::r).reverse) else r.reverse++t

/-- The dummy direction at the original root stays unused. -/
theorem reverseEdge_nil (v : List ℕ) : reverseEdge v [] = [] := by cases v <;> rfl

/-- At and below the external step, the two distinguished words are interchanged. -/
theorem reverseEdge_below (v t : List ℕ) : reverseEdge v (v++t)=v.reverse++t := by
  simp [reverseEdge,SpineAddress.locate_below]

/-- A strictly internal path edge is sent to the path edge entering the old parent. -/
theorem reverseEdge_internal (l r : List ℕ) (hl : l≠[]) (hr : r≠[]) :
    reverseEdge (l++r) l = r.reverse := by
  obtain ⟨k,t,rfl⟩ := List.exists_cons_of_ne_nil hr
  have h := SpineAddress.locate_side l t [] k (by simp)
  simp only [List.append_nil] at h
  simp [reverseEdge,h,hl]

/-- Step indices inside an attached subtree move with that subtree. -/
theorem reverseEdge_side (l r t : List ℕ) {k j : ℕ} (h : j≠k) :
    reverseEdge (l++k::r) (l++j::t) = r.reverse++j::t := by
  simp [reverseEdge,SpineAddress.locate_side l r (j::t) k (by simpa using h)]

/-- Reversing twice restores the complete incoming-step field index. -/
theorem reverseEdge_inverse (v w : List ℕ) : reverseEdge v.reverse (reverseEdge v w) = w := by
  obtain ⟨s,hs⟩ : ∃ s : SpineAddress v, s.word=w := ⟨_,SpineAddress.word_locate v w⟩
  subst w
  cases s with
  | below t => simp [SpineAddress.word,reverseEdge_below]
  | side l k r t h hn =>
    subst v
    change reverseEdge _ (reverseEdge (l++k::r) (l++t)) = l++t
    cases t with
    | nil =>
      simp only [List.append_nil]
      by_cases hl : l=[]
      · simp [hl,reverseEdge_nil]
      · rw [reverseEdge_internal _ _ hl (by simp),List.reverse_append,reverseEdge_internal _ _ (by simp) (by simpa),
          List.reverse_reverse]
    | cons j t =>
      have hne : j≠k := by simpa using hn
      rw [reverseEdge_side _ _ _ hne,show (l++k::r).reverse=r.reverse++k::l.reverse by simp [List.append_assoc],
        reverseEdge_side _ _ _ hne,List.reverse_reverse]

/-- The permutation of incoming directions induced by rerooting. -/
def reverseEdgeEquiv (v : List ℕ) : Equiv.Perm (List ℕ) where
  toFun := reverseEdge v
  invFun := reverseEdge v.reverse
  left_inv := reverseEdge_inverse v
  right_inv w := by simpa using reverseEdge_inverse v.reverse w

/-- Negation of a signed coordinate step. -/
def oppositeStep {d : ℕ} : Equiv.Perm (Dir d) where
  toFun a := (a.1,!a.2)
  invFun a := (a.1,!a.2)
  left_inv a := by simp
  right_inv a := by simp

/-- Negating the signed direction negates its lattice displacement. -/
theorem dirVec_oppositeStep {d : ℕ} (a : Dir d) : dirVec (oppositeStep a) = -dirVec a := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [oppositeStep,dirVec_eq_unit,dirVec_eq_neg_unit]

/-- On the old edge coordinates, change the external port and reverse only the internal spine directions. -/
def rerootStep {d : ℕ} (v : List ℕ) (src dst : Dir d) (w : List ℕ) : Equiv.Perm (Dir d) :=
  if w=v then Equiv.swap src dst else if w <+: v ∧ w≠[] then oppositeStep else Equiv.refl _

/-- Ordinary offspring and step fields after reversal at the owner of the distinguished port. -/
def rerootFields {d : ℕ} (v : List ℕ) (src dst : Dir d) (X : Ord.Sample d) : Ord.Sample d :=
  (fun w ↦ X.1 (reverseAddress v.reverse w),
   fun w ↦ let u := reverseEdge v.reverse w; rerootStep v src dst u (X.2 u))

/-- Each particle carries its entire offspring count to its new address. -/
theorem rerootFields_degree {d : ℕ} (v w : List ℕ) (s t : Dir d) (X : Ord.Sample d) :
    (rerootFields v s t X).1 (reverseAddress v w) = X.1 w := by simp [rerootFields,reverseAddress_inverse]

/-- The incoming step at its new address is exactly its prescribed port permutation. -/
theorem rerootFields_step {d : ℕ} (v w : List ℕ) (s t : Dir d) (X : Ord.Sample d) :
    (rerootFields v s t X).2 (reverseEdge v w) = rerootStep v s t w (X.2 w) := by
  simp [rerootFields,reverseEdge_inverse]

/-- Any permutation of the signed coordinate directions preserves the uniform lattice step law. -/
theorem stepPerm_preserving {d : ℕ} [NeZero d] (e : Equiv.Perm (Dir d)) :
    MeasurePreserving e (stepLaw d) (stepLaw d) := by
  refine ⟨measurable_of_countable e,Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _),
    show e ⁻¹' {b} = {e.symm b} by ext a; exact e.eq_symm_apply.symm,
    stepLaw_singleton,stepLaw_singleton]

/-- The change of root is measure preserving on the underlying ordinary product fields for each fixed path and ports. -/
theorem rerootFields_preserving {d : ℕ} [NeZero d] (p : CriticalOffspring) (v : List ℕ) (s t : Dir d) :
    MeasurePreserving (rerootFields v s t) (Ord.law p d) (Ord.law p d) := by
  have hD : MeasurePreserving (fun f : OffspringField ↦ fun w ↦ f (reverseAddress v.reverse w))
      (ordinaryLaw p) (ordinaryLaw p) :=
    ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (reverseAddressEquiv v).symm.injective⟩
  have hS : MeasurePreserving (fun f : StepField d ↦ fun w ↦ f (reverseEdge v.reverse w))
      (edgeStepLaw d) (edgeStepLaw d) :=
    ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (reverseEdgeEquiv v).symm.injective⟩
  have hP : MeasurePreserving (fun f : StepField d ↦ fun w ↦ rerootStep v s t w (f w))
      (edgeStepLaw d) (edgeStepLaw d) := by
    refine ⟨Measurable.of_eval (fun w ↦ (measurable_of_countable (rerootStep v s t w)).comp (measurable_pi_apply w)),?_⟩
    change (Measure.infinitePi fun _ : List ℕ ↦ stepLaw d).map _ = _
    rw [Measure.infinitePi_map_pi _ (fun w ↦ measurable_of_countable (rerootStep v s t w))]
    exact congrArg Measure.infinitePi (funext fun w ↦ (stepPerm_preserving (rerootStep v s t w)).map_eq)
  exact hD.prod (hS.comp hP)

end BRW.Simplified
