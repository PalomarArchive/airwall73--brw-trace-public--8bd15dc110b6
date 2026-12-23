module

public import BRW.SimplifiedParticleTally

@[expose] public section

/-! The disjoint histories for one actual particle inspection. Its degree
and the directions into its children are observed. No direction below those
entrances and no offspring coordinate of any child has yet been read. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Exploration
open BRW.Five (avoids)

/-- A single response in the search has one direction for each actual child. -/
abbrev Response := (k : ℕ) × (Fin k → Dir 5)

/-- The actual response at the initial particle of a one-tree forest. -/
def readResponse (T : Fin 1 → Ord.Sample 5) : Response :=
  ⟨(T 0).1 [],fun j ↦ (T 0).2 [j.val]⟩

/-- The cylinder of a complete response, including its variable arity. -/
def responseEvent (a : Response) : Set (Fin 1 → Ord.Sample 5) := {T | readResponse T = a}

/-- Distinct offspring responses give disjoint cylinders. -/
theorem responseEvent_disjoint : Pairwise (fun a d ↦ Disjoint (responseEvent a) (responseEvent d)) :=
  fun _ _ h ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ h (h1.symm.trans h2)

/-- Every field configuration produces one finite response at the inspected particle. -/
theorem responseEvent_cover : (⋃ a : Response, responseEvent a) = Set.univ :=
  Set.eq_univ_of_forall fun T ↦ Set.mem_iUnion.mpr ⟨readResponse T,rfl⟩

/-- The degree of the processed parent and the known entrances of its k children. -/
def childFrontier (k : ℕ) : Frontier 1 k where
  roots j := (0,[j.val])
  degrees := {(0,[])}
  steps := univ.image (fun j : Fin k ↦ (0,[j.val]))
  degree_inj := by
    apply Subtype.val_injective.sumElim
    · rintro ⟨j,u⟩ ⟨i,v⟩ h
      have hw : j.val :: u = i.val :: v := congrArg Prod.snd h
      obtain ⟨h1,h2⟩ := List.cons.inj hw
      exact Prod.ext (Fin.ext h1) h2
    · intro a j h
      have he : a.val = (0,[]) := mem_singleton.mp a.property
      have := congrArg Prod.snd (he.symm.trans h)
      simp at this
  step_inj := by
    apply Subtype.val_injective.sumElim
    · rintro ⟨j,i,u⟩ ⟨j',i',v⟩ h
      have hw : j.val :: i :: u = j'.val :: i' :: v := congrArg Prod.snd h
      obtain ⟨hj,hw'⟩ := List.cons.inj hw
      obtain ⟨hi,hu⟩ := List.cons.inj hw'
      exact Prod.ext (Fin.ext hj) (Prod.ext hi hu)
    · intro a j h
      obtain ⟨i,_,he⟩ := mem_image.mp a.property
      have := congrArg Prod.snd (he.trans h)
      simp at this

/-- Conditions on the read coordinates for a specified offspring response. -/
def responseValues (a : Response) : Set (((childFrontier a.1).degrees → ℕ) × ((childFrontier a.1).steps → Dir 5)) :=
  {h | h.1 ⟨(0,[]),mem_singleton_self _⟩ = a.1 ∧
    ∀ j : Fin a.1, h.2 ⟨(0,[j.val]),mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩ = a.2 j}

/-- The full response event uses only the coordinates in its certified frontier history. -/
theorem responseEvent_history (a : Response) : responseEvent a = history (childFrontier a.1) ⁻¹' responseValues a := by
  ext T
  obtain ⟨k,d⟩ := a
  change (⟨(T 0).1 [],fun i ↦ (T 0).2 [i.val]⟩ : Response) = ⟨k,d⟩ ↔
    (T 0).1 [] = k ∧ ∀ j : Fin k, (T 0).2 [j.val] = d j
  constructor
  · rintro ⟨⟩
    exact ⟨rfl,fun _ ↦ rfl⟩
  · rintro ⟨rfl,h⟩
    exact congrArg (Sigma.mk _) (funext h)

/-- The partition into response cylinders is measurable. -/
theorem measurableSet_responseEvent (p : CriticalOffspring) (a : Response) : MeasurableSet (responseEvent a) := by
  rw [responseEvent_history]
  exact (measurable_fst.comp (frontier_preserving p (childFrontier a.1)).measurable)
    (Set.to_countable (responseValues a)).measurableSet

/-- The restart identity for a nonnegative test on all descendants of one response.
This is the conditional law on the same ordinary sample, also for zero-mass cylinders. -/
theorem response_lintegral (p : CriticalOffspring) (a : Response) (g : Descendants a.1 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ T in responseEvent a, g (pendingFields (childFrontier a.1) T) ∂forestLaw p 1) =
      forestLaw p 1 (responseEvent a) * ∫⁻ T, g (freshFields T) ∂forestLaw p a.1 := by
  let F := childFrontier a.1
  let μ := forestLaw p 1
  let ν := forestLaw p a.1
  have hm : Measurable (pendingFields F) := measurable_snd.comp (frontier_preserving p F).measurable
  have hf := (freshFields_preserving p a.1).measurable
  have he : (μ.restrict (responseEvent a)).map (pendingFields F) =
      μ (responseEvent a) • (ν.map freshFields) := by
    ext B hB
    rw [Measure.map_apply hm hB,Measure.restrict_apply (hm hB),Measure.smul_apply,smul_eq_mul,Measure.map_apply hf hB]
    rw [Set.inter_comm,responseEvent_history]
    exact frontier_restart p F (Set.to_countable (responseValues a)).measurableSet hB
  rw [← lintegral_map hg hm,he,lintegral_smul_measure,lintegral_map hg hf,smul_eq_mul]

/-- Incoming root labels can be discarded without altering any statistic of a remaining tree. -/
theorem treeTally_asTrees {n : ℕ} (T : Fin n → Ord.Sample 5) (i : Fin n) (Q : Finset (Site 5)) (b e x : Site 5) :
    treeTally Q b e x (asTrees (freshFields T) i) = treeTally Q b e x (T i) := by
  have hp : position x (asTrees (freshFields T) i).2 = position x (T i).2 := funext (position_asTrees T i x)
  have ho : (asTrees (freshFields T) i).1 = (T i).1 := rfl
  apply Tally.ext
  · rfl
  · simp only [treeTally,Ord.visits,ho,hp]
  · apply Bool.eq_iff_iff.mpr
    simp only [treeTally,decide_eq_true_eq,avoids,Set.mem_ofPred_eq,ho,hp]
    exact ⟨fun h ↦ decide_eq_true h,fun h ↦ of_decide_eq_true h⟩

end BRW.Simplified.Exploration
