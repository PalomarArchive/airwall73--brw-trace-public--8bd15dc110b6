module

public import BRW.SimplifiedDimerWeight
public import BRW.RecurrencePlanePrefixDensity
import all BRW.RecurrencePlanePrefixDensity

@[expose] public section

/-! The two-particle insertion in the dimer of Lemma 6.1. Its cylinder is
specified on actual ordinary offspring and directions. The old tree starts at
word [0,0]; its own entrance coordinate is unused. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Dimer
open BRW.Recurrence.PlaneCutPrefix (specified readAt)
open private field_mass restrict_readAt restrict_prod_map from BRW.RecurrencePlanePrefixDensity
open BRW.Ord (belowEdge)
variable {d : ℕ} [NeZero d]

/-- All k child slots at each of the two prepended particles. -/
def insertionSteps (k : ℕ) : Finset (List ℕ) :=
  (range k).image (fun j ↦ [j]) ∪ (range k).image (fun j ↦ [0,j])

/-- The extra external incidence uses slot one at its prescribed end of the dimer. -/
def exitSlot (upper : Bool) : List ℕ := if upper then [1] else [0,1]

/-- The siblings made sterile in this insertion. The marked exit is stopped
at the boundary, so its own offspring are unrestricted. -/
def sterileSlots (k : ℕ) (upper : Bool) : Finset (List ℕ) :=
  ((insertionSteps k).erase [0]).erase [0,0] |>.erase (exitSlot upper)

/-- Internal child steps have exactly the two displayed address forms. -/
theorem mem_insertionSteps {k : ℕ} {w : List ℕ} : w ∈ insertionSteps k ↔
    (∃ j < k, [j] = w) ∨ (∃ j < k, [0,j] = w) := by simp [insertionSteps]

/-- There are exactly 2k prescribed directions and 2k−3 sterile siblings. -/
theorem insertion_card (k : ℕ) (hk : 2 ≤ k) (upper : Bool) :
    (insertionSteps k).card = 2*k ∧ (sterileSlots k upper).card = 2*k-3 := by
  have hd : Disjoint ((range k).image (fun j ↦ [j])) ((range k).image (fun j ↦ [0,j])) := by
    apply Finset.disjoint_left.mpr
    rintro _ h h'
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,hj⟩ := mem_image.mp h'
    simp at hj
  have hcard : (insertionSteps k).card = 2*k := by
    rw [insertionSteps,card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
      card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).1),card_range]
    omega
  refine ⟨hcard,?_⟩
  have h0 : [0] ∈ insertionSteps k := mem_insertionSteps.mpr (.inl ⟨0,by omega,rfl⟩)
  have h00 : [0,0] ∈ (insertionSteps k).erase [0] :=
    mem_erase.mpr ⟨by decide,mem_insertionSteps.mpr (.inr ⟨0,by omega,rfl⟩)⟩
  have hout : exitSlot upper ∈ ((insertionSteps k).erase [0]).erase [0,0] := by
    cases upper <;> simp [exitSlot,mem_insertionSteps] <;> omega
  rw [sterileSlots,card_erase_of_mem hout,card_erase_of_mem h00,card_erase_of_mem h0,hcard]
  omega

/-- Parent degrees at the two new particles; all prescribed sibling degrees are zero. -/
def insertionDegrees (k : ℕ) (w : List ℕ) : ℕ := if w=[] ∨ w=[0] then k else 0

/-- Ordinary-tree event for the two prepended particles and their descendants outside the old subtree. -/
def insertionEvent (k : ℕ) (upper : Bool) (step : List ℕ → Dir d) : Set (Ord.Sample d) :=
  specified (insert [] (insert [0] (sterileSlots k upper))) (insertionDegrees k) ×ˢ
    specified (insertionSteps k) step

omit [NeZero d] in
/-- The insertion cylinder is measurable for any prescribed internal steps and exit direction. -/
theorem measurableSet_insertionEvent (k : ℕ) (upper : Bool) (step : List ℕ → Dir d) :
    MeasurableSet (insertionEvent k upper step) :=
  (MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ ↦ measurableSet_singleton _)).prod
    (MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ ↦ measurableSet_singleton _))

/-- Exact multiplier in the insertion, uniform over the port and the two choices of its attachment site. -/
def insertionFactor (p : CriticalOffspring) (d k : ℕ) : ℝ≥0∞ :=
  (p.μ k)^2 * (p.μ 0)^(2*k-3) * ((2*(d:ℝ≥0∞))⁻¹)^(2*k)

/-- The actual product probability of the inserted data is the factor δ in Lemma 6.1. -/
theorem insertion_mass (p : CriticalOffspring) (k : ℕ) (hk : 2 ≤ k) (upper : Bool) (step : List ℕ → Dir d) :
    Ord.law p d (insertionEvent k upper step) = insertionFactor p d k := by
  have hroot : [] ∉ sterileSlots k upper := by simp [sterileSlots,mem_insertionSteps]
  have hfirst : [0] ∉ sterileSlots k upper := by simp [sterileSlots]
  have hster (w : List ℕ) (hw : w ∈ sterileSlots k upper) : insertionDegrees k w = 0 :=
    ite_eq_right (fun h ↦ h.elim (fun h ↦ hroot (h ▸ hw)) (fun h ↦ hfirst (h ▸ hw)))
  obtain ⟨hstep,hcount⟩ := insertion_card k hk upper
  rw [Ord.law,insertionEvent,Measure.prod_prod,ordinaryLaw,edgeStepLaw,field_mass,field_mass]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),stepLaw_singleton,prod_const,hstep]
  rw [prod_insert (by simp [hroot]),prod_insert hfirst]
  rw [prod_congr rfl (fun w hw ↦ congrArg p.μ (hster w hw)),prod_const,hcount]
  simp [insertionFactor,insertionDegrees,pow_two,mul_assoc]

/-- The old ordinary tree is fresh on the insertion cylinder with exactly its original law.
The continuation uses the dummy root direction of the original sample at the empty word. -/
theorem insertion_subtree_law (p : CriticalOffspring) (k : ℕ) (hk : 2 ≤ k) (upper : Bool) (step : List ℕ → Dir d) :
    ((Ord.law p d).restrict (insertionEvent k upper step)).map (Ord.subtree [0,0]) =
      insertionFactor p d k • Ord.law p d := by
  let D := insert ([] : List ℕ) (insert [0] (sterileSlots k upper))
  let S := insertionSteps k
  have hd (w : List ℕ) : [0,0]++w ∉ D := by
    cases w <;> simp [D,sterileSlots,mem_insertionSteps]
  have hs (w : List ℕ) : belowEdge [0,0] w ∉ S := by
    cases w <;> simp [belowEdge,S,mem_insertionSteps]
  have hi : Function.Injective (belowEdge [0,0]) := by
    intro w v h
    cases w <;> cases v <;> simp_all [belowEdge]
  have hf := restrict_readAt p.μ.toMeasure D (insertionDegrees k) (List.append_right_injective [0,0]) hd
  have hg := restrict_readAt (stepLaw d) S step hi hs
  rw [← insertion_mass p k hk upper step]
  exact restrict_prod_map (Measurable.of_eval (fun _ ↦ measurable_pi_apply _))
    (Measurable.of_eval (fun _ ↦ measurable_pi_apply _)) hf hg

end BRW.Simplified.Dimer
