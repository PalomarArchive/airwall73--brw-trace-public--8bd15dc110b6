module

public import BRW.SimplifiedDimerConfigurationSum
import all BRW.RecurrencePlanePrefixDensity

@[expose] public section

/-! The ordinary branching law at the first exits of a realized dimer
configuration. The incoming edge of each exit was read when matching its
prescribed bond. Every offspring coordinate and every strict descendant
step at each of the labelled exits remains independent. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
open BRW.Recurrence.PlaneCutPrefix (specified readAt)
open private restrict_readAt restrict_prod_map from BRW.RecurrencePlanePrefixDensity
variable {d : ℕ} [NeZero d]

/-- Two first exits along comparable addresses must coincide. -/
theorem exits_antichain {a x : Site d} {X : Ord.Sample d} {u v : List ℕ}
    (hu : u∈exits a x X) (hv : v∈exits a x X) (hp : u <+: v) : u=v := by
  by_contra hn
  exact hu.2.2.1 (hv.2.2.2 _ hp hn)

/-- Addresses below different labelled first exits never coincide. -/
theorem exit_descendants_injective {a : Site d} {P : ℕ → Port a} {I : Finset ℕ} {j : ℕ}
    {g : ↥(I.erase j) → List ℕ} {X : Ord.Sample d} (hx : Fits P I j g X) :
    Function.Injective (fun u : ↥(I.erase j) × List ℕ ↦ g u.1 ++ u.2) := by
  have he i : g i∈exits a (P j).inside X := hx.2.1 ▸ Set.mem_range_self i
  rintro ⟨i,u⟩ ⟨k,v⟩ hh
  change g i++u=g k++v at hh
  have hc := List.prefix_or_prefix_of_prefix (List.prefix_append (g i) u)
    (show g k <+: g i++u by rw [hh]; exact List.prefix_append ..)
  have hik : i=k := hx.1 (hc.elim (exits_antichain (he _) (he _)) (fun h ↦ (exits_antichain (he _) (he _) h).symm))
  subst k
  exact Prod.ext rfl (List.append_right_injective _ hh)

/-- Simultaneously read all offspring and all strict descendant steps at the labelled exits from this very sample. -/
def readExitForest {L : Type} (g : L → List ℕ) (X : Ord.Sample d) :
    ((L × List ℕ) → ℕ) × ((L × ℕ × List ℕ) → Dir d) :=
  (fun u ↦ X.1 (g u.1++u.2),fun u ↦ X.2 (g u.1++u.2.1::u.2.2))

/-- The child fields on the original sample, conditional on any realized cylinder, have the full product law, including at distinct exits on the same lattice bond. -/
theorem stopped_descendants_law (p : CriticalOffspring) {a : Site d} {P : ℕ → Port a} {I : Finset ℕ} {j : ℕ}
    {g : ↥(I.erase j) → List ℕ} {V : Finset (List ℕ)} {c : StoppedFields d V g} (hc : Realized P I j g V c) :
    ((Ord.law p d).restrict (stoppedCylinder c)).map (readExitForest g) =
      Ord.law p d (stoppedCylinder c) • ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod (BranchingProcess.fieldMeasure (stepLaw d))) := by
  obtain ⟨X,_,hV,hf⟩ := hc
  let L := ↥(I.erase j)
  let degrees (u : L × List ℕ) := g u.1 ++ u.2
  let child (u : L × ℕ × List ℕ) : L × List ℕ := (u.1,u.2.1::u.2.2)
  let steps := degrees ∘ child
  have hi : Function.Injective degrees := exit_descendants_injective hf
  have hs : Function.Injective child := by rintro ⟨i,k,u⟩ ⟨s,b,v⟩ h; simpa [child] using h
  have hex i : g i∈exits a (P j).inside X := hf.2.1 ▸ Set.mem_range_self i
  have hdeg (u : L × List ℕ) : degrees u∉V := by
    intro h
    have hv : degrees u∈interior a (P j).inside X := hV ▸ h
    exact (hex u.1).2.2.1 (hv.2 (g u.1) (List.prefix_append ..))
  have hstep (u : L × ℕ × List ℕ) : steps u∉stoppedSteps V g := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hdeg _ (mem_of_mem_erase h)
    · obtain ⟨b,_,hh⟩ := mem_image.mp h
      have he : degrees (b,[]) = degrees (child u) := by simpa [degrees,steps] using hh
      have hne := congrArg Prod.snd (hi he)
      simp [child] at hne
  have h1 := restrict_readAt p.μ.toMeasure V (fun w ↦ if h : w∈V then c.1 ⟨w,h⟩ else 0) hi hdeg
  have h2 := restrict_readAt (stepLaw d) (stoppedSteps V g) (fun w ↦ if h : w∈stoppedSteps V g then c.2 ⟨w,h⟩ else default) (hi.comp hs) hstep
  rw [stoppedCylinder_eq]
  exact restrict_prod_map (Measurable.of_eval (fun _ ↦ measurable_pi_apply _)) (Measurable.of_eval (fun _ ↦ measurable_pi_apply _)) h1 h2

/-- Joint mass of a fixed labelled interior and any measurable event of all the subtrees at its physical exits. -/
theorem stopped_descendants_event (p : CriticalOffspring) {a : Site d} {P : ℕ → Port a} {I : Finset ℕ} {j : ℕ}
    {g : ↥(I.erase j) → List ℕ} {V : Finset (List ℕ)} {c : StoppedFields d V g} (hc : Realized P I j g V c)
    {B : Set (((↥(I.erase j) × List ℕ) → ℕ) × ((↥(I.erase j) × ℕ × List ℕ) → Dir d))} (hB : MeasurableSet B) :
    Ord.law p d (readExitForest g ⁻¹' B ∩ stoppedCylinder c) = Ord.law p d (stoppedCylinder c) *
      (BranchingProcess.fieldMeasure p.μ.toMeasure).prod (BranchingProcess.fieldMeasure (stepLaw d)) B := by
  have hm : Measurable (readExitForest (d := d) g) := (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  have h := congrArg (fun μ ↦ μ B) (stopped_descendants_law p hc)
  simpa [Measure.map_apply hm hB,Measure.restrict_apply (hm hB),Measure.smul_apply,smul_eq_mul] using h

end BRW.Simplified.Dimer
