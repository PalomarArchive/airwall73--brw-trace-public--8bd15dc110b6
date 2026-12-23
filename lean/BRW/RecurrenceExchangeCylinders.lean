module

public import BRW.RecurrencePairExchange

@[expose] public section

/-! A determining class for Proposition 5.6 on the actual marked law.
The unresolved assertion compares two probabilities on a finite list of
public queries, for a single side and two specified edge labels. -/

noncomputable section
open MeasureTheory MeasurableSpace LatticeProb
open scoped ENNReal

namespace BRW.Recurrence

/-- Finite intersections of tests on individual fields of the public record. -/
inductive PublicCylinder {d : ℕ} : Set (PublicData d) → Prop where
  | univ : PublicCylinder Set.univ
  | name (x : Site d) (i : ℕ) (s : Set (Unit ⊕ Name)) (hs : MeasurableSet s) :
      PublicCylinder {q | q.1 x i ∈ s}
  | fixed (a b : Site d × ℕ) (s : Set Bool) :
      PublicCylinder {q | q.2.1 a b ∈ s}
  | rootName (s : Set Name) (hs : MeasurableSet s) :
      PublicCylinder {q | q.2.2.1 ∈ s}
  | rootMark (s : Set Bool) : PublicCylinder {q | q.2.2.2 ∈ s}
  | inter {s t} : PublicCylinder s → PublicCylinder t → PublicCylinder (s ∩ t)

namespace PublicCylinder
variable {d : ℕ}

theorem measurable {s : Set (PublicData d)} (hs : PublicCylinder s) : MeasurableSet s := by
  induction hs with
  | univ => exact MeasurableSet.univ
  | name x i s hs => exact ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_fst)) hs
  | fixed a b s => exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
        (measurable_fst.comp measurable_snd))) MeasurableSet.of_discrete
  | rootName s hs => exact (measurable_fst.comp (measurable_snd.comp measurable_snd)) hs
  | rootMark s => exact (measurable_snd.comp (measurable_snd.comp measurable_snd)) MeasurableSet.of_discrete
  | inter _ _ h₁ h₂ => exact h₁.inter h₂

theorem generates :
    generateFrom {s : Set (PublicData d) | PublicCylinder s} =
      (inferInstance : MeasurableSpace (PublicData d)) := by
  let original : MeasurableSpace (PublicData d) := inferInstance
  let m := generateFrom {s : Set (PublicData d) | PublicCylinder s}
  apply le_antisymm (generateFrom_le fun _ hs ↦ PublicCylinder.measurable hs)
  have hn (x : Site d) (i : ℕ) : Measurable[m] (fun q : PublicData d ↦ q.1 x i) :=
    fun s hs ↦ measurableSet_generateFrom (PublicCylinder.name x i s hs)
  have hf (a b : Site d × ℕ) : Measurable[m] (fun q : PublicData d ↦ q.2.1 a b) :=
    fun s _ ↦ measurableSet_generateFrom (PublicCylinder.fixed a b s)
  have hr : Measurable[m] (fun q : PublicData d ↦ q.2.2.1) :=
    fun s hs ↦ measurableSet_generateFrom (PublicCylinder.rootName s hs)
  have hb : Measurable[m] (fun q : PublicData d ↦ q.2.2.2) :=
    fun s _ ↦ measurableSet_generateFrom (PublicCylinder.rootMark s)
  have hid : Measurable[m, original] (id : PublicData d → PublicData d) :=
    (measurable_pi_iff.mpr fun x ↦ measurable_pi_iff.mpr (hn x)).prodMk
      ((measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr (hf a)).prodMk (hr.prodMk hb))
  exact fun s hs ↦ hid hs

end PublicCylinder

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

/-- Open probabilistic input from the finite marked prefix and switch in
Steps 1–4. There is no test-function integral or sum over cuts here. -/
def CutPairCylinderBalance : Prop :=
  ∀ (A : Finset ℕ) (e f : ℕ), e < f → ∀ s : Set (PublicData d), PublicCylinder s →
    markedLaw p d ((fun z ↦ observe z W) ⁻¹' s ∩ cutPairEvent W A e f) =
    markedLaw p d ((fun z ↦ observe z W) ⁻¹' s ∩ cutPairEvent W A f e)

theorem publicUniformExchange_iff_cutPairCylinderBalance :
    PublicUniformExchange W (gamma W) ↔ CutPairCylinderBalance W := by
  rw [publicUniformExchange_iff_cutPairLaw]
  constructor
  · intro h A e f _ s hs
    simpa only [← cutPairLaw_apply W _ _ _ hs.measurable] using
      congrArg (fun μ : Measure (PublicData d) ↦ μ s) (h A e f)
  · intro h A e f
    have for_lt (i j : ℕ) (hij : i < j) : cutPairLaw W A i j = cutPairLaw W A j i := by
      have eq (s : Set (PublicData d)) (hs : PublicCylinder s) :
          cutPairLaw W A i j s = cutPairLaw W A j i s := by
        rw [cutPairLaw_apply W _ _ _ hs.measurable, cutPairLaw_apply W _ _ _ hs.measurable]
        exact h A i j hij s hs
      exact ext_of_generate_finite {s | PublicCylinder s} PublicCylinder.generates.symm
        (fun _ hs _ ht _ ↦ hs.inter ht) eq (eq _ .univ)
    rcases lt_trichotomy e f with hlt | rfl | hgt
    · exact for_lt _ _ hlt
    · rfl
    · exact (for_lt _ _ hgt).symm

end BRW.Recurrence

#print axioms BRW.Recurrence.publicUniformExchange_iff_cutPairCylinderBalance
