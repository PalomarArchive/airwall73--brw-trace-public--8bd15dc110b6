module

public import BRW.MergedGenealogy
public import BRW.OrdinaryStopping
import all BRW.OrdinaryStopping
import all BRW.ProofContactsGrowLinearly

@[expose] public section

/-! The finite-level product formula under the ordinary law. No
positivity of the finite history is required. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Tree

open private splitField_preserving from BRW.OrdinaryStopping
open private measurable_ordinaryReachesHeight from BRW.ProofContactsGrowLinearly

def survival (p : CriticalOffspring) (n : ℕ) := (ordinaryLaw p).real (ordinaryReachesHeight n)

theorem measurable_reach (n : ℕ) : MeasurableSet (ordinaryReachesHeight n) :=
  measurable_ordinaryReachesHeight n

variable (p : CriticalOffspring) (a : OffspringField) (j : ℕ)

private def splitAddress :
    (↥(parents a j) ⊕ (↥(tips a j) × Word)) → Word :=
  Sum.elim Subtype.val fun q ↦ q.1.val ++ q.2

private theorem split_inj : Function.Injective (splitAddress a j) := by
  have hl (u : ↥(tips a j)) : u.val.length = j := (mem_tips.mp u.property).1
  have he (i : ↥(parents a j)) (u : ↥(tips a j)) (v : Word) :
      i.val ≠ u.val ++ v := by
    intro h
    have ht := (mem_parents.mp i.property).1
    rw [h,List.length_append,hl] at ht
    omega
  rintro (i | ⟨u,v⟩) (l | ⟨w,t⟩) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (he i w t h).elim
  · exact (he l u v h.symm).elim
  · change u.val ++ v = w.val ++ t at h
    have hu : u = w := Subtype.ext (by
      have h' := congrArg (List.take j) h
      rw [List.take_append_of_le_length (hl u).ge, List.take_append_of_le_length (hl w).ge,
        List.take_of_length_le (hl u).le, List.take_of_length_le (hl w).le] at h'
      exact h')
    subst w
    rw [List.append_cancel_left h]

private theorem restart :
    MeasurePreserving (fun b : OffspringField ↦
      ((fun i : ↥(parents a j) ↦ b i.val), fun u : ↥(tips a j) ↦ fun v : Word ↦ b (u.val ++ v)))
      (ordinaryLaw p) ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod
        (BranchingProcess.fieldMeasure (ordinaryLaw p))) := by
  let e := MeasurableEquiv.curry (↥(tips a j)) Word ℕ
  have he : MeasurePreserving e (BranchingProcess.fieldMeasure p.μ.toMeasure)
      (BranchingProcess.fieldMeasure (ordinaryLaw p)) :=
    ⟨e.measurable,Measure.infinitePi_map_curry (fun _ _ ↦ p.μ.toMeasure)⟩
  exact ((MeasurePreserving.id _).prod he).comp
    (splitField_preserving p.μ.toMeasure _ (split_inj a j))

theorem die_mass (n : ℕ) :
    ordinaryLaw p (config a j \ ordinaryReachesHeight (j+n)) =
      ordinaryLaw p (config a j) *
        (ordinaryLaw p (ordinaryReachesHeight n)ᶜ)^(tips a j).card := by
  let I := ↥(parents a j)
  let U := ↥(tips a j)
  let A := {y : I → ℕ | ∀ i, y i = a i.val}
  let B : Set (U → OffspringField) := Set.pi (↑(univ : Finset U))
    fun _ ↦ (ordinaryReachesHeight n)ᶜ
  have hA : MeasurableSet A := by
    simp only [A,Set.ofPred_forall]
    exact .iInter fun _ ↦ measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hB : MeasurableSet B := .pi (univ : Finset U).countable_toSet
    fun _ _ ↦ (measurable_reach _).compl
  let f (b : OffspringField) :=
    ((fun i : I ↦ b i.val), fun u : U ↦ fun v : Word ↦ b (u.val ++ v))
  have ha (b : OffspringField) : (f b).1 ∈ A ↔ b ∈ config a j :=
    ⟨fun h ↦ mem_config.mpr fun w hw ↦ h ⟨w,hw⟩, fun h i ↦ mem_config.mp h _ i.property⟩
  have hh : config a j \ ordinaryReachesHeight (j+n) = f ⁻¹' (A ×ˢ B) := by
    ext b
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_prod, ha]
    refine and_congr_right fun hb ↦ ?_
    rw [reaches_after n hb]
    simp only [f,B,Set.mem_pi,Finset.mem_coe,Finset.mem_univ,true_implies,Set.mem_compl_iff,not_exists]
    rfl
  have hfirst : ordinaryLaw p (config a j) =
      BranchingProcess.fieldMeasure p.μ.toMeasure A := by
    have he : config a j = f ⁻¹' (A ×ˢ Set.univ) := by
      ext b
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true,ha]
    rw [he,(restart p a j).measure_preimage (hA.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod,measure_univ,mul_one]
  rw [hh, (restart p a j).measure_preimage (hA.prod hB).nullMeasurableSet,
    Measure.prod_prod, hfirst]
  congr 1
  rw [show B = _ from (rfl : B = Set.pi (↑(univ : Finset U))
      (fun _ ↦ (ordinaryReachesHeight n)ᶜ)),BranchingProcess.fieldMeasure,
    Measure.infinitePi_pi _ (fun _ _ ↦ (measurable_reach n).compl)]
  simp [U]

theorem survive_mass (n : ℕ) :
    (ordinaryLaw p).real (config a j ∩ ordinaryReachesHeight (j+n)) =
      (ordinaryLaw p).real (config a j) * (1 - (1 - survival p n)^(tips a j).card) := by
  have h := measureReal_inter_add_sdiff (μ := ordinaryLaw p) (s := config a j)
    (measurable_reach (j+n))
  have hh : (ordinaryLaw p).real (config a j \ ordinaryReachesHeight (j+n)) =
      (ordinaryLaw p).real (config a j) * (1 - survival p n)^(tips a j).card := by
    rw [survival, ← probReal_compl_eq_one_sub (measurable_reach n)]
    simp only [Measure.real, die_mass, ENNReal.toReal_mul, ENNReal.toReal_pow]
  rw [hh] at h
  linarith

end BRW.Merged.Tree
