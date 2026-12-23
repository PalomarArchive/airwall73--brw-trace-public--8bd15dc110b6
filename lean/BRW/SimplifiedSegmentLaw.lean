module

public import BRW.SimplifiedSegment
public import Mathlib.Probability.Kernel.CondDistrib
import all BRW.SimplifiedSegment

@[expose] public section

/-! Regular conditional probabilities for a finite code of the retained
ray segment. Localized exchange is tested on the original joint sample. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified.Segment
variable {Ω O P V A E : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
  [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P] [Fintype P]

/-- Probability assigned to the observed finite path code by disintegration. -/
def pathLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (obs : Ω → O) (code : Ω → P) (o : O) (i : P) : ℝ :=
  (condDistrib code obs μ o).real {i}

/-- The conditional path table is a probability vector at each observation. -/
theorem pathLaw_prob (μ : Measure Ω) [IsProbabilityMeasure μ] (obs : Ω → O) (code : Ω → P) (o : O) :
    (∀ i, 0 ≤ pathLaw μ obs code o i) ∧ ∑ i, pathLaw μ obs code o i = 1 := by
  exact ⟨fun _ ↦ ENNReal.toReal_nonneg,by simp [pathLaw]⟩

/-- Integrating a finite path table over an observation event reproduces
the original path experiment, for each measurable nonnegative joint test. -/
theorem pathLaw_test (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} {code : Ω → P}
    (ho : Measurable obs) (hp : Measurable code) (F : O × P → ℝ)
    (hm : Measurable F) (hF : ∀ q, 0 ≤ F q) {s : Set O} (hs : MeasurableSet s) :
    (∫⁻ o in s, ENNReal.ofReal (∑ i, pathLaw μ obs code o i * F (o,i)) ∂μ.map obs) =
      ∫⁻ x in obs ⁻¹' s, ENNReal.ofReal (F (obs x,code x)) ∂μ := by
  let ν := μ.map (fun x ↦ (obs x,code x))
  let f (v : O × P) := ENNReal.ofReal (F v)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hm
  have hν : ν.fst = μ.map obs := Measure.fst_map_prodMk ho hp
  have hk (o) : ENNReal.ofReal (∑ i, pathLaw μ obs code o i * F (o,i)) = ∫⁻ i, f (o,i) ∂ν.condKernel o := by
    rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg ((pathLaw_prob μ obs code o).1 i) (hF _))]
    apply sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul ((pathLaw_prob μ obs code o).1 i),pathLaw,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [condDistrib,mul_comm]
  simp_rw [hk]
  rw [← hν, Measure.setLIntegral_condKernel_univ_right hf hs, ← lintegral_indicator (hs.prod MeasurableSet.univ)]
  rw [show ν = _ from rfl,lintegral_map ((hf.indicator (hs.prod MeasurableSet.univ))) (ho.prodMk hp),
    ← lintegral_indicator (ho hs)]
  apply lintegral_congr
  intro x
  simp [Set.indicator_apply,f]

variable [Fintype A] [Fintype E]

omit [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P] [Fintype A] in
/-- Conditional redistribution is linear in the path table, including for
parallel edges and a path with several marked cuts. -/
theorem boundaryMass_average (W : Window V A E) (r : P → Path W) (q : P → ℝ) (a : A) (e : E) :
    (∑ i, q i * boundaryMass W (fun j ↦ if j=i then 1 else 0) r a e) = boundaryMass W q r a e := by
  unfold boundaryMass cutMass cutEdgeMass
  split_ifs with hz
  · simp
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq',mem_univ,ite_true,div_eq_mul_inv,mul_assoc]
    simp_rw [← mul_assoc,← sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm]

open private quotient_nonneg from BRW.SimplifiedSegment

/-- For a measurable finite coding of the localized random tree, raw exchange
on observation events gives both segment bounds for the actual conditional
law, simultaneously for all unit-flux competitors. -/
theorem sandwich_of_observed_code (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} {code : Ω → P}
    (ho : Measurable obs) (hp : Measurable code) (W : O → Window V A E) (r : ∀ o, P → Path (W o))
    (hl : ∀ a e, Measurable (fun v : O × P ↦ pathSum (W v.1) (r v.1 v.2)
      (fun b f ↦ if a=b ∧ e=f then 1 else 0)))
    (hr : ∀ a e, Measurable (fun v : O × P ↦ boundaryMass (W v.1) (fun j ↦ if j=v.2 then 1 else 0) (r v.1) a e))
    (hex : ∀ a e (s : Set O), MeasurableSet s →
      (∫⁻ x in obs ⁻¹' s, ENNReal.ofReal (pathSum (W (obs x)) (r (obs x) (code x))
        (fun b f ↦ if a=b ∧ e=f then 1 else 0)) ∂μ) =
      ∫⁻ x in obs ⁻¹' s, ENNReal.ofReal (boundaryMass (W (obs x)) (fun j ↦ if j=code x then 1 else 0) (r (obs x)) a e) ∂μ) :
    ∀ᵐ o ∂μ.map obs, ∀ K : E → ℝ, (∀ a, flux (W o) a K = 1) →
      energy (W o) (current (W o) (pathLaw μ obs code o) (r o)) ≤ reciprocalMean (W o) (pathLaw μ obs code o) (r o) ∧
        reciprocalMean (W o) (pathLaw μ obs code o) (r o) ≤ energy (W o) K := by
  let q := pathLaw μ obs code
  let L a e (v : O × P) := pathSum (W v.1) (r v.1 v.2) (fun b f ↦ if a=b ∧ e=f then 1 else 0)
  let B a e (v : O × P) := boundaryMass (W v.1) (fun j ↦ if j=v.2 then 1 else 0) (r v.1) a e
  have hL a e v : 0 ≤ L a e v := sum_nonneg fun j _ ↦ by
    cases (r v.1 v.2).mark j <;> simp [apply_ite]
  have hB a e v : 0 ≤ B a e v := by
    dsimp only [B,boundaryMass]
    split_ifs
    · rfl
    · exact mul_nonneg (quotient_nonneg _ _ _ (fun _ ↦ by split_ifs <;> norm_num) _) ((W v.1).conductance_pos e).le
  have hq i : Measurable (fun o ↦ q o i) := (Kernel.measurable_coe _ (measurableSet_singleton i)).ennreal_toReal
  have hm (f : O × P → ℝ) (hf : Measurable f) : Measurable (fun o ↦ ENNReal.ofReal (∑ i, q o i * f (o,i))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦ (hq i).mul (hf.comp (measurable_id.prodMk measurable_const)))
  have eqB (a e o) : boundaryMass (W o) (q o) (r o) a e = ∑ i, q o i * B a e (o,i) :=
    (boundaryMass_average (W o) (r o) (q o) a e).symm
  apply sandwich_ae_of_exchange (μ.map obs) W q r (ae_of_all _ (pathLaw_prob μ obs code))
    (fun a e ↦ (hm (L a e) (hl a e)).aemeasurable)
  · intro a e
    simp_rw [eqB]
    exact (hm (B a e) (hr a e)).aemeasurable
  · intro a e s hs
    simp_rw [eqB]
    exact (pathLaw_test μ ho hp (L a e) (hl a e) (hL a e) hs).trans
      ((hex a e s hs).trans (pathLaw_test μ ho hp (B a e) (hr a e) (hB a e) hs).symm)

end BRW.Simplified.Segment
