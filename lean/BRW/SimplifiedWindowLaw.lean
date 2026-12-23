module

public import BRW.SimplifiedWindowPairing

@[expose] public section

/-! Disintegration for a countable cut-edge code whose finite support varies
with the observation. Tests may be unbounded on the observation space. -/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified.Segment
variable {Ω O P : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
  [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P]

/-- Test the regular conditional law over any measurable event of observations. -/
theorem conditional_code_test (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} {code : Ω → P}
    (ho : Measurable obs) (hc : Measurable code) {F : O × P → ℝ≥0∞} (hF : Measurable F)
    {s : Set O} (hs : MeasurableSet s) :
    (∫⁻ o in s, (∫⁻ c, F (o,c) ∂condDistrib code obs μ o) ∂μ.map obs) =
      ∫⁻ x in obs ⁻¹' s, F (obs x,code x) ∂μ := by
  let ν := μ.map (fun x ↦ (obs x,code x))
  have hν : ν.fst = μ.map obs := Measure.fst_map_prodMk ho hc
  rw [condDistrib]
  change (∫⁻ o in s, (∫⁻ c, F (o,c) ∂ν.condKernel o) ∂μ.map obs) = _
  rw [← hν,Measure.setLIntegral_condKernel_univ_right hF hs,← lintegral_indicator (hs.prod MeasurableSet.univ)]
  rw [show ν = _ from rfl,lintegral_map (hF.indicator (hs.prod MeasurableSet.univ)) (ho.prodMk hc),
    ← lintegral_indicator (ho hs)]
  apply lintegral_congr; intro x; simp [Set.indicator_apply]

/-- Localized raw exchange for two nonnegative tests gives equality of the two
conditional integrals even when the cardinality of the window is unbounded. -/
theorem conditional_code_exchange (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} {code : Ω → P}
    (ho : Measurable obs) (hc : Measurable code) {F G : O × P → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hex : ∀ s : Set O, MeasurableSet s → (∫⁻ x in obs ⁻¹' s, F (obs x,code x) ∂μ) =
      ∫⁻ x in obs ⁻¹' s, G (obs x,code x) ∂μ) :
    ∀ᵐ o ∂μ.map obs, (∫⁻ c, F (o,c) ∂condDistrib code obs μ o) = ∫⁻ c, G (o,c) ∂condDistrib code obs μ o :=
  ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hF.lintegral_kernel_prod_right'.aemeasurable
    hG.lintegral_kernel_prod_right'.aemeasurable (fun s hs _ ↦ (conditional_code_test μ ho hc hF hs).trans
      ((hex s hs).trans (conditional_code_test μ ho hc hG hs).symm))

/-- A probability with countable state space and finite support integrates a
nonnegative test by its finite real atom table. -/
theorem finite_table_integral {C : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    (ν : Measure C) [IsProbabilityMeasure ν] (T : Finset C) (hs : ∀ᵐ c ∂ν, c ∈ T) (f : C → ℝ)
    (hf : ∀ c ∈ T, 0 ≤ f c) :
    (∫⁻ c, ENNReal.ofReal (f c) ∂ν) = ENNReal.ofReal (∑ c ∈ T, ν.real {c} * f c) := by
  simp only [measureReal_def]
  rw [lintegral_countable',tsum_eq_sum (s := T),ENNReal.ofReal_sum_of_nonneg
    (fun c hc ↦ mul_nonneg ENNReal.toReal_nonneg (hf c hc))]
  · apply sum_congr rfl; intro c _
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
  · intro c hc
    have hz : ν {c} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hc) (ae_iff.mp hs)
    simp [hz]

/-- Every positive atom of a conditional path table satisfies each full-measure code property. -/
theorem positive_atom_property {C : Type*} [MeasurableSpace C] (ν : Measure C) (F : C → Prop)
    (h : ∀ᵐ c ∂ν, F c) (c : C) (hc : 0 < ν.real {c}) : F c := by
  by_contra hn
  have hz : ν {c} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hn) (ae_iff.mp h)
  simp [measureReal_def,hz] at hc

namespace CodeWindow
variable {V E : Type*} (W : CodeWindow V E)

/-- The conductance-weighted boundary test for a single observed cut and candidate edge. -/
def redistribute (c : Finset (Finset V × E)) (A : Finset V) (e : E) : ℝ :=
  if e ∈ W.edges ∧ cutSign W.ends A e ≠ 0 then W.multiplicity c A / W.capacity A * W.c e else 0

/-- All boundary resampling tests are nonnegative. -/
theorem redistribute_nonneg (c : Finset (Finset V × E)) (A : Finset V) (e : E) : 0 ≤ W.redistribute c A e := by
  unfold redistribute
  split_ifs with h
  · exact mul_nonneg (div_nonneg (sum_nonneg (fun _ _ ↦ by split_ifs <;> norm_num))
      (sum_nonneg fun f hf ↦ by split_ifs <;> first | rfl | exact (W.positive _ hf).le)) (W.positive _ h.1).le
  · rfl

/-- Expected cut multiplicity is the sum of the observed cut-and-edge masses. -/
theorem average_multiplicity (q : Finset (Finset V × E) → ℝ) (A : Finset V) :
    (∑ c ∈ W.table, q c * W.multiplicity c A) = ∑ e ∈ W.edges, W.pairMass q A e := by
  simp only [multiplicity,pairMass,mul_sum]
  rw [sum_comm]

/-- Boundary sampling commutes with the finite conditional table. -/
theorem average_redistribute (q : Finset (Finset V × E) → ℝ) (A : Finset V) {e : E} (he : e ∈ W.edges) :
    (∑ c ∈ W.table, q c * W.redistribute c A e) =
      if cutSign W.ends A e = 0 then 0 else W.cutWeight q A * W.c e := by
  by_cases h : cutSign W.ends A e = 0
  · simp [redistribute,h]
  · simp only [redistribute,ite_eq_left (And.intro he h),ite_eq_right h,cutWeight,div_eq_mul_inv]
    rw [← W.average_multiplicity,sum_mul,sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring

/-- The reciprocal-cut quantity is the conditional mean of the actual sum in a record. -/
theorem reciprocal_eq_average (q : Finset (Finset V × E) → ℝ) :
    (∑ A ∈ W.sides, W.cutWeight q A) =
      ∑ c ∈ W.table, q c * ∑ A ∈ W.sides, W.multiplicity c A / W.capacity A := by
  simp only [cutWeight,← W.average_multiplicity,div_eq_mul_inv,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

/-- Outside the observed incident edges the conditional signed traversal is zero. -/
theorem signedCurrent_off_edges (q : Finset (Finset V × E) → ℝ) {e : E} (he : e ∉ W.edges) :
    W.signedCurrent q e = 0 := by
  have hz (A : Finset V) (c : Finset (Finset V × E)) (hc : c ∈ W.table) : (A,e) ∉ c :=
    fun h ↦ he (mem_product.mp ((mem_powerset.mp hc) h)).2
  simp only [signedCurrent,pairMass]
  apply sum_eq_zero; intro A _
  rw [sum_eq_zero (fun c hc ↦ by simp [hz A c hc]),zero_mul]

/-- Energy of the retained current on the entire labelled edge space. -/
theorem fullEnergy_current (q : Finset (Finset V × E) → ℝ) :
    (∑' e : E, ENNReal.ofReal ((W.signedCurrent q e)^2/W.c e)) =
      ENNReal.ofReal (W.localEnergy (W.signedCurrent q)) := by
  rw [tsum_eq_sum (s := W.edges) (fun e he ↦ by simp [W.signedCurrent_off_edges q he]),
    localEnergy,ENNReal.ofReal_sum_of_nonneg (fun e he ↦ div_nonneg (sq_nonneg _) (W.positive _ he).le)]

/-- Restricting any comparison current to the incident list costs at most its full energy. -/
theorem localEnergy_le_full (K : E → ℝ) :
    ENNReal.ofReal (W.localEnergy K) ≤ ∑' e : E, ENNReal.ofReal ((K e)^2/W.c e) := by
  rw [localEnergy,ENNReal.ofReal_sum_of_nonneg (fun e he ↦ div_nonneg (sq_nonneg _) (W.positive _ he).le)]
  exact ENNReal.sum_le_tsum W.edges

end CodeWindow
end BRW.Simplified.Segment
