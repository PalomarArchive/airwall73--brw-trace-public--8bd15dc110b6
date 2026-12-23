module

public import BRW.SimplifiedWindowLaw

@[expose] public section

/-! Lemma 3.1 on varying windows. The exchange assumption is tested on the
original joint sample. Disintegration and the two deterministic code identities
produce both energy inequalities on one event for all competitors. -/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace BRW.Simplified.Segment
variable {V E Ω O : Type*} [Countable V] [Countable E] [MeasurableSpace Ω] [MeasurableSpace O]

/-- A measurable, finite, observation-dependent summation domain, with measurable summands. -/
theorem measurable_window_sum {ι X : Type*} [Countable ι] [MeasurableSpace X] (S : X → Finset ι)
    (f : X → ι → ℝ) (hs : Measurable S) (hf : ∀ i, Measurable (f · i)) :
    Measurable (fun x ↦ ∑ i ∈ S x, f x i) := by
  have hm : Measurable (fun q : X × Finset ι ↦ ∑ i ∈ q.2, f q.1 i) :=
    measurable_from_prod_countable_left fun t ↦ Finset.measurable_sum t fun i _ ↦ hf i
  exact hm.comp (measurable_id.prodMk hs)

/-- Observable edge lists, conductances and cut signs suffice to measure every
raw boundary-redistribution test on the varying window. -/
theorem measurable_redistribute (W : O → CodeWindow V E) (A : Finset V) (e : E)
    (hE : Measurable (fun o ↦ (W o).edges)) (hc : ∀ i, Measurable (fun o ↦ (W o).c i))
    (hsg : ∀ B i, Measurable (fun o ↦ cutSign (W o).ends B i)) :
    Measurable (fun z : O × Finset (Finset V × E) ↦ (W z.1).redistribute z.2 A e) := by
  apply measurable_from_prod_countable_left
  intro c
  have hm : Measurable (fun o ↦ (W o).multiplicity c A) :=
    measurable_window_sum _ _ hE (fun _ ↦ measurable_const)
  have hk : Measurable (fun o ↦ (W o).capacity A) := measurable_window_sum _ _ hE
    (fun i ↦ Measurable.ite ((hsg A i) (measurableSet_singleton 0)) measurable_const (hc i))
  exact Measurable.ite ((hE (measurableSet_mem_finset e)).inter
    ((hsg A e) (measurableSet_singleton 0)).compl) ((hm.div hk).mul (hc e)) measurable_const

/-- The finite support and sample flux conditions are measurable in the observation and code. -/
theorem measurableSet_window_flux (W : O → CodeWindow V E)
    (hS : Measurable (fun o ↦ (W o).sides)) (hE : Measurable (fun o ↦ (W o).edges))
    (hsg : ∀ A e, Measurable (fun o ↦ cutSign (W o).ends A e)) :
    MeasurableSet {q : O × Finset (Finset V × E) | q.2 ∈ (W q.1).table ∧
      ∀ A ∈ (W q.1).sides, codeFlux (W q.1).ends q.2 A ≤ 1} := by
  apply Measurable.setOf
  apply measurable_from_prod_countable_left; intro c
  apply measurableSet_setOfPred.mp
  have ht : Measurable (fun o ↦ (W o).table) := (measurable_of_countable
    (fun p : Finset (Finset V) × Finset E ↦ (p.1 ×ˢ p.2).powerset)).comp (hS.prodMk hE)
  apply (ht (measurableSet_mem_finset c)).inter
  change MeasurableSet {o | ∀ A ∈ (W o).sides, codeFlux (W o).ends c A ≤ 1}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro A
  have hg : MeasurableSet {o | codeFlux (W o).ends c A ≤ 1} :=
    measurableSet_le (Finset.measurable_sum c (fun i _ ↦ (hsg i.1 i.2).mul (hsg A i.2))) measurable_const
  rw [show {o | A ∈ (W o).sides → codeFlux (W o).ends c A ≤ 1} =
      {o | A ∈ (W o).sides}ᶜ ∪ {o | codeFlux (W o).ends c A ≤ 1} by ext o; simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_ofPred_eq]; tauto]
  exact (hS (measurableSet_mem_finset A)).compl.union hg

/-- The full-space energy sandwich with the conditional code law on the actual varying window.
The two sample conditions concern its finite support and signed endpoint flux. A retained tree
ray supplies them by deletion and telescoping; raw exchange is the localized manuscript identity. -/
theorem observed_segment_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O}
    {code : Ω → Finset (Finset V × E)} (ho : Measurable obs) (hcode : Measurable code) (W : O → CodeWindow V E)
    (hS : Measurable (fun o ↦ (W o).sides)) (hE : Measurable (fun o ↦ (W o).edges))
    (hc : ∀ i, Measurable (fun o ↦ (W o).c i)) (hsg : ∀ A i, Measurable (fun o ↦ cutSign (W o).ends A i))
    (hgeom : ∀ᵐ x ∂μ, code x ∈ (W (obs x)).table ∧
      ∀ A ∈ (W (obs x)).sides, codeFlux (W (obs x)).ends (code x) A ≤ 1)
    (hex : ∀ (A : Finset V) (e : E) (s : Set O), MeasurableSet s →
      (∫⁻ x in obs ⁻¹' s, ENNReal.ofReal (if (A,e) ∈ code x then 1 else 0) ∂μ) =
        ∫⁻ x in obs ⁻¹' s, ENNReal.ofReal ((W (obs x)).redistribute (code x) A e) ∂μ) :
    ∀ᵐ o ∂μ.map obs, let w := W o
      let q := fun c ↦ (condDistrib code obs μ o).real {c}
      ∀ K : E → ℝ, (∀ A ∈ w.sides, w.signedFlux A K = 1) →
        (∑' e, ENNReal.ofReal ((w.signedCurrent q e)^2/w.c e)) ≤ ENNReal.ofReal (∑ A ∈ w.sides, w.cutWeight q A) ∧
        ENNReal.ofReal (∑ A ∈ w.sides, w.cutWeight q A) ≤ ∑' e, ENNReal.ofReal ((K e)^2/w.c e) := by
  let L (A : Finset V) (e : E) (z : O × Finset (Finset V × E)) : ℝ := if (A,e) ∈ z.2 then 1 else 0
  let G (A : Finset V) (e : E) (z : O × Finset (Finset V × E)) := (W z.1).redistribute z.2 A e
  have hco : ∀ᵐ o ∂μ.map obs, ∀ A e,
      (∫⁻ c, ENNReal.ofReal (L A e (o,c)) ∂condDistrib code obs μ o) =
        ∫⁻ c, ENNReal.ofReal (G A e (o,c)) ∂condDistrib code obs μ o := by
    apply ae_all_iff.mpr; intro A; apply ae_all_iff.mpr; intro e
    apply conditional_code_exchange μ ho hcode (F := fun z ↦ ENNReal.ofReal (L A e z))
      (G := fun z ↦ ENNReal.ofReal (G A e z)) _ _ (hex A e)
    · exact ENNReal.measurable_ofReal.comp ((measurable_of_countable
        (fun c : Finset (Finset V × E) ↦ if (A,e) ∈ c then (1:ℝ) else 0)).comp measurable_snd)
    · exact ENNReal.measurable_ofReal.comp (measurable_redistribute W A e hE hc hsg)
  let good (z : O × Finset (Finset V × E)) := z.2 ∈ (W z.1).table ∧ ∀ A ∈ (W z.1).sides, codeFlux (W z.1).ends z.2 A ≤ 1
  have hgood : ∀ᵐ o ∂μ.map obs, ∀ᵐ c ∂condDistrib code obs μ o, good (o,c) := by
    apply Measure.ae_ae_of_ae_compProd (p := good)
    rw [compProd_map_condDistrib ho.aemeasurable hcode.aemeasurable]
    exact (ae_map_iff (ho.prodMk hcode).aemeasurable (measurableSet_window_flux W hS hE hsg)).mpr hgeom
  filter_upwards [hco,hgood] with o hgo hg
  let w := W o
  let ν := condDistrib code obs μ o
  let q := fun c ↦ ν.real {c}
  have hs : ∀ᵐ c ∂ν, c ∈ w.table := hg.mono fun _ h ↦ h.1
  have hprob : ∑ c ∈ w.table, q c = 1 := by
    have h := finite_table_integral ν w.table hs (fun _ ↦ (1:ℝ)) (by intros; norm_num)
    have hs0 : 0 ≤ ∑ c ∈ w.table, q c := sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    simp only [mul_one,ENNReal.ofReal_one,lintegral_const,measure_univ] at h
    exact (ENNReal.toReal_ofReal hs0).symm.trans ((congrArg ENNReal.toReal h).symm.trans ENNReal.toReal_one)
  have hmass (A : Finset V) (e : E) (he : e ∈ w.edges) :
      w.pairMass q A e = if cutSign w.ends A e = 0 then 0 else w.cutWeight q A * w.c e := by
    have hL (c) : 0 ≤ L A e (o,c) := by dsimp [L]; split_ifs <;> norm_num
    have hR (c) : 0 ≤ G A e (o,c) := w.redistribute_nonneg c A e
    have heq := (finite_table_integral ν w.table hs (fun c ↦ L A e (o,c)) (fun c _ ↦ hL c)).symm.trans
      ((hgo A e).trans (finite_table_integral ν w.table hs (fun c ↦ G A e (o,c)) (fun c _ ↦ hR c)))
    have h' := congrArg ENNReal.toReal heq
    simp only [measureReal_def] at h'
    rw [ENNReal.toReal_ofReal (sum_nonneg fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg (hL c)),
      ENNReal.toReal_ofReal (sum_nonneg fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg (hR c))] at h'
    exact h'.trans (w.average_redistribute q A he)
  dsimp only
  intro K hK
  obtain ⟨hl,hr⟩ := w.sandwich q (fun _ _ ↦ ENNReal.toReal_nonneg) hprob (fun A _ e ↦ hmass A e)
    (fun c _ hc ↦ (positive_atom_property ν _ hg c hc).2) K hK
  exact ⟨(w.fullEnergy_current q).le.trans (ENNReal.ofReal_le_ofReal hl),
    (ENNReal.ofReal_le_ofReal hr).trans (w.localEnergy_le_full K)⟩

end BRW.Simplified.Segment
