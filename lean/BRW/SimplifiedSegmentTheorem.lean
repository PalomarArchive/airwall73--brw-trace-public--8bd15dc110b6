module

public import BRW.SimplifiedTreeSegment

@[expose] public section

/-! The probabilistic segment theorem for locally finite, countably labelled
random spanning trees. The competitor is specified by its vertex divergence
on the full network. Only the tree-edge tests have to be measurable. -/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace BRW.Simplified.Segment
variable {V E : Type*}

/-- At an individual edge the conditional current is the average of the
retained signed crossings, with the sign read from the actual deleted side. -/
theorem CodeWindow.signedCurrent_eq_average (W : CodeWindow V E) (q : Finset (Finset V × E) → ℝ) (e : E) :
    W.signedCurrent q e = ∑ c ∈ W.table, q c * ∑ A ∈ W.sides,
      if (A,e) ∈ c then cutSign W.ends A e else 0 := by
  simp only [signedCurrent,pairMass,sum_mul,mul_sum,mul_assoc,ite_mul,one_mul,zero_mul]
  rw [sum_comm]

/-- Divergence in the network of labelled edges, counting every parallel edge separately. -/
def vertexDivergence (ends : E → V × V) (inc : V → Finset E) (K : E → ℝ) (v : V) : ℝ :=
  ∑ e ∈ inc v, K e * cutSign ends {v} e

/-- A cut sign is the sum of its vertex signs; this includes edges internal to the set. -/
theorem cutSign_singletons (ends : E → V × V) (A : Finset V) (e : E) :
    (∑ v ∈ A, cutSign ends {v} e) = cutSign ends A e := by
  simp [cutSign,sum_sub_distrib]

/-- Discrete divergence theorem for a finite root side inside the observed box. -/
theorem flux_eq_sum_divergence (W : CodeWindow V E) (B A : Finset V) (inc : V → Finset E)
    (hAB : A ⊆ B) (hE : W.edges = B.biUnion inc)
    (hinc : ∀ v ∈ B, ∀ e ∈ W.edges, (W.ends e).1 = v ∨ (W.ends e).2 = v → e ∈ inc v) (K : E → ℝ) :
    W.signedFlux A K = ∑ v ∈ A, vertexDivergence W.ends inc K v := by
  have heq (v : V) (h : v ∈ A) : vertexDivergence W.ends inc K v =
      ∑ e ∈ W.edges, K e * cutSign W.ends {v} e := by
    apply sum_subset
    · intro e he; rw [hE]; exact mem_biUnion.mpr ⟨v,hAB h,he⟩
    · intro e he hn
      have hne : ¬ ((W.ends e).1=v ∨ (W.ends e).2=v) := fun hh ↦ hn (hinc v (hAB h) e he hh)
      simp [cutSign,not_or.mp hne]
  rw [sum_congr rfl heq,sum_comm,CodeWindow.signedFlux]
  apply sum_congr rfl; intro e _
  rw [← mul_sum,cutSign_singletons]

variable {Ω O : Type*} [Countable V] [Countable E] [MeasurableSpace Ω] [MeasurableSpace O]

/-- Lemma 3.1 for a random spanning tree and an observed locally finite network.
The finite window may change with every observation. The hypothesis on the raw integrals is
exchange on single cut-edge coordinates localized to observation events. Every unit-divergence
flow satisfies the resulting pair of energy inequalities on the same event of full probability. -/
theorem tree_segment_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} (ho : Measurable obs)
    (root : V) (W : O → CodeWindow V E) (B : O → Finset V) (inc : O → V → Finset E)
    (tree : Ω → E → Prop) (free : O → E → Prop) (score : O → Finset V → ℝ) (s t : ℝ)
    (hsides : ∀ o, (W o).sides = (B o).powerset.filter
      (fun A ↦ root ∈ A ∧ ∀ e, ¬free o e → cutSign (W o).ends A e = 0))
    (hedges : ∀ o, (W o).edges = (B o).biUnion (inc o))
    (hinc : ∀ o v, v ∈ B o → ∀ e ∈ (W o).edges, ((W o).ends e).1 = v ∨ ((W o).ends e).2 = v → e ∈ inc o v)
    (hB : Measurable B) (hi : ∀ v, Measurable (inc · v))
    (hS : Measurable (fun o ↦ (W o).sides)) (hE : Measurable (fun o ↦ (W o).edges))
    (hc : ∀ e, Measurable (fun o ↦ (W o).c e)) (hsg : ∀ A e, Measurable (fun o ↦ cutSign (W o).ends A e))
    (ht : ∀ e, MeasurableSet {x | tree x e}) (hf : ∀ e, MeasurableSet {o | free o e})
    (hend : ∀ e xy, MeasurableSet {o | (W o).ends e = xy}) (hscore : ∀ A, Measurable (score · A))
    (hmono : ∀ o A D, A ⊆ D → score o A ≤ score o D)
    (hray : ∀ᵐ x ∂μ, ∃ r : FreeTreeRay root (W (obs x)).ends (tree x) (free (obs x)),
      (∀ n, r.edge n ∈ inc (obs x) (r.v n)) ∧
      ∀ n (A : Finset V), cutComponent root (W (obs x)).ends (tree x) (r.edge n) = (A : Set V) →
        free (obs x) (r.edge n) → score (obs x) A ≤ t → A ⊆ B (obs x)) :
    let code := fun x ↦ treeCode root (W (obs x)).ends (tree x) (free (obs x)) (B (obs x)) (inc (obs x)) (score (obs x)) s t
    (∀ A e (S : Set O), MeasurableSet S → (∫⁻ x in obs ⁻¹' S, ENNReal.ofReal (if (A,e) ∈ code x then 1 else 0) ∂μ) =
      ∫⁻ x in obs ⁻¹' S, ENNReal.ofReal ((W (obs x)).redistribute (code x) A e) ∂μ) →
    ∀ᵐ o ∂μ.map obs, let w := W o
      let q := fun c ↦ (condDistrib code obs μ o).real {c}
      ∀ K : E → ℝ, (∀ v, vertexDivergence w.ends (inc o) K v = if v=root then 1 else 0) →
        (∑' e, ENNReal.ofReal ((w.signedCurrent q e)^2/w.c e)) ≤ ENNReal.ofReal (∑ A ∈ w.sides, w.cutWeight q A) ∧
        ENNReal.ofReal (∑ A ∈ w.sides, w.cutWeight q A) ≤ ∑' e, ENNReal.ofReal ((K e)^2/w.c e) := by
  intro code hex
  have hcode : Measurable code := measurable_treeCode root _ _ _ _ _ _ s t ht (fun e ↦ ho (hf e))
    (fun e xy ↦ ho (hend e xy)) (hB.comp ho) (fun v ↦ (hi v).comp ho) (fun A ↦ (hscore A).comp ho)
  have hg : ∀ᵐ x ∂μ, code x ∈ (W (obs x)).table ∧ ∀ A ∈ (W (obs x)).sides, codeFlux (W (obs x)).ends (code x) A ≤ 1 := by
    filter_upwards [hray] with x hx
    obtain ⟨r,hi,hbox⟩ := hx
    exact r.code_geometry _ rfl _ _ _ _ _ (hsides _) (hedges _) hi (hmono _) hbox
  filter_upwards [observed_segment_bound μ ho hcode W hS hE hc hsg hg hex] with o hb
  dsimp only at hb ⊢
  intro K hK
  apply hb K
  intro A hA
  rw [hsides o] at hA
  obtain ⟨hAB,hroot,_⟩ := mem_filter.mp hA
  rw [flux_eq_sum_divergence (W o) (B o) A (inc o) (mem_powerset.mp hAB) (hedges o) (hinc o) K]
  simp [hK,hroot]

end BRW.Simplified.Segment
