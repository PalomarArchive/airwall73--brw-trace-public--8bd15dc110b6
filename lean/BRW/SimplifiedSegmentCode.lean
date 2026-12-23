module

public import BRW.SimplifiedSegmentLaw

@[expose] public section

/-! Coding the retained cut-edge pairs of a simple ray in an observed,
locally finite network. The containing vertex set and all incident edge
lists may vary with the observation. Parallel edges retain separate labels. -/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified.Segment
variable {V E Ω O : Type*}

/-- All possible cut-edge pairs for a finite observed set of vertices. -/
def windowPairs (B : Finset V) (incident : V → Finset E) : Finset (Finset V × E) :=
  B.powerset ×ˢ B.biUnion incident

/-- The retained record in a random finite window. An edge label records
its reference orientation; the root side determines its outward sign. -/
def rayCode (B : Finset V) (incident : V → Finset E) (mark : ℕ → Option (Finset V))
    (edge : ℕ → E) (score : Finset V → ℝ) (s t : ℝ) : Finset (Finset V × E) :=
  (windowPairs B incident).filter (fun q ↦ s < score q.1 ∧ score q.1 ≤ t ∧
    ∃ n, mark n = some q.1 ∧ edge n = q.2)

/-- A measurable localized vertex set and measurable incident lists give
a measurable finite set of possible pairs on the observation space. -/
theorem measurable_windowPairs [Countable V] [MeasurableSpace O]
    {B : O → Finset V} {inc : O → V → Finset E} (hB : Measurable B) (hi : ∀ v, Measurable (inc · v)) :
    Measurable (fun o ↦ windowPairs (B o) (inc o)) := by
  apply measurable_finset_iff.mpr; intro q
  apply measurableSet_setOfPred.mp
  simp only [windowPairs,mem_product,mem_powerset,mem_biUnion,Set.ofPred_and,Set.ofPred_exists]
  exact ((measurable_of_countable (fun u : Finset V ↦ q.1 ⊆ u)).comp hB).setOf.inter
    (MeasurableSet.iUnion fun v ↦ (hB (measurableSet_mem_finset v)).inter ((hi v) (measurableSet_mem_finset q.2)))

/-- A ray with measurable edge labels and finite root-side marks gives a
measurable code, for real observation-dependent cut scores. -/
theorem measurable_rayCode [Countable V] [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
    {B : Ω → Finset V} {inc : Ω → V → Finset E} {mark : Ω → ℕ → Option (Finset V)}
    {edge : Ω → ℕ → E} {score : Ω → Finset V → ℝ} (s t : ℝ)
    (hB : Measurable B) (hi : ∀ v, Measurable (inc · v)) (hm : ∀ n A, MeasurableSet {ω | mark ω n = some A})
    (he : ∀ n, Measurable (edge · n)) (hs : ∀ A, Measurable (score · A)) :
    Measurable (fun ω ↦ rayCode (B ω) (inc ω) (mark ω) (edge ω) (score ω) s t) := by
  apply measurable_finset_iff.mpr; intro q
  apply measurableSet_setOfPred.mp
  simp only [rayCode,mem_filter,Set.ofPred_and,Set.ofPred_exists]
  exact ((measurable_windowPairs hB hi) (measurableSet_mem_finset q)).inter
    ((measurableSet_lt measurable_const (hs q.1)).inter ((measurableSet_le (hs q.1) measurable_const).inter
      (MeasurableSet.iUnion fun n ↦ (hm n q.1).inter
        ((he n) (measurableSet_singleton q.2)))))

/-- When the window contains the retained root sides and their joining
edges, the code reproduces the exact sum along the ray for every signed
cut-edge test. A simple ray uses any edge label at most once. -/
theorem rayCode_test (B : Finset V) (inc : V → Finset E) (mark : ℕ → Option (Finset V))
    (edge : ℕ → E) (hinj : Function.Injective edge) (score : Finset V → ℝ) (s t : ℝ)
    (hwin : ∀ n A, mark n = some A → s < score A → score A ≤ t →
      A ⊆ B ∧ ∃ v ∈ B, edge n ∈ inc v) (f : Finset V → E → ℝ) :
    (∑ q ∈ rayCode B inc mark edge score s t, f q.1 q.2) =
      ∑' n, if n ∈ retained mark score s t then (mark n).elim 0 (fun a ↦ f a (edge n)) else 0 := by
  let C := rayCode B inc mark edge score s t
  let g (n : ℕ) := ((mark n).getD ∅,edge n)
  have hg : Function.Injective g := fun i j hij ↦ hinj (congrArg Prod.snd hij)
  have hmem (n) : n ∈ retained mark score s t ↔ g n ∈ C := by
    constructor
    · rintro ⟨A,hm,hs,ht⟩
      obtain ⟨hA,hv⟩ := hwin n A hm hs ht
      simpa only [g,hm,Option.getD_some,C,rayCode,mem_filter,windowPairs,mem_product,mem_powerset,mem_biUnion]
        using And.intro (And.intro hA hv) (And.intro hs (And.intro ht (Exists.intro n (And.intro hm rfl))))
    · intro hn
      obtain ⟨_,hs,ht,j,hm,he⟩ := mem_filter.mp hn
      obtain rfl := hinj he
      exact ⟨_,hm,hs,ht⟩
  have hfinite : (retained mark score s t).Finite := (C.finite_toSet.preimage hg.injOn).subset fun n hn ↦ (hmem n).mp hn
  let I := hfinite.toFinset
  have hI (n) : n ∈ I ↔ n ∈ retained mark score s t := hfinite.mem_toFinset
  have heq : I.image g = C := by
    ext q
    constructor
    · rintro h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      exact (hmem n).mp ((hI n).mp hn)
    · intro hq
      obtain ⟨_,hs,ht,n,hm,he⟩ := mem_filter.mp hq
      exact mem_image.mpr ⟨n,(hI n).mpr ⟨q.1,hm,hs,ht⟩,Prod.ext (by simp [g,hm]) he⟩
  change (∑ q ∈ C, f q.1 q.2) = _
  rw [← heq,sum_image hg.injOn]
  refine Eq.trans ?_ (tsum_eq_sum (s := I) (fun n hn ↦ ite_eq_right (fun h ↦ hn ((hI n).mpr h)))).symm
  apply sum_congr rfl; intro n hn
  obtain ⟨A,hm,_,_⟩ := (hI n).mp hn
  simp [g,hm,(hI n).mp hn]

/-- The conditional distribution of the actual code is supported on the
finite table determined by this observation, even when no uniform bound
on the size of that table exists. -/
theorem conditional_code_in_window [Countable V] [Countable E] [MeasurableSpace Ω] [MeasurableSpace O]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} {code : Ω → Finset (Finset V × E)}
    {B : O → Finset V} {inc : O → V → Finset E} (ho : Measurable obs) (hc : Measurable code)
    (hB : Measurable B) (hi : ∀ v, Measurable (inc · v))
    (hbound : ∀ᵐ ω ∂μ, code ω ⊆ windowPairs (B (obs ω)) (inc (obs ω))) :
    ∀ᵐ o ∂μ.map obs, ∀ᵐ c ∂condDistrib code obs μ o, c ∈ (windowPairs (B o) (inc o)).powerset := by
  let F (q : O × Finset (Finset V × E)) := q.2 ⊆ windowPairs (B q.1) (inc q.1)
  have hm : Measurable F := (measurable_of_countable (fun u : Finset (Finset V × E) × Finset (Finset V × E) ↦
    u.1 ⊆ u.2)).comp (measurable_snd.prodMk ((measurable_windowPairs hB hi).comp measurable_fst))
  simp only [mem_powerset]
  apply Measure.ae_ae_of_ae_compProd (p := F)
  rw [compProd_map_condDistrib ho.aemeasurable hc.aemeasurable]
  exact (ae_map_iff (ho.prodMk hc).aemeasurable hm.setOf).mpr hbound

end BRW.Simplified.Segment
