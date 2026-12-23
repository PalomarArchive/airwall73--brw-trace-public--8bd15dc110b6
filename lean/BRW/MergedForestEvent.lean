module

public import BRW.MergedForestLaw

@[expose] public section

/-! Dec23 §§1.3, 2.2. The measure on marked trees counts each edge of
the path with full tree mass. Condition on any nonempty event of the
deleted forest determining the root side, including just that side. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace BRW.Merged.Network
open Simplified.Segment
variable {V E : Type*} [Fintype E] (G : Network V E)

def boundaryLabels (A : Finset V) : Finset E :=
  univ.filter fun e ↦ cutSign G.ends A e ≠ 0

theorem boundary_conductance (A : Finset V) :
    (∑ e, if e ∈ G.boundaryLabels A then G.c e else 0) = G.kappa A := by
  unfold kappa
  rw [sum_subset (subset_univ (G.edgesAt A)) (f := fun e ↦
    if cutSign G.ends A e = 0 then 0 else G.c e)
      (fun _ _ he ↦ ite_eq_left (G.sign_zero he))]
  simp [boundaryLabels]

theorem boundary_card (hu : ∀ e, G.c e = 1) (A : Finset V) :
    G.kappa A = ((G.boundaryLabels A).card : ℝ) := by
  rw [← boundary_conductance,← sum_filter]
  simp [hu]

variable [Fintype V] [MeasurableSpace (Finset E)] [MeasurableSingletonClass (Finset E)]

def deleted (hc : G.Connected) (o z : V) (S : Set (Finset E)) (e : E) : ℝ :=
  ∫ T, (if G.PathEdge T o z e then (if T.erase e ∈ S then (1 : ℝ) else 0) else 0)
    ∂(G.treePMF hc).toMeasure

def eventWeight (o z : V) (S : Set (Finset E)) : ℝ :=
  (∑ F ∈ G.forests o z, G.mass F * (if F ∈ S then 1 else 0)) / G.treeTotal

theorem deleted_eq (hc : G.Connected) (o z : V) (S : Set (Finset E)) (A : Finset V)
    (hs : ∀ F ∈ G.forests o z, F ∈ S → G.side F o = A) (e : E) :
    G.deleted hc o z S e =
      (if e ∈ G.boundaryLabels A then G.c e else 0) * G.eventWeight o z S := by
  rw [deleted,tree_expectation,eventWeight,← mul_div_assoc,mul_sum]
  congr 1
  have hx := G.rejoin_sum o z e (fun F ↦ if F ∈ S then 1 else 0)
  refine Eq.trans (sum_congr rfl fun _ _ ↦ by rw [mul_ite,mul_zero]) (hx.trans ?_)
  refine sum_congr rfl fun F hF ↦ ?_
  by_cases hm : F ∈ S
  · rw [← hs F hF hm]
    have hb : e ∈ G.boundaryLabels (G.side F o) ↔ G.Across F o e := by
      simpa [boundaryLabels] using G.side_sign F o e
    by_cases he : G.Across F o e <;> simp [hm,hb,he]
  · simp [hm]

theorem deleted_conditional (hc : G.Connected) (o z : V)
    (S : Set (Finset E)) (A : Finset V)
    (hs : ∀ F ∈ G.forests o z, F ∈ S → G.side F o = A)
    (hn : ∃ F ∈ G.forests o z, F ∈ S) (e : E) :
    0 < ∑ f, G.deleted hc o z S f ∧
    G.deleted hc o z S e / (∑ f, G.deleted hc o z S f) =
      if e ∈ G.boundaryLabels A then G.c e / G.kappa A else 0 := by
  obtain ⟨F,hF,hm⟩ := hn
  have h : 0 < G.eventWeight o z S := by
    apply div_pos _ (treeTotal_pos hc)
    exact sum_pos' (fun T _ ↦ mul_nonneg (G.mass_pos T).le (by split <;> norm_num))
      ⟨F,hF,by rw [ite_eq_left hm,mul_one]; exact G.mass_pos F⟩
  have hk := G.forest_cut_pos hc o z hF
  rw [hs _ hF hm] at hk
  simp_rw [G.deleted_eq hc o z S A hs]
  rw [← sum_mul,boundary_conductance,mul_div_mul_right _ _ h.ne']
  exact ⟨mul_pos hk h,by split <;> simp⟩

theorem deleted_uniform (hc : G.Connected) (hu : ∀ f, G.c f = 1) {o z : V}
    {F : Finset E} (hF : F ∈ G.forests o z) (e : E) :
    G.deleted hc o z {F} e / (∑ f, G.deleted hc o z {F} f) =
      if e ∈ G.boundaryLabels (G.side F o) then
        1 / ((G.boundaryLabels (G.side F o)).card : ℝ) else 0 := by
  simpa only [G.boundary_card hu,hu] using
    (G.deleted_conditional hc o z {F} (G.side F o)
      (fun _ _ hm ↦ congrArg (fun F ↦ G.side F o) (Set.mem_singleton_iff.mp hm))
      ⟨_,hF,Set.mem_singleton F⟩ e).2

omit [MeasurableSpace (Finset E)] [MeasurableSingletonClass (Finset E)] in
/-- Each forest has exactly as many preimages as it has crossing labels. -/
theorem preimage_card {o z : V} {F : Finset E} (hF : F ∈ G.forests o z) :
    ((G.trees ×ˢ (univ : Finset E)).filter
      (fun t ↦ G.PathEdge t.1 o z t.2 ∧ t.1.erase t.2 = F)).card =
      (G.boundaryLabels (G.side F o)).card := by
  have hb (e : E) : e ∈ G.boundaryLabels (G.side F o) ↔ G.Across F o e := by
    simpa [boundaryLabels] using G.side_sign F o e
  refine card_bij' (fun t _ ↦ t.2) (fun e _ ↦ (insert e F,e)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨T,e⟩ ht
    obtain ⟨hT,hp,h⟩ := mem_filter.mp ht
    rw [hb,← h]
    exact (mem_trees.mp (mem_product.mp hT).1).cross hp
  · intro e he
    have ha := (hb e).mp he
    obtain ⟨ht,hp⟩ := (mem_forests.mp hF).join ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_trees.mpr ht,mem_univ _⟩,hp,
      erase_insert ha.notMem⟩
  · rintro ⟨T,e⟩ ht
    obtain ⟨_,hp,h⟩ := mem_filter.mp ht
    exact Prod.ext (h ▸ insert_erase hp.1) rfl

end BRW.Merged.Network
