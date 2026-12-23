module

public import BRW.SimplifiedDimerMarkKernel

@[expose] public section

/-! Arbitrary permutations of incidence labels give the same stopped
weights and the same coefficients on corresponding marked subsets. In
particular adding a fresh unmarked incidence leaves its coefficient alone. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal NNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Relabel the outgoing incidences, excluding the transported entrance. -/
def exitReindex (e : Equiv.Perm ℕ) (I : Finset ℕ) (j : ℕ) :
    ↥(I.erase j) ≃ ↥((I.map e.toEmbedding).erase (e j)) :=
  e.subtypeEquiv fun i ↦ by simp

/-- Moving only the incidence labels preserves the event on every sampled ordinary tree. -/
theorem fits_reindex {a : Site d} (P Q : ℕ → Port a) (e : Equiv.Perm ℕ) {I : Finset ℕ}
    (h : ∀ i∈I, Q (e i)=P i) {j : ℕ} (hj : j∈I) (g : ↥(I.erase j) → List ℕ) (X : Ord.Sample d) :
    Fits P I j g X ↔ Fits Q (I.map e.toEmbedding) (e j) (g ∘ (exitReindex e I j).symm) X := by
  let E := exitReindex e I j
  have hr : Set.range (g ∘ E.symm)=Set.range g := by ext w; simp [Set.range_comp,E.symm.surjective.range_eq]
  have hb (u : ↥(I.erase j)) : Q (E u)=P u := h u (mem_of_mem_erase u.property)
  unfold Fits
  rw [show Set.range (g ∘ (exitReindex e I j).symm)=Set.range g from hr,h j hj]
  constructor
  · rintro ⟨hi,he,hp⟩
    refine ⟨hi.comp E.symm.injective,he,?_⟩
    intro v
    obtain ⟨u,rfl⟩ := E.surjective v
    simpa only [Function.comp_apply,show exitReindex e I j = E from rfl,E.symm_apply_apply,hb] using hp u
  · rintro ⟨hi,he,hp⟩
    refine ⟨fun u v hh ↦ E.injective (hi (a₁ := E u) (a₂ := E v) ?_),he,fun u ↦ ?_⟩
    · simpa only [Function.comp_apply,show exitReindex e I j = E from rfl,E.symm_apply_apply] using hh
    · simpa only [Function.comp_apply,show exitReindex e I j = E from rfl,E.symm_apply_apply,hb] using hp (E u)

/-- The dimer weight depends only on the labelled bonds in the inventory, up to arbitrary relabelling. -/
theorem weight_relabel (p : CriticalOffspring) {a : Site d} (P Q : ℕ → Port a) (e : Equiv.Perm ℕ)
    (I : Finset ℕ) (h : ∀ i∈I, Q (e i)=P i) : weight p P I=weight p Q (I.map e.toEmbedding) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · simp [weight]
  have hk : e j∈I.map e.toEmbedding := mem_map.mpr ⟨j,hj,rfl⟩
  rw [entranceIndependent p _ _ _ _ hj,entranceIndependent p _ _ _ _ hk,rootedWeight,rootedWeight,
    ite_eq_right (nonempty_iff_ne_empty.mp ⟨_,hj⟩),ite_eq_right (nonempty_iff_ne_empty.mp ⟨_,hk⟩)]
  apply lintegral_congr; intro X
  let E := (exitReindex e I j).arrowCongr (Equiv.refl (List ℕ))
  unfold labelCount
  rw [← E.tsum_eq]
  apply tsum_congr; intro g
  exact if_congr (fits_reindex P Q e h hj g X) rfl rfl

/-- The finite real-valued expansion makes uniqueness of its marked coefficients available by cancellation. -/
theorem coefficient_sum (p : CriticalOffspring) {a : Site d} (P : ℕ → Port a) (I : Finset ℕ) :
    (weight p P I).toNNReal = ∑ J∈I.powerset, portCoefficient p P J*(epsilon p d)^(I.card-J.card) := by
  apply ENNReal.coe_injective
  rw [ENNReal.coe_toNNReal (weight_ne_top p P I),ENNReal.ofNNReal_finsetSum]
  exact (portCoefficient_spec p P I).2

/-- Independent of the total port extension, the coefficient of a marked set is invariant under every bond-preserving relabelling. -/
theorem portCoefficient_relabel (p : CriticalOffspring) {a : Site d} (P Q : ℕ → Port a) (e : Equiv.Perm ℕ)
    (I : Finset ℕ) (h : ∀ i∈I, Q (e i)=P i) : portCoefficient p P I=portCoefficient p Q (I.map e.toEmbedding) := by
  let f (I J : Finset ℕ) := portCoefficient p P J*(epsilon p d)^(I.card-J.card)
  let g (I J : Finset ℕ) := portCoefficient p Q (J.map e.toEmbedding)*(epsilon p d)^(I.card-J.card)
  have hs (K : Finset ℕ) (hk : ∀ i∈K, Q (e i)=P i) : ∑ J∈K.powerset, f K J = ∑ J∈K.powerset, g K J := by
    rw [show (∑ J∈K.powerset, f K J)=_ from (coefficient_sum p P K).symm,weight_relabel p P Q e K hk,coefficient_sum]
    symm
    apply sum_equiv e.finsetCongr
    · intro J; simp [Equiv.finsetCongr_apply,mem_powerset]
    · intro J _; simp [g,Equiv.finsetCongr_apply]
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have hh := hs I h
    rw [← sum_erase_add _ _ (mem_powerset_self I),← sum_erase_add _ (g I) (mem_powerset_self I)] at hh
    have he : ∑ J∈I.powerset.erase I, f I J = ∑ J∈I.powerset.erase I, g I J := by
      apply sum_congr rfl; intro J hJ
      have ht := mem_ssubsets.mp (show J∈I.ssubsets from hJ)
      dsimp only [f,g]
      rw [ih J ht (fun i hi ↦ h i (ht.subset hi))]
    rw [he] at hh
    simpa [f,g] using add_left_cancel hh

end BRW.Simplified.Dimer
