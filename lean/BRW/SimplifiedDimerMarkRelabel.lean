module

public import BRW.SimplifiedDimerMarkedProduct

@[expose] public section

/-! Transport of the actual conditional mark kernel between two port
labellings of the same physical inventory. The formal incidences and
distinct labels on repeated bonds follow the same permutation. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Renaming every incidence by a physical-bond preserving permutation transports the entire marking law. -/
theorem tableMarkMeasure_relabel (p : CriticalOffspring) (hd : 2≤d) (a : Site d) (I : Finset ℕ)
    (P : I → Port a) (e : Equiv.Perm ℕ) (Q : ↥(I.map e.toEmbedding) → Port a)
    (bonds : ∀ i : I, Q ⟨e i,mem_map.mpr ⟨i.val,i.property,rfl⟩⟩=P i) :
    (tableMarkMeasure p hd ⟨a,I,P⟩).map e.finsetCongr=tableMarkMeasure p hd ⟨a,I.map e.toEmbedding,Q⟩ := by
  let T : Table d := ⟨a,I,P⟩
  let V : Table d := ⟨a,I.map e.toEmbedding,Q⟩
  have rows (i) (hi : i∈I) : tablePort hd V (e i)=tablePort hd T i := by
    have he : e i∈I.map e.toEmbedding := mem_map.mpr ⟨i,hi,rfl⟩
    simpa only [tablePort,T,V,dite_eq_left he,dite_eq_left hi] using bonds ⟨i,hi⟩
  apply Measure.ext_of_singleton; intro J
  obtain ⟨K,rfl⟩ := e.finsetCongr.surjective J
  have pre : e.finsetCongr ⁻¹' {e.finsetCongr K}={K} := by ext L; exact e.finsetCongr.injective.eq_iff
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),pre,tableMarkMeasure_atom,tableMarkMeasure_atom]
  change (if h : K⊆I then tableMarkLaw p hd T _ else 0)=(if h : K.map e.toEmbedding⊆I.map e.toEmbedding then tableMarkLaw p hd V _ else 0)
  by_cases h : K⊆I
  · rw [dite_eq_left h,dite_eq_left (map_subset_map.mpr h)]
    change markMass _ (portCoefficient p (tablePort hd T)) I K / weight p (tablePort hd T) I =
      markMass _ (portCoefficient p (tablePort hd V)) (I.map e.toEmbedding) (K.map e.toEmbedding) / weight p (tablePort hd V) (I.map e.toEmbedding)
    rw [weight_relabel p _ _ e I rows,markMass,markMass,portCoefficient_relabel p _ _ e K (fun i hi ↦ rows i (h hi))]
    simp only [card_map]
  · rw [dite_eq_right h,dite_eq_right (mt map_subset_map.mp h)]

/-- Relabelling every realised table transports the simultaneous independent marking law, for arbitrary measurable tests on all marks. -/
theorem mark_product_relabel {ι : Type*} (p : CriticalOffspring) (hd : 2≤d) (a : ι → Site d) (I : ι → Finset ℕ)
    (P : (i : ι) → ↥(I i) → Port (a i)) (e : ι → Equiv.Perm ℕ)
    (Q : (i : ι) → ↥((I i).map (e i).toEmbedding) → Port (a i))
    (bonds : ∀ i (k : I i), Q i ⟨e i k,mem_map.mpr ⟨k.val,k.property,rfl⟩⟩=P i k) :
    (Measure.infinitePi (fun i ↦ tableMarkMeasure p hd ⟨a i,I i,P i⟩)).map (fun U i ↦ (e i).finsetCongr (U i))=
      Measure.infinitePi fun i ↦ tableMarkMeasure p hd ⟨a i,(I i).map (e i).toEmbedding,Q i⟩ := by
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
  simp_rw [tableMarkMeasure_relabel p hd _ _ _ _ _ (bonds _)]

/-- A single draw of the common mark field chooses valid subsets at every address and every possible table simultaneously. -/
theorem seed_valid_ae (p : CriticalOffspring) (hd : 2≤d) :
    ∀ᵐ U ∂seedLaw p hd, ∀ q : List ℕ × Table d, U q⊆q.2.2.1 := by
  rw [ae_all_iff]; intro q
  have row : ∀ᵐ K ∂tableMarkMeasure p hd q.2, K⊆q.2.2.1 := by
    unfold tableMarkMeasure
    exact (ae_map_iff measurable_subtype_coe.aemeasurable (Set.to_countable _).measurableSet).mpr
      (.of_forall fun k ↦ mem_powerset.mp k.property)
  exact (measurePreserving_eval_infinitePi (fun v : List ℕ × Table d ↦ tableMarkMeasure p hd v.2) q).quasiMeasurePreserving.ae row

end BRW.Simplified.Dimer
