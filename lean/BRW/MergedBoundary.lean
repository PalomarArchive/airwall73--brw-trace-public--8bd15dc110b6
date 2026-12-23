module

public import BRW.MergedContactIdentity
public import BRW.SimplifiedDimerBoundaryWindow

@[expose] public section

/-! Dec23 (8.2). Each pair of representative particles contributes at
most two physical bonds. No endpoint occupation is imposed on these bonds. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified Simplified.Dimer
variable {d : ℕ}

theorem adjacent_norm {x y : Site d} (h : (lattice d).Adj x y) : graphNorm (y-x) = 1 := by
  have hu (i : Fin d) : graphNorm (unit i) = 1 := by
    classical
    unfold graphNorm
    rw [sum_eq_single i]
    · simp [unit]
    · intro j _ h
      simp [unit,Pi.single_eq_of_ne h]
    · simp
  obtain ⟨i,h|h⟩ := h
  · rw [h,add_sub_cancel_left,hu]
  · rw [h,show y - (y + unit i) = -unit i by abel, graphNorm_neg,hu]

variable [NeZero d]

theorem within_dimer {a x y : Site d} (hx : x ∈ sites a) (hy : y ∈ sites a) :
    graphNorm (y-x) ≤ 1 := by
  have h : (lattice d).Adj a (a+unit 0) := ⟨0,Or.inl rfl⟩
  simp only [sites,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · simp
  · exact (adjacent_norm h).le
  · exact (adjacent_norm h.symm).le
  · simp

theorem distance_three {x y : Site d} {b : Site d × Site d}
    (h : b ∈ bonds (base x) (base y)) : graphNorm (y-x) ≤ 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := physicalBond_fields h
  have ha := within_dimer (mem_sites_base x) h₁
  have hb := within_dimer h₂ (mem_sites_base y)
  have hc := adjacent_norm h₃
  have ht := graphNorm_add_le (b.1 - x) (b.2 - b.1)
  have hu := graphNorm_add_le (b.1 - x + (b.2 - b.1)) (y - b.2)
  rw [show b.1 - x + (b.2 - b.1) + (y - b.2) = y-x by abel] at hu
  omega

def pairBoundary (Z : MarkedInput d) (w : List ℕ × List ℕ) :=
  (bonds (base (position 0 Z.1.2 w.1)) (base (position 0 Z.1.2 w.2))).image
    (fun b ↦ (wordName Z w.1, wordName Z w.2, b))

theorem boundary_le_contacts (hd : 2 ≤ d) (Z : MarkedInput d) (n : ℕ)
    (he : externalRayStep Z.1 n) (hn : Function.Injective Z.2.1)
    (hf : (contactPairs n Z.1).Finite) :
    (rayBoundary hd Z n).Finite ∧
      ((rayBoundary hd Z n).ncard : ℝ≥0∞) ≤ 2 * blockContactCount n Z.1 := by
  let S := hf.toFinset.biUnion (pairBoundary Z)
  have hs : rayBoundary hd Z n ⊆ (S : Set _) := by
    rintro e ⟨near,far,a,b,ha,hb,bond⟩
    obtain ⟨u,hu,hu',rfl⟩ := (named_dimer_iff hd Z _ _).mp ha
    obtain ⟨v,hv,hv',rfl⟩ := (named_dimer_iff hd Z _ _).mp hb
    have nu := (rayRootNames_iff Z n he hn hu).mp (hu' ▸ near)
    have fv : spine Z.1.1 (n+1) <+: v := by
      by_contra h
      exact far (hv' ▸ (rayRootNames_iff Z n he hn hv).mpr h)
    have hc : (u,v) ∈ contactPairs n Z.1 := ⟨hu,hv,nu,fv,distance_three bond⟩
    exact mem_biUnion.mpr ⟨(u,v),hf.mem_toFinset.mpr hc,
      mem_image.mpr ⟨_,bond,Prod.ext hu' (Prod.ext hv' rfl)⟩⟩
  have hcard : S.card ≤ 2 * hf.toFinset.card := by
    calc
      _ ≤ ∑ w ∈ hf.toFinset, (pairBoundary Z w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ hf.toFinset, 2 :=
        sum_le_sum (fun _ _ ↦ card_image_le.trans (bonds_card_le_two _ _))
      _ = _ := by simp [mul_comm]
  refine ⟨S.finite_toSet.subset hs,?_⟩
  have hle := Set.ncard_le_ncard hs S.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  rw [count_card _ _ hf,Set.ncard_eq_toFinset_card _ hf]
  exact_mod_cast hle.trans hcard

theorem boundary_le_contacts_ae (p : CriticalOffspring) (hd : 4 < d) :
    ∀ᵐ Z ∂markedInputLaw p (by omega : 2 ≤ d), ∀ n, externalRayStep Z.1 n →
      ((rayBoundary (by omega) Z n).ncard : ℝ≥0∞) ≤ 2 * blockContactCount n Z.1 := by
  have hd' : 2 ≤ d := by omega
  let _ : IsProbabilityMeasure (seedLaw p hd') := by unfold seedLaw; infer_instance
  have hn : ∀ᵐ Z ∂markedInputLaw p hd', Function.Injective Z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae (List ℕ)))
  filter_upwards [hn,Measure.quasiMeasurePreserving_fst.ae (contacts_finite_ae hd p)] with Z h h' n he
  exact (boundary_le_contacts hd' Z n he h (h' n).1).2

end BRW.Merged
