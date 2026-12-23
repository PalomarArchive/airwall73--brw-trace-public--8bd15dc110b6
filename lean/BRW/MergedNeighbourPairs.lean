module

public import BRW.SimplifiedContacts
import all BRW.ProofContactsGrowLinearly

@[expose] public section

/-! Ordered nearest-neighbour pairs across a spine cut, without the
height truncation of Dec23 Lemma 8.1. A single prescribed offset gives
a lower bound at each pair of positive depths. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged
open Recurrence
open BRW (InBushAt bushSize meanAtDepth pathAddress contactAt contactsAtDepth)
open private bushSize_eq_tsum measurable_bushSize bushSize_pair_mean pathAddress_length
  displacement_mass measurable_contactAt measurable_contactsAtDepth measurableSet_adj_positions
  from BRW.ProofContactsGrowLinearly

variable {d : ℕ}

private theorem contact_lower [NeZero d] (g : KestenSample) (a : Fin d)
    {i j h k : ℕ} (hij : i < j) {w z : List ℕ} (hw : w ∈ bush g i) (hz : z ∈ bush g j)
    (hlenw : w.length = i+h) (hlenz : z.length = j+k) :
    srwMass (h+(j-i)+k) 0 (unit a) ≤
      edgeStepLaw d {δ | (lattice d).Adj (position 0 δ w) (position 0 δ z)} := by
  have hp : spine g (i+1) <+: z := (spine_prefix g hij).trans hz.2.1
  obtain ⟨u, rfl⟩ := hw.2.1
  obtain ⟨v, rfl⟩ := (spine_prefix g hij.le).trans hz.2.1
  let r := spine g i
  have hdis (a : Fin u.length) (b : Fin v.length) : pathAddress r u a ≠ pathAddress r v b := by
    intro he
    have hv : pathAddress r v b <+: r ++ v :=
      (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
    have hprefix : spine g (i+1) <+: pathAddress r v b := by
      apply List.prefix_of_prefix_length_le hp hv
      rw [length_spine, pathAddress_length]
      simp [r]
    rw [← he] at hprefix
    apply hw.2.2
    exact hprefix.trans ((List.prefix_append_right_inj _).mpr (List.take_prefix _ _))
  have hlen : u.length + v.length = h + (j-i) + k := by
    simp only [List.length_append, length_spine] at hlenw hlenz
    omega
  rw [← hlen,← displacement_mass r u v hdis]
  apply measure_mono
  intro δ he
  exact ⟨a,Or.inl (by rw [sub_eq_iff_eq_add.mp he,add_comm])⟩

private theorem given_tree_lower [NeZero d] (g : KestenSample) (a : Fin d)
    {i j : ℕ} (hij : i < j) (h k : ℕ) :
    srwMass (h+(j-i)+k) 0 (unit a) * (bushSize i h g * bushSize j k g) ≤
      ∫⁻ δ, contactsAtDepth i j h k (g,δ) ∂edgeStepLaw d := by
  let B (i h : ℕ) (w : List ℕ) : ℝ≥0∞ := if InBushAt g i h w then 1 else 0
  let C := srwMass (h+(j-i)+k) 0 (unit a)
  have hm (w : List ℕ × List ℕ) : Measurable (fun δ : StepField d ↦ contactAt i j h k w (g,δ)) :=
    (measurable_contactAt i j h k w).comp measurable_prodMk_left
  have hbound (w : List ℕ × List ℕ) :
      C * (B i h w.1 * B j k w.2) ≤
        ∫⁻ δ, contactAt i j h k w (g,δ) ∂edgeStepLaw d := by
    by_cases hw : InBushAt g i h w.1
    · by_cases hz : InBushAt g j k w.2
      · simp only [contactAt, B, hw, hz, true_and, ite_true, mul_one]
        have he := lintegral_indicator_one (μ := edgeStepLaw d) (measurableSet_adj_positions w.1 w.2)
        simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq] at he
        rw [he]
        exact contact_lower g a hij hw.2 hz.2 hw.1 hz.1
      · simp [B,hz]
    · simp [B,hw]
  unfold contactsAtDepth
  rw [lintegral_tsum (fun w ↦ (hm w).aemeasurable),bushSize_eq_tsum g i h,bushSize_eq_tsum g j k]
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum hbound)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  rfl

theorem depth_lower [NeZero d] (p : CriticalOffspring) (a : Fin d)
    {i j : ℕ} (hij : i < j) (h k : ℕ) :
    srwMass ((h+1)+(j-i)+(k+1)) 0 (unit a) * (p.variance * p.variance) ≤
      ∫⁻ ω, contactsAtDepth i j (h+1) (k+1) ω ∂spatialLaw p d := by
  rw [spatialLaw,lintegral_prod _ (measurable_contactsAtDepth i j (h+1) (k+1)).aemeasurable]
  refine le_trans ?_ (lintegral_mono fun g ↦ given_tree_lower g a hij (h+1) (k+1))
  have hm : Measurable (fun g ↦ bushSize i (h+1) g * bushSize j (k+1) g) :=
    (measurable_bushSize i (h+1)).mul (measurable_bushSize j (k+1))
  rw [lintegral_const_mul _ hm,bushSize_pair_mean p hij.ne]
  exact le_rfl

/-- Anchor the first bush at the cut. Distinct choices of h, b, k
give disjoint sets of ordered pairs. -/
def selectedPairs (n : ℕ) (i : ℕ × ℕ × ℕ) (ω : SpatialSample d) :=
  contactsAtDepth n (n+1+2*i.2.1) (2*i.1+1) (2*i.2.2+1) ω

theorem measurable_selectedPairs (n : ℕ) (i : ℕ × ℕ × ℕ) :
    Measurable (selectedPairs (d := d) n i) := measurable_contactsAtDepth ..

theorem sum_selected_le (n : ℕ) (ω : SpatialSample d) :
    (∑' i, selectedPairs n i ω) ≤ contactCount n ω := by
  unfold selectedPairs contactsAtDepth contactCount
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro w
  let P (i : ℕ × ℕ × ℕ) := InBushAt ω.1 n (2*i.1+1) w.1 ∧
    InBushAt ω.1 (n+1+2*i.2.1) (2*i.2.2+1) w.2 ∧
    (lattice d).Adj (position 0 ω.2 w.1) (position 0 ω.2 w.2)
  change (∑' i, if P i then (1 : ℝ≥0∞) else 0) ≤ _
  by_cases he : ∃ i, P i
  · obtain ⟨i,hi⟩ := he
    have hc : IsSpineContact n ω w :=
      ⟨hi.1.2.1,hi.2.1.2.1,hi.1.2.2.2,
        (spine_prefix ω.1 (Nat.le_add_right _ _)).trans hi.2.1.2.2.1,hi.2.2⟩
    rw [tsum_eq_single i,ite_eq_left hi,ite_eq_left hc]
    intro j hj
    apply if_neg
    intro h
    apply hj
    obtain ⟨k,_,hu⟩ := existsUnique_bush ω.1 hc.2.1
    have hb := (hu _ h.2.1.2).trans (hu _ hi.2.1.2).symm
    have h₁ := hi.1.1
    have h₂ := hi.2.1.1
    have h₃ := h.1.1
    have h₄ := h.2.1.1
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · have hn : ∀ i, ¬ P i := not_exists.mp he
    simp [hn]

end BRW.Merged
