module

public import BRW.MergedStarLimit
public import BRW.MergedJoinCost

@[expose] public section

/-! The real middle term of (5.4) is the integral of the two-radius
test of §5.3 against the very same conditional intensity. In particular
there is no need to choose a new posterior at a radial cutoff. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified

variable {D : Observations 5} {p : CriticalOffspring}

def Supported (hl : Local D) (m : CutMark) : Prop :=
  ∃ k : ℕ, ∃ A : ↥(window hl (-1) k), m.rootSide = (A.val : Set Name) ∧ 0 < cutConductance D A.val

theorem measurable_supported (hl : Local D) : MeasurableSet {m | Supported hl m} := by
  unfold Supported
  simp only [Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun k ↦ .iUnion fun A ↦
    (measurable_mark_side A.val.finite_toSet).inter (MeasurableSet.const _)

variable (r : Regular p D)

theorem Regular.supported
    (hb : ∀ᵐ x ∂posterior p D, ∀ n, ∀ᶠ t : ℝ in atTop, ¬ beyond D (sideAt x n) t) :
    ∀ᵐ m ∂intensity p D, Supported r.loc m := by
  rw [r.dis,Measure.ae_sum_iff]
  intro n
  apply (ae_map_iff (measurable_mark n).aemeasurable (measurable_supported r.loc)).mpr
  filter_upwards [r.path,hb] with x hx h
  obtain ⟨k,hk⟩ := (tendsto_natCast_atTop_atTop.eventually (h n)).exists
  obtain ⟨v,hv,he⟩ := hx.stars n (hx.root n)
  have hl : beyond D (sideAt x n) (-1) :=
    Or.inl ⟨v,hv,he.symm ▸ hx.root n,by linarith [dist_nonneg (x := v.2) (y := 0)]⟩
  obtain ⟨A,hA,ha⟩ := (in_window_iff r.loc (s := -1) (t := k)
    (Nat.cast_nonneg _) (hx.root n) (hx.stars n)).mpr ⟨hl,hk⟩
  refine ⟨k,⟨A,hA⟩,ha,?_⟩
  change 0 < cutConductance D A
  rw [← ha]
  exact lt_of_lt_of_le (Nat.cast_pos.mpr (r.geom.pos _ (hx.edge n)))
    (ENNReal.le_tsum (f := fun e : crossing D (sideAt x n) ↦ (D.conductance e.val : ℝ≥0∞))
      ⟨edgeAt x n,hx.cross n⟩)

def fee (s t : ℝ) (m : CutMark) :=
  ∑ A ∈ window r.loc s t, (eventMark A Set.univ).indicator
    (fun _ ↦ ENNReal.ofReal ((net r.geom).kappa A)⁻¹) m

theorem measurable_fee (s t : ℝ) : Measurable (fee r s t) :=
  Finset.measurable_sum _ fun A _ ↦ measurable_const.indicator (measurable_occ A)

theorem fee_eq {m : CutMark} (hm : Supported r.loc m) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fee r s t m = charge s t ⟨D,m.rootSide,m.edge⟩ := by
  obtain ⟨k,⟨B,hB⟩,he,hp⟩ := hm
  change m.rootSide = (B : Set Name) at he
  change 0 < cutConductance D B at hp
  change _ = if kept D s t m.rootSide then (cutConductance D m.rootSide)⁻¹ else 0
  have ha : m.rootSide ⊆ Prod.fst '' D.stars := he.symm ▸ from_stars hB
  have hr : D.root ∈ m.rootSide := he.symm ▸ (from_window hB).2.1
  by_cases hk : kept D s t m.rootSide
  · obtain ⟨A,hA,h⟩ := (in_window_iff r.loc ht hr ha).mpr hk
    rw [ite_eq_left hk,fee,sum_eq_single_of_mem A hA]
    · rw [Set.indicator_of_mem (show m ∈ eventMark A Set.univ from ⟨h,Set.mem_univ _⟩),
        h,cut_conductance r.geom]
      rw [← he,h,cut_conductance r.geom] at hp
      exact ENNReal.ofReal_inv_of_pos (ENNReal.ofReal_pos.mp hp)
    · exact fun C _ hne ↦ Set.indicator_of_notMem
        (show m ∉ eventMark C Set.univ from fun hc ↦ hne (coe_injective (hc.1.symm.trans h))) _
  · rw [ite_eq_right hk]
    exact sum_eq_zero fun C hC ↦ Set.indicator_of_notMem (show m ∉ eventMark C Set.univ from
      fun hc ↦ hk ((in_window_iff r.loc ht hr ha).mp ⟨C,hC,hc.1⟩)) _

theorem Regular.fee_integral (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (∫ x, cost D s t x ∂posterior p D) =
      ∫⁻ m, fee r s t m ∂intensity p D := by
  rw [(r.middle s ht).2, ENNReal.ofReal_sum_of_nonneg (fun A _ ↦
    div_nonneg (show 0 ≤ weight p D A from ENNReal.toReal_nonneg) ((net r.geom).kappa_nonneg A))]
  unfold fee
  rw [lintegral_finsetSum _ (fun A _ ↦ measurable_const.indicator (measurable_occ A))]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [lintegral_indicator_const (measurable_occ A),← r.event_mass A Set.univ (measurable_occ A),
    ← r.occurs,measureReal_def,div_eq_mul_inv,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]

theorem Regular.middle_charge (hm : ∀ᵐ m ∂intensity p D, Supported r.loc m)
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (∫ x, cost D s t x ∂posterior p D) =
      conditionalCutMean (intensity p) (charge s t) D :=
  (r.fee_integral s ht).trans (lintegral_congr_ae (hm.mono fun _ h ↦ fee_eq r h s ht))

end BRW.Merged.Star
