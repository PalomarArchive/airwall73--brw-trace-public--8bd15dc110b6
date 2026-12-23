module

public import BRW.MergedGammaSegment
public import BRW.MergedBlockFatou
public import BRW.MergedTraceWalk

@[expose] public section

/-! Section 8. Conditional monotone convergence and the transfer from
the actual dimer network to simple trace walk. No joint measurability of
competitors and no choice of a flow depending on the sample are needed. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {Z : MarkedInput d}
  {p : CriticalOffspring} (r : Regular p hd Z)

theorem cost_mono (hd : 2 ≤ d) (Z : MarkedInput d) :
    Monotone (fun t ↦ truncatedCost hd t Z) := by
  intro i j hij
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : n ∈ retained hd Z i
  · rw [ite_eq_left hn,ite_eq_left (show n ∈ retained hd Z j from ⟨hn.1,hn.2.trans hij⟩)]
  · rw [ite_eq_right hn]
    exact zero_le

theorem exhaust_cost (hd : 2 ≤ d) (Z : MarkedInput d) :
    (∑' n, boundaryCost hd Z n) = ⨆ t, truncatedCost hd t Z := by
  rw [show (fun n ↦ boundaryCost hd Z n) = fun n ↦ if freeRayStep hd Z n
      then ((rayBoundary hd Z n).ncard : ℝ≥0∞)⁻¹ else 0 from rfl,
    exhaust_cut_series _ (fun n ↦ (rayRootKeys Z.1 n).ncard)]
  apply iSup_congr
  intro t
  apply tsum_congr
  intro n
  by_cases hn : n ∈ retained hd Z t
  · rw [ite_eq_left hn,ite_eq_left (show freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard ≤ t from hn)] <;> rfl
  · rw [ite_eq_right hn,ite_eq_right (show ¬(freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard ≤ t) from hn)]

theorem Regular.no_flow
    (hdiv : ∀ᵐ W ∂posterior p hd Z, ∑' n, boundaryCost hd W n = ⊤) :
    ∀ K, (gammaNet Z.1 r.localFinite).UnitFlow (gammaRoot Z.1) K →
      (gammaNet Z.1 r.localFinite).energy K = ⊤ := by
  intro K hK
  apply top_unique
  calc
    _ = ∫⁻ W, (⊤ : ℝ≥0∞) ∂posterior p hd Z := by simp
    _ = ∫⁻ W, ⨆ t, truncatedCost hd t W ∂posterior p hd Z :=
      lintegral_congr_ae (hdiv.mono fun W hW ↦ hW.symm.trans (exhaust_cost hd W))
    _ = ⨆ t, ∫⁻ W, truncatedCost hd t W ∂posterior p hd Z :=
      lintegral_iSup' r.cost_measurable (.of_forall (cost_mono hd))
    _ ≤ _ := iSup_le fun t ↦ (r.segment t).2 K hK

theorem gamma_recurrent (p : CriticalOffspring) (hd : 2 ≤ d) (h6 : 6 ≤ d) :
    ∀ᵐ Z ∂markedInputLaw p hd, ∃ hl : LocFin Z.1, ∀ K,
      (gammaNet Z.1 hl).UnitFlow (gammaRoot Z.1) K → (gammaNet Z.1 hl).energy K = ⊤ := by
  filter_upwards [regular_ae p (by omega : 5 ≤ d) hd,
    posterior_ae (obs_measurable hd) (Uniform.series_diverges p hd h6)] with Z h hdiv
  exact ⟨h.localFinite,h.no_flow hdiv⟩

/-- The high-dimensional branch of Theorem 1.1 for the first return on
the simple trace, after marginalizing all extra names and marks. -/
theorem recurrence (p : CriticalOffspring) (h6 : 6 ≤ d) :
    ∀ᵐ ω ∂spatialLaw p d, firstReturn ω = 1 := by
  have h₂ : 2 ≤ d := by omega
  have hπ : MeasurePreserving Prod.fst (markedInputLaw p h₂) (spatialLaw p d) :=
    measurePreserving_fst (ν := auxLaw p h₂)
  rw [← hπ.map_eq,ae_map_iff hπ.measurable.aemeasurable
    (measurableSet_eq_fun measurable_firstReturn measurable_const)]
  filter_upwards [gamma_recurrent p h₂ h6] with Z h
  obtain ⟨hl,hn⟩ := h
  refine le_antisymm (show firstReturn Z.1 ≤ 1 from prob_le_one) (le_of_not_gt ?_)
  intro hlt
  obtain ⟨J,hu,he⟩ := (firstReturn_lt_iff Z.1).mp hlt
  obtain ⟨K,hK,hg⟩ := transfer Z.1 hl J hu
  exact (hg.trans_lt he).ne (hn K hK)

end BRW.Merged
