module

public import BRW.MergedConditionalExchange
public import BRW.MergedGammaFlux
public import BRW.MergedReindex

@[expose] public section

/-! Conditional directed edge counts on the fixed original observation.
The countable tests give identities for every subset of the finite
support at once, including single bonds selected after observing it. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {Z W : MarkedInput d}

def directedCount (hd : 2 ≤ d) (t : ℕ) (U : Set (Directed d)) (W : MarkedInput d) :=
  ∑' n, if n ∈ retained hd W t then weightOf U (namedRayBond W n) else 0

theorem directedCount_eq (g : Good hd W) (t : ℕ) (U : Set (Directed d)) :
    directedCount hd t U W = ∑ n ∈ (g.cuts t).toFinset, weightOf U (namedRayBond W n) := by
  rw [directedCount,tsum_eq_sum (s := (g.cuts t).toFinset)
    (fun n hn ↦ ite_eq_right (fun h' ↦ hn ((g.cuts t).mem_toFinset.mpr h')))]
  exact sum_congr rfl fun _ hn ↦ ite_eq_left ((g.cuts t).mem_toFinset.mp hn)

variable (h : Good hd Z)

def Good.support (t : ℕ) : Set (Directed d) :=
  ⋃ A ∈ (h.candidates t : Set (Finset (Colon Z.1))),
    namedBoundary (sampledObservation hd Z) (namedSide Z A)

theorem Good.support_finite (t : ℕ) : (h.support t).Finite := by
  apply (h.candidates t).finite_toSet.biUnion
  intro A _
  rw [namedBoundary_eq hd Z h.localFinite h.names]
  exact finite_toSet _

theorem Good.supports (g : Good hd W) (he : sampledObservation hd W = sampledObservation hd Z)
    {t n : ℕ} (hn : n ∈ retained hd W t) : rayBoundary hd W n ⊆ h.support t := by
  obtain ⟨A,ha,heq⟩ := h.find_side g he hn
  intro e hm
  refine Set.mem_iUnion₂.mpr ⟨A,ha,?_⟩
  rw [heq,← he]
  exact hm

include h in
theorem Good.realize (t : ℕ) (U : Set (Directed d)) :
    ∃ L : OpenCode (Directed d), ∀ W, Good hd W →
      sampledObservation hd W = sampledObservation hd Z →
      boundedRayMass false hd t (bondScore (hitRegion L)) W = directedCount hd t U W ∧
      boundedRayMass true hd t (bondScore (hitRegion L)) W =
        retainedSum hd t (fun B ↦ uniformMass (sampledObservation hd Z) B U) W := by
  obtain ⟨L,hL⟩ := code_on_finite (h.support t) (h.support t ∩ U) (h.support_finite t)
    ((h.support_finite t).subset Set.inter_subset_left)
  have hq {e} (he : e ∈ h.support t) (B : Set Name) (D : MarkedObservation d) :
      bondScore (hitRegion L) (D,B,e) = weightOf U e := by
    have hh : e ∈ hitRegion L ↔ e ∈ U := (hL e he).trans (and_iff_right he)
    simp only [bondScore,weightOf,hh]
  refine ⟨L,fun W g he ↦ ⟨?_,?_⟩⟩
  · apply tsum_congr
    intro n
    by_cases hn : n ∈ retained hd W t
    · rw [ite_eq_left hn,ite_eq_left (show freeRayStep hd W n ∧ (rayRootKeys W.1 n).ncard ≤ t from hn)]
      exact hq (h.supports g he hn (ray_bond_mem hd W g.names hn.1.1)) (rayRootNames W n) (sampledObservation hd W)
    · rw [ite_eq_right hn,ite_eq_right (show ¬(freeRayStep hd W n ∧ (rayRootKeys W.1 n).ncard ≤ t) from hn)]
  · rw [← he]
    apply tsum_congr
    intro n
    by_cases hn : n ∈ retained hd W t
    · rw [ite_eq_left hn,ite_eq_left (show freeRayStep hd W n ∧ (rayRootKeys W.1 n).ncard ≤ t from hn)]
      exact congrArg (((rayBoundary hd W n).ncard : ℝ≥0∞)⁻¹ * ·)
        (tsum_congr fun e : rayBoundary hd W n ↦ hq (h.supports g he hn e.property) (rayRootNames W n) (sampledObservation hd W))
    · rw [ite_eq_right hn,ite_eq_right (show ¬(freeRayStep hd W n ∧ (rayRootKeys W.1 n).ncard ≤ t) from hn)]

variable {p : CriticalOffspring}

structure Regular (p : CriticalOffspring) (hd : 2 ≤ d) (Z : MarkedInput d) : Prop extends Good hd Z where
  fibre : OnFibre hd Z (posterior p hd Z)
  exchange : BondExchange p hd Z

theorem regular_ae (p : CriticalOffspring) (h5 : 5 ≤ d) (hd : 2 ≤ d) :
    ∀ᵐ W ∂markedInputLaw p hd, Regular p hd W := by
  have hg := good_ae hd p h5
  filter_upwards [hg,posterior_ae (obs_measurable hd) hg,posterior_same p h5,
    bond_exchange_ae p hd h5] with W g hf hs hx
  exact ⟨g,hf.and hs,hx⟩

variable (r : Regular p hd Z)

def intensity (p : CriticalOffspring) (hd : 2 ≤ d) (Z : MarkedInput d)
    (t : ℕ) (U : Set (Directed d)) := ∫⁻ W, directedCount hd t U W ∂posterior p hd Z

theorem Regular.intensity_formula (t : ℕ) (U : Set (Directed d)) :
    AEMeasurable (directedCount hd t U) (posterior p hd Z) ∧
    intensity p hd Z t U ≠ ⊤ ∧
    (intensity p hd Z t U).toReal = ∑ A ∈ r.candidates t,
      alpha hd Z (posterior p hd Z) A *
        (uniformMass (sampledObservation hd Z) (namedSide Z A) U).toReal := by
  obtain ⟨L,hL⟩ := r.realize t U
  obtain ⟨hm,_,he⟩ := r.exchange t L
  have ea := r.fibre.mono fun W hW ↦ (hL W hW.1 hW.2).1
  have eb := r.fibre.mono fun W hW ↦ (hL W hW.1 hW.2).2
  refine ⟨hm.congr ea,?_⟩
  rw [intensity,← lintegral_congr_ae ea,he,lintegral_congr_ae eb]
  exact r.retained_real r.fibre t _ (fun A _ ↦ mass_finite hd Z r.localFinite r.names A U)

end BRW.Merged
