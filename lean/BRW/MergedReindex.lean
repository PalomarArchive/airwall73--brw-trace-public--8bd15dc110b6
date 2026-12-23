module

public import BRW.MergedFiniteSides

@[expose] public section

/-! Reindexing the retained cut sum by all possible sides of a fixed
observation, with occurrence weights. The image equality and both
injectivity assertions are deterministic. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer

variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {Z W : MarkedInput d} (h : Good hd Z)

def retainedSum (hd : 2 ≤ d) (t : ℕ) (f : Set Name → ℝ≥0∞) (W : MarkedInput d) :=
  ∑' n, if n ∈ retained hd W t then f (rayRootNames W n) else 0

theorem Good.reindex (g : Good hd W) (he : sampledObservation hd W = sampledObservation hd Z)
    (t : ℕ) (f : Set Name → ℝ≥0∞) :
    retainedSum hd t f W =
      ∑ A ∈ h.candidates t, (occurs hd (namedSide Z A)).indicator
        (fun _ ↦ f (namedSide Z A)) W := by
  let R := (g.cuts t).toFinset
  let S := (h.candidates t).filter (fun A ↦ W ∈ occurs hd (namedSide Z A))
  have sub : (R : Set ℕ) ⊆ {n | freeRayStep hd W n} :=
    fun _ hR ↦ ((g.cuts t).mem_toFinset.mp hR).1
  have eq : R.image (rayRootNames W) = S.image (namedSide Z) := by
    ext B
    constructor
    · rintro hB
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hB
      have hn' := (g.cuts t).mem_toFinset.mp hn
      obtain ⟨A,hA,hB⟩ := h.find_side g he hn'
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,n,hn'.1,hB.symm⟩,hB⟩
    · intro hB
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
      obtain ⟨n,hn,heq⟩ := h.recover_time g (mem_filter.mp hA).1 (mem_filter.mp hA).2
      exact mem_image.mpr ⟨n,(g.cuts t).mem_toFinset.mpr hn,heq.symm⟩
  calc
    _ = ∑ n ∈ R, f (rayRootNames W n) := by
      rw [retainedSum,tsum_eq_sum (s := R)
        (fun n hn ↦ ite_eq_right (fun h' ↦ hn ((g.cuts t).mem_toFinset.mpr h')))]
      exact sum_congr rfl fun n hn ↦ ite_eq_left ((g.cuts t).mem_toFinset.mp hn)
    _ = ∑ B ∈ R.image (rayRootNames W), f B := (sum_image (g.names_inj.mono sub)).symm
    _ = ∑ A ∈ S, f (namedSide Z A) := by
      rw [eq,sum_image (namedSide_injective Z h.names).injOn]
    _ = _ := by simp only [S,sum_filter,Set.indicator_apply]

def alpha (hd : 2 ≤ d) (Z : MarkedInput d) (ν : Measure (MarkedInput d)) (A : Finset (Colon Z.1)) :=
  ν.real (occurs hd (namedSide Z A))

def OnFibre (hd : 2 ≤ d) (Z : MarkedInput d) (ν : Measure (MarkedInput d)) :=
  ∀ᵐ W ∂ν, Good hd W ∧ sampledObservation hd W = sampledObservation hd Z

variable {ν : Measure (MarkedInput d)}

include h in
theorem Good.retained_measurable (hν : OnFibre hd Z ν) (t : ℕ) (f : Set Name → ℝ≥0∞) :
    AEMeasurable (retainedSum hd t f) ν := by
  have hm : Measurable (fun W ↦ ∑ A ∈ h.candidates t, (occurs hd (namedSide Z A)).indicator
      (fun _ ↦ f (namedSide Z A)) W) :=
    Finset.measurable_sum _ fun A _ ↦ measurable_const.indicator
      (measurable_occurs hd (A.finite_toSet.image _))
  exact hm.aemeasurable.congr (hν.mono fun W hW ↦ (h.reindex hW.1 hW.2 t f).symm)

theorem Good.retained_integral (hν : OnFibre hd Z ν) (t : ℕ) (f : Set Name → ℝ≥0∞) :
    (∫⁻ W, retainedSum hd t f W ∂ν) =
      ∑ A ∈ h.candidates t, ν (occurs hd (namedSide Z A)) * f (namedSide Z A) := by
  have hm (A : Finset (Colon Z.1)) := measurable_occurs hd
    (show (namedSide Z A).Finite from A.finite_toSet.image _)
  refine (lintegral_congr_ae (hν.mono fun W hw ↦ h.reindex hw.1 hw.2 t f)).trans ?_
  rw [lintegral_finsetSum _ (fun A _ ↦ measurable_const.indicator (hm A))]
  exact sum_congr rfl fun A _ ↦ by rw [lintegral_indicator_const (hm A),mul_comm]

theorem Good.retained_real [IsProbabilityMeasure ν] (hν : OnFibre hd Z ν)
    (t : ℕ) (f : Set Name → ℝ≥0∞) (hf : ∀ A ∈ h.candidates t, f (namedSide Z A) ≠ ⊤) :
    (∫⁻ W, retainedSum hd t f W ∂ν) ≠ ⊤ ∧
    (∫⁻ W, retainedSum hd t f W ∂ν).toReal =
      ∑ A ∈ h.candidates t, alpha hd Z ν A * (f (namedSide Z A)).toReal := by
  have hn (A) (ha : A ∈ h.candidates t) : ν (occurs hd (namedSide Z A)) * f (namedSide Z A) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (hf A ha)
  rw [h.retained_integral hν,ENNReal.toReal_sum hn]
  exact ⟨ENNReal.sum_ne_top.mpr hn,sum_congr rfl fun A _ ↦ ENNReal.toReal_mul⟩

end BRW.Merged
