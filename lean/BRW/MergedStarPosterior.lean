module

public import BRW.MergedCutOccurrences

@[expose] public section

/-! Dec23 (4.6), on a single full-probability event of observations. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five
variable [ambientStar : StarDimension]

private theorem crossing_single (D : Observations starDim) (A : Set Name)
    {f : NamedEdge starDim} (hf : f ∈ crossing D A) {i : SideCode} {j : EdgeCode}
    (hi : side D i = A) (hj : selected D j = {f}) :
    crossingSum (jointTest i j) D A = (D.conductance f : ℝ≥0∞) := by
  unfold crossingSum
  rw [tsum_eq_single (⟨f,hf⟩ : crossing D A)]
  · simp [jointTest,hi,hj]
  · intro e he
    have hne : e.val ≠ f := fun h ↦ he (Subtype.ext h)
    simp [jointTest,hj,hne]

private theorem mean_paper_joint (K : Intensity) (D : Observations starDim)
    {A : Set Name} (ha : A.Finite)
    {f : NamedEdge starDim} (hf : f ∈ crossing D A) {i : SideCode} {j : EdgeCode}
    (hi : side D i = A) (hj : selected D j = {f}) :
    conditionalCutMean K (paperAverage (jointTest i j)) D =
      alpha K D A * ((D.conductance f : ℝ≥0∞) / cutConductance D A) := by
  have hm := measurable_mark_side ha
  rw [alpha,← lintegral_indicator_one hm,← lintegral_mul_const _ (measurable_one.indicator hm)]
  apply lintegral_congr
  intro m
  by_cases h : m.rootSide = A
  · simp only [Set.indicator_apply,Set.mem_setOf_eq,h,if_true,Pi.one_apply,one_mul,paperAverage,
      crossing_single D A hf hi hj]
    by_cases hz : cutConductance D A = 0
    · have hc : (D.conductance f : ℝ≥0∞) ≤ cutConductance D A :=
        ENNReal.le_tsum (f := fun e : crossing D A ↦ (D.conductance e.val : ℝ≥0∞)) ⟨f,hf⟩
      simp [hz,le_zero_iff.mp (hc.trans_eq hz)]
    · simp [hz,div_eq_mul_inv,mul_comm]
  · have hz : crossingSum (jointTest i j) D m.rootSide = 0 := by
      simp [crossingSum,jointTest,hi,h]
    simp [paperAverage,hz,Set.indicator_apply,h]

def ConditionalLaw (K : Intensity) (D : Observations starDim) :=
  ∀ A : Set Name, A.Finite → A ⊆ Prod.fst '' D.stars →
    alpha K D A ≤ 1 ∧ ∀ f ∈ crossing D A,
      joint K D A f = alpha K D A * ((D.conductance f : ℝ≥0∞) / cutConductance D A)

theorem conditional_law {p : CriticalOffspring} {K : Intensity}
    (hd : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∀ᵐ D ∂observationLaw p, ConditionalLaw K D := by
  let _ := observation_probability_of_rootNormalized hd hn
  have h₁ : ∀ᵐ D ∂observationLaw p, ∀ i, conditionalCutMean K (occursTest i) D ≤ 1 :=
    ae_all_iff.mpr (occurrence_le_one hd hn)
  have h₂ : ∀ᵐ D ∂observationLaw p, ∀ i j, conditionalCutMean K (jointTest i j) D =
      conditionalCutMean K (paperAverage (jointTest i j)) D :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      conditional_exchange_visits_paper hd (measurable_jointTest i j)
  filter_upwards [selections p,h₁,h₂] with D hs hl he
  intro A ha hA
  obtain ⟨i,hi⟩ := hs.1 A ha hA
  refine ⟨(mean_side K D ha hi) ▸ hl i, fun f hf ↦ ?_⟩
  obtain ⟨j,hj⟩ := hs.2 f hf.1
  exact (mean_joint K D ha f hi hj).symm.trans ((he i j).trans (mean_paper_joint K D ha hf hi hj))

theorem exists_conditional_law (p : CriticalOffspring) :
    ∃ K : Intensity, RepresentsCutIntensity p (observationLaw p) K ∧
      RootNormalized (observationLaw p) K ∧ ∀ᵐ D ∂observationLaw p, ConditionalLaw K D := by
  obtain ⟨K,hd,hn⟩ := general_cutIntensity p
  exact ⟨K,hd,hn,conditional_law hd hn⟩

end BRW.Merged.Star
