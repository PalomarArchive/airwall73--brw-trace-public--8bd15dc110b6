module

public import BRW.SimplifiedStarEstimates
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! The endpoint maximum in (5.5). Either terminal on a candidate
records the same two sites, including the tip of a leaf. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified
open BRW.Cut (listed reaches)
open private measurableSet_allListed measurable_terminalStar measurable_toward measurableSet_listed
  measurableSet_reaches measurable_cutConductance_code from BRW.ProofOutsideEstimate
attribute [local instance] Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq

local instance : MeasurableSpace (NamedTerminal 5) := @outsideTerminalMeasurable fiveStarDimension
local instance : Inhabited (NamedTerminal 5) := @outsideTerminalInhabited fiveStarDimension
local instance : MeasurableEq (NamedTerminal 5) := @outsideTerminalMeasurableEq fiveStarDimension

def BothTips (D : Observations 5) :=
  ∀ e ∈ D.pairs, e.1 ∈ D.terminals ∧ e.2 ∈ D.terminals ∧
    e.1.site = e.2.toward ∧ e.1.toward = e.2.site

theorem measurable_tips : MeasurableSet {D | BothTips D} := by
  let t (z : TestCode) := z.2.1
  have ht : Measurable t := by unfold t; fun_prop
  have hs := measurable_snd.comp measurable_terminalStar
  have h₁ : Measurable (fun q : TestCode × NamedEdge 5 ↦ q.2.1) := measurable_fst.comp measurable_snd
  have h₂ : Measurable (fun q : TestCode × NamedEdge 5 ↦ q.2.2) := measurable_snd.comp measurable_snd
  exact measurableSet_allListed (a := fun z : TestCode ↦ z.2.2.2.1) (by fun_prop)
    (P := fun z e ↦ e.1 ∈ listed (t z) ∧ e.2 ∈ listed (t z) ∧
      e.1.site = e.2.toward ∧ e.1.toward = e.2.site)
    ((measurableSet_listed (ht.comp measurable_fst) h₁).inter
      ((measurableSet_listed (ht.comp measurable_fst) h₂).inter
        ((measurableSet_eq_fun (hs.comp h₁) (measurable_toward.comp h₂)).inter
          (measurableSet_eq_fun (measurable_toward.comp h₁) (hs.comp h₂)))))

theorem both_tips_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) :
    ∀ᵐ D ∂Q, BothTips D := by
  have hbad : MeasurableSet {D | ¬ BothTips D} := measurable_tips.compl
  rw [ae_iff, observation_marginal_of_rootNormalized hDis hNorm hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [finite_bondTerminals_ae p (by decide) (0 : Site 5)] with ω hf
  rw [observationGivenTree,dite_eq_left (show FiniteFibers ω from hf),
    Measure.map_apply (measurable_observed ω) hbad]
  have hdraw : ∀ᵐ z ∂drawLaw ω hf, BothTips (observed ω z) := by
    refine Filter.Eventually.of_forall fun z e he ↦ ?_
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := he
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,(drawPairs_opposite z.2 hab).2⟩
  exact ae_iff.mp hdraw

theorem beyond_iff {s : ℝ} (hs : 0 ≤ s) (t : TestInput) :
    cutBeyond s t ↔ ∃ q : ℚ, s < q ∧ reaches t.observations t.rootSide q := by
  constructor
  · rintro (⟨v,hv,ha,h⟩|⟨u,hu,ha,h|h⟩)
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      exact ⟨q,hq,.inr (.inl ⟨v,hv,ha,hq'.le⟩)⟩
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      exact ⟨q,hq,.inr (.inr ⟨u,hu,ha,.inl hq'.le⟩)⟩
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      exact ⟨q,hq,.inr (.inr ⟨u,hu,ha,.inr hq'.le⟩)⟩
  · rintro ⟨q,hq,h|⟨v,hv,ha,h⟩|⟨u,hu,ha,h⟩⟩
    · exact ((hs.trans_lt hq).not_ge h).elim
    · exact .inl ⟨v,hv,ha,hq.trans_le h⟩
    · exact .inr ⟨u,hu,ha,h.imp hq.trans_le hq.trans_le⟩

theorem measurable_strict {s : ℝ} (hs : 0 ≤ s) : measurableTest (strictCutInverse s) := by
  have hm : MeasurableSet {z : TestCode | cutBeyond s (decodeTest z)} := by
    simp only [beyond_iff hs,Set.ofPred_exists,Set.ofPred_and]
    exact .iUnion fun q ↦ (MeasurableSet.const _).inter (measurableSet_reaches q)
  exact Measurable.ite hm measurable_cutConductance_code.inv measurable_const

theorem potential_tip (K : CutIntensity) (D : Observations 5) (u : NamedTerminal 5)
    (hu : u ∈ D.terminals) {s : ℝ} (hs : s < dist u.site 0 ∨ s < dist u.toward 0) :
    crossingPotential K D u.carrier ≤ conditionalCutMean K (strictCutInverse s) D := by
  apply lintegral_mono
  intro m
  change (if u.carrier ∈ m.rootSide then (cutConductance D m.rootSide)⁻¹ else 0) ≤ _
  by_cases ha : u.carrier ∈ m.rootSide
  · have he : cutBeyond s ⟨D,m.rootSide,m.edge⟩ := .inr ⟨u,hu,ha,hs⟩
    simp [ha,strictCutInverse,inverseBoundary,he]
  · simp [ha]

theorem potential_endpoints (K : CutIntensity) {D : Observations 5} (hD : BothTips D)
    (e : Candidate D) {s : ℝ} (hs : s < maxRadius (Five.project e)) :
    crossingPotential K D e.val.1.carrier ≤ conditionalCutMean K (strictCutInverse s) D ∧
    crossingPotential K D e.val.2.carrier ≤ conditionalCutMean K (strictCutInverse s) D := by
  obtain ⟨ha,hb,hu,hv⟩ := hD e.val e.property
  have he : Five.project e = s(e.val.1.site,e.val.1.toward) := rfl
  have hx : s < dist e.val.1.site 0 ∨ s < dist e.val.1.toward 0 := by
    rcases Sym2.eq_iff.mp ((bondEnds_mk (Five.project e)).trans he) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa only [maxRadius,h₁,h₂,lt_max_iff] using hs
    · simpa only [maxRadius,h₁,h₂,lt_max_iff,or_comm] using hs
  refine ⟨potential_tip K D _ ha hx,potential_tip K D _ hb ?_⟩
  rw [← hu,← hv]
  exact hx.symm

end BRW.Merged.Star
