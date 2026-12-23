module

public import BRW.TransienceOfZhu
public import BRW.ProofCuttingIdentityFinal
public import BRW.ProofCutIntensity
public import BRW.ProofZhuVisitDeficit
public import BRW.ProofOrdinaryRadiusTail
import all BRW.TransienceOfZhu

@[expose] public section

/-! # Theorem 1.6 with the literature inputs only

After the cutting identity (Proposition 3.6) and the conditional cut intensity were proved,
every non-literature field of `ZhuInterlacementInputs` can be produced rather than assumed.
What is left is exactly the four cited inputs:

* `palm` — Zhu, *Branching interlacements and tree-indexed random walks in tori*,
  arXiv:1812.10858, §2.2 and Proposition 6 (the Palm formula (2.4)–(2.6));
* `visit` — Zhu, *On the critical branching random walk I*, PTRF 196 (2026), Theorem 4,
  the visiting estimate used at paper line 963;
* `hit_mass` — Zhu, Proposition 8 together with Theorem 5 of the same paper (paper lines
  602–603), the identification of the `ν`-mass of the trees hitting a set with its branching
  capacity, and the growth of the capacity of a cube;
* `radius_tail` — the ordinary Galton–Watson radius tail, the classical estimate the paper
  uses at line 598.

Everything else — the cutting identity, the existence and normalization of the conditional
cut intensity, its gradient regularity, the inverse forest moment, the tail measurability, the
four §4 estimates and the whole §5 recurrence chain — is proved. -/

noncomputable section
open MeasureTheory LatticeProb
open private gradientRegularity_of_represents forestInverseMoment_of_spatial_bounds
  measurableTest_inverseBoundary aemeasurable_outsideEnergy from BRW.TransienceOfZhu
namespace BRW

universe u

/-- The cited Zhu interlacement data. After the radius tail and the visiting deficit were
proved here, only two Zhu theorems remain: the Palm formula and the branching-capacity mass
identity. -/
structure ZhuLiterature (p : CriticalOffspring) : Type (u + 1) where
  U : Type u
  inst : MeasurableSpace U
  ν : @Measure U inst
  view : U → Cut.SpatialTree 5
  measurable_view : @Measurable U (Cut.SpatialTree 5) inst _ view
  palm : @Cut.PalmNormalized fiveStarDimension U inst p ν view
  hit_mass : @Cut.CubeHitMassBound U inst ν view

/-- The five-dimensional branch of Theorem 1.6 from the literature inputs alone. -/
theorem transience_of_zhu_literature (p : CriticalOffspring) (Z : ZhuLiterature p) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  let : MeasurableSpace Z.U := Z.inst
  -- the cutting identity is a theorem here, not a hypothesis
  have hCut : @Cut.CuttingIdentityStatement fiveStarDimension Z.U Z.inst p Z.ν Z.view :=
    Cut.cuttingIdentity_proved p Z.ν Z.view
  -- the conditional cut intensity is constructed, not assumed
  obtain ⟨K, hDis, hNorm⟩ := exists_cutIntensity p Z.ν Z.view Z.measurable_view Z.palm
  have hReg := gradientRegularity_of_represents hDis hNorm
  have hRadius := ordinaryRadiusTail_proved p
  have hMoment := forestInverseMoment_of_spatial_bounds hRadius Z.hit_mass
  have hOutside := Five.outsideEstimate_proved (p := p) (ν := Z.ν) (view := Z.view)
    (Q := Five.observationLaw p) (K := K) hCut Z.measurable_view Z.palm hDis hReg hNorm
    hRadius Z.hit_mass
  exact transience_conditional_of_rootNormalized p Z.ν Z.view (Five.observationLaw p) K
    hCut Z.measurable_view Z.palm hDis hNorm hReg measurableTest_inverseBoundary hMoment
    hOutside (fun k ↦ aemeasurable_outsideEnergy hDis hNorm (Five.outsideScale k))
    (Five.telescopeEstimate_proved p K hDis hNorm) (Five.shellEstimate_proved p (zhuVisitBondDeficit_proved p))

/-- Theorem 1.6 of the paper, resting on the two Zhu theorems and nothing else. -/
theorem main_of_literature (Z : ∀ p : CriticalOffspring, ZhuLiterature p) :
    MainTheoremStatement :=
  ⟨fun p ↦ transience_of_zhu_literature p (Z p), recurrence_unconditional⟩

end BRW
