module

public import BRW.CuttingStatement
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import BRW.CutVisitData

@[expose] public section

/-! §3.4. Disintegrate the expected counting measure on actual spine cuts
over the public observation. Its integral against a test is the conditional
expectation of the sum of that test over the spine. Existence and
measurability of this disintegration are explicit inputs.

The exchange proof uses the same forest experiment twice. Off the set of
positive finite cut conductances the averaging operator is extended by the
identity. The hypotheses for the gradient put the conditional intensity on
positive finite cuts. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Cut

variable [ambientStar : StarDimension]

local instance : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap (fun t ↦ (t.name, t.carrier, t.site, t.toward)) inferInstance

instance listedObservations : MeasurableSpace (Observations starDim) :=
  MeasurableSpace.map (fun z : TestCode ↦ (decodeTest z).observations) inferInstance

/-- A mark of the counting measure has one root side and its actual spine edge. -/
structure CutMark where
  rootSide : Set Name
  edge : NamedEdge starDim

def decodeMark (z : Slots Name × NamedEdge starDim) : CutMark :=
  ⟨{u | ∃ n, z.1 n = Sum.inr u}, z.2⟩

instance : MeasurableSpace CutMark := MeasurableSpace.map decodeMark inferInstance

def cutConductance (D : Observations starDim) (A : Set Name) : ℝ≥0∞ :=
  ∑' e : crossing D A, (D.conductance e.val : ℝ≥0∞)

def crossingSum (Φ : TestInput → ℝ≥0∞) (D : Observations starDim) (A : Set Name) : ℝ≥0∞ :=
  ∑' e : crossing D A, (D.conductance e.val : ℝ≥0∞) * Φ ⟨D, A, e.val⟩

def averageTest (Φ : TestInput → ℝ≥0∞) (t : TestInput) : ℝ≥0∞ :=
  if cutConductance t.observations t.rootSide = 0 ∨
      cutConductance t.observations t.rootSide = ⊤ then Φ t
  else (cutConductance t.observations t.rootSide)⁻¹ *
    crossingSum Φ t.observations t.rootSide

theorem crossingSum_average (Φ : TestInput → ℝ≥0∞) (D : Observations starDim) (A : Set Name) :
    crossingSum (averageTest Φ) D A = crossingSum Φ D A := by
  by_cases h : cutConductance D A = 0 ∨ cutConductance D A = ⊤
  · simp only [crossingSum, averageTest, h, ite_true]
  · change (∑' e : crossing D A, (D.conductance e.val : ℝ≥0∞) *
      averageTest Φ ⟨D, A, e.val⟩) = _
    simp only [averageTest, h, ite_false, ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel_left (fun h₀ ↦ h (Or.inl h₀)) (fun htop ↦ h (Or.inr htop))

def onObservation (s : Set (Observations starDim)) (Φ : TestInput → ℝ≥0∞)
    (t : TestInput) : ℝ≥0∞ := if t.observations ∈ s then Φ t else 0

private theorem measurable_onObservation {s : Set (Observations starDim)} (hs : MeasurableSet s)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) : measurableTest (onObservation s Φ) := by
  change Measurable (fun z : TestCode ↦ if (decodeTest z).observations ∈ s then Φ (decodeTest z) else 0)
  exact Measurable.ite hs hΦ measurable_const

private theorem forest_onObservation_average (s : Set (Observations starDim)) (Φ : TestInput → ℝ≥0∞)
    (t : OrdinarySample) (u : SpatialTree starDim) :
    forestValue (onObservation s Φ) t u = forestValue (onObservation s (averageTest Φ)) t u := by
  unfold forestValue
  apply lintegral_congr
  intro z
  let G : Forest := ⟨t, u⟩
  let D := G.observe z.1 z.2
  let A := G.ordinarySide z.1
  change crossingSum (onObservation s Φ) D A = crossingSum (onObservation s (averageTest Φ)) D A
  by_cases h : D ∈ s
  · simpa only [crossingSum, onObservation, h, ite_true] using (crossingSum_average Φ D A).symm
  · simp [crossingSum, onObservation, h]

/-- Corollary (exchange), localized on an arbitrary measurable observation event. -/
theorem exchange_onObservation {U : Type*} [MeasurableSpace U] {p : CriticalOffspring}
    {ν : Measure U} {view : U → SpatialTree starDim} (hCut : CuttingIdentityStatement p ν view)
    (hView : Measurable view) (hPalm : PalmNormalized p ν view)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) (hAvg : measurableTest (averageTest Φ))
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    (∫⁻ ω, kestenValue (onObservation s Φ) ω ∂spatialLaw p starDim) =
    (∫⁻ ω, kestenValue (onObservation s (averageTest Φ)) ω ∂spatialLaw p starDim) := by
  rw [hCut hView hPalm _ (measurable_onObservation hs hΦ),
    hCut hView hPalm _ (measurable_onObservation hs hAvg)]
  simp_rw [forest_onObservation_average s Φ]

def conditionalCutMean (K : Observations starDim → Measure CutMark) (Φ : TestInput → ℝ≥0∞)
    (D : Observations starDim) : ℝ≥0∞ :=
  ∫⁻ m, Φ ⟨D, m.rootSide, m.edge⟩ ∂K D

/-- The defining set-integral property of a conditional cut intensity.
The right side is the existing Kesten/randomization experiment, with a sum
over the true spine. -/
structure RepresentsCutIntensity (p : CriticalOffspring) (Q : Measure (Observations starDim))
    (K : Observations starDim → Measure CutMark) : Prop where
  measurable_mean : ∀ Φ, measurableTest Φ → AEMeasurable (conditionalCutMean K Φ) Q
  setIntegral : ∀ Φ, measurableTest Φ → ∀ s, MeasurableSet s →
    (∫⁻ D in s, conditionalCutMean K Φ D ∂Q) =
      (∫⁻ ω, kestenValue (onObservation s Φ) ω ∂spatialLaw p starDim)

theorem conditional_exchange {U : Type*} [MeasurableSpace U] {p : CriticalOffspring}
    {ν : Measure U} {view : U → SpatialTree starDim} {Q : Measure (Observations starDim)}
    [IsProbabilityMeasure Q] {K : Observations starDim → Measure CutMark}
    (hCut : CuttingIdentityStatement p ν view) (hView : Measurable view)
    (hPalm : PalmNormalized p ν view) (hDis : RepresentsCutIntensity p Q K)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) (hAvg : measurableTest (averageTest Φ)) :
    conditionalCutMean K Φ =ᵐ[Q] conditionalCutMean K (averageTest Φ) := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (hDis.measurable_mean _ hΦ) (hDis.measurable_mean _ hAvg)
  intro s hs _
  rw [hDis.setIntegral _ hΦ s hs, hDis.setIntegral _ hAvg s hs]
  exact exchange_onObservation hCut hView hPalm hΦ hAvg hs

def sideWeight (D : Observations starDim) (P : Set Name → Prop) (m : CutMark) : ℝ≥0∞ :=
  if P m.rootSide then (cutConductance D m.rootSide)⁻¹ else 0

/-- Equation (potential). The conditional cut intensity already sums over
all spine levels. The extended value is retained until endpoint finiteness
is known. -/
def crossingPotential (K : Observations starDim → Measure CutMark) (D : Observations starDim)
    (u : Name) : ℝ≥0∞ := ∫⁻ m, sideWeight D (fun A ↦ u ∈ A) m ∂K D

def fromName (e : NamedEdge starDim) (forward : Bool) : Name :=
  if forward then e.1.carrier else e.2.carrier

def toName (e : NamedEdge starDim) (forward : Bool) : Name :=
  if forward then e.2.carrier else e.1.carrier

def separates (e : NamedEdge starDim) (forward : Bool) (A : Set Name) : Prop :=
  fromName e forward ∈ A ∧ toName e forward ∉ A

def crossingTest (selectEdge : Observations starDim → NamedEdge starDim) (forward : Bool)
    (t : TestInput) : ℝ≥0∞ :=
  if t.edge = selectEdge t.observations ∧ separates (selectEdge t.observations) forward t.rootSide
  then 1 else 0

/-- Signed conditional number of traversals, oriented from the first named
terminal's carrier to the second. The simple spine uses an edge at most once. -/
def spineCurrent (K : Observations starDim → Measure CutMark) (D : Observations starDim)
    (e : NamedEdge starDim) : ℝ :=
  (conditionalCutMean K (crossingTest (fun _ ↦ e) true) D).toReal -
  (conditionalCutMean K (crossingTest (fun _ ↦ e) false) D).toReal

/-- The observable edge tests in Lemma (cutgradient), their averaged
measurability, and support/regularity of the cut intensity. Countably many
selectors suffice to give one exceptional set for all candidates. -/
structure GradientRegularity (Q : Measure (Observations starDim))
    (K : Observations starDim → Measure CutMark) : Prop where
  tests : ∃ selectEdge : ℕ → Observations starDim → NamedEdge starDim,
    (∀ᵐ D ∂Q, ∀ e ∈ D.pairs, ∃ n, selectEdge n D = e) ∧
      ∀ n b, measurableTest (crossingTest (selectEdge n) b) ∧
        measurableTest (averageTest (crossingTest (selectEdge n) b))
  goodCuts : ∀ᵐ D ∂Q, ∀ᵐ m ∂K D,
    cutConductance D m.rootSide ≠ 0 ∧ cutConductance D m.rootSide ≠ ⊤

private theorem measurableSet_rootSide (u : Name) :
    MeasurableSet {m : CutMark | u ∈ m.rootSide} := by
  change MeasurableSet {z : Slots Name × NamedEdge starDim | ∃ n, z.1 n = Sum.inr u}
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  have hev : Measurable (fun z : Slots Name × NamedEdge starDim ↦ z.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hsing : MeasurableSet (Sum.inr '' {u} : Set (Unit ⊕ Name)) :=
    (MeasurableSet.singleton u).inr_image
  exact @hev {Sum.inr u} (by simpa only [Set.image_singleton] using hsing)

/-- For a fixed countable candidate set the conductance is a countable
sum of measurable tests of the two endpoint memberships. -/
theorem measurable_cutConductance {D : Observations starDim} (hc : D.pairs.Countable) :
    Measurable (fun m : CutMark ↦ cutConductance D m.rootSide) := by
  let : Countable D.pairs := hc.to_subtype
  let sep (m : CutMark) (e : NamedEdge starDim) :=
    (e.1.carrier ∈ m.rootSide ∧ e.2.carrier ∉ m.rootSide) ∨
    (e.2.carrier ∈ m.rootSide ∧ e.1.carrier ∉ m.rootSide)
  have hsum (m : CutMark) : cutConductance D m.rootSide =
      ∑' e : D.pairs, if sep m e.val then (D.conductance e.val : ℝ≥0∞) else 0 := by
    unfold cutConductance
    rw [tsum_subtype (crossing D m.rootSide) (fun e ↦ (D.conductance e : ℝ≥0∞)),
      tsum_subtype D.pairs (fun e ↦ if sep m e then (D.conductance e : ℝ≥0∞) else 0)]
    apply tsum_congr
    intro e
    have hmem : e ∈ crossing D m.rootSide ↔ e ∈ D.pairs ∧ sep m e := Iff.rfl
    by_cases hin : e ∈ D.pairs <;> by_cases hsep : sep m e <;>
      simp [hmem, hin, hsep]
  simp_rw [hsum]
  apply Measurable.tsum
  intro e
  apply Measurable.ite _ measurable_const measurable_const
  exact ((measurableSet_rootSide e.val.1.carrier).inter
    (measurableSet_rootSide e.val.2.carrier).compl).union
    ((measurableSet_rootSide e.val.2.carrier).inter (measurableSet_rootSide e.val.1.carrier).compl)

private theorem average_crossingTest (D : Observations starDim) (A : Set Name) (actual : NamedEdge starDim)
    (s : Observations starDim → NamedEdge starDim) (b : Bool) (he : s D ∈ D.pairs)
    (hκ : cutConductance D A ≠ 0 ∧ cutConductance D A ≠ ⊤) :
    averageTest (crossingTest s b) ⟨D,A,actual⟩ =
      (D.conductance (s D) : ℝ≥0∞) * sideWeight D (separates (s D) b) ⟨A, actual⟩ := by
  have hgood : ¬(cutConductance D A = 0 ∨ cutConductance D A = ⊤) := not_or.mpr hκ
  simp only [averageTest, hgood, ite_false]
  by_cases hsep : separates (s D) b A
  · have hm : s D ∈ crossing D A := by
      refine ⟨he, ?_⟩
      cases b with
      | false => exact Or.inr hsep
      | true => exact Or.inl hsep
    let hit : crossing D A := ⟨s D,hm⟩
    have hsum : crossingSum (crossingTest s b) D A = (D.conductance (s D) : ℝ≥0∞) := by
      unfold crossingSum
      rw [tsum_eq_single hit]
      · simp [hit, crossingTest, hsep]
      · intro i hi
        have hne : i.val ≠ s D := fun h ↦ hi (Subtype.ext h)
        simp [crossingTest, hne]
    rw [hsum]
    simp [sideWeight, hsep, mul_comm]
  · simp [crossingSum, crossingTest, sideWeight, hsep]

private def separatedMean (K : Observations starDim → Measure CutMark) (D : Observations starDim)
    (u v : Name) : ℝ≥0∞ := ∫⁻ m, sideWeight D (fun A ↦ u ∈ A ∧ v ∉ A) m ∂K D

private theorem directed_mean {K : Observations starDim → Measure CutMark} {D : Observations starDim}
    {s : Observations starDim → NamedEdge starDim} (b : Bool) (he : s D ∈ D.pairs)
    (hgood : ∀ᵐ m ∂K D, cutConductance D m.rootSide ≠ 0 ∧ cutConductance D m.rootSide ≠ ⊤)
    (hx : conditionalCutMean K (crossingTest s b) D =
      conditionalCutMean K (averageTest (crossingTest s b)) D) :
    conditionalCutMean K (crossingTest (fun _ ↦ s D) b) D =
      (D.conductance (s D) : ℝ≥0∞) * separatedMean K D (fromName (s D) b) (toName (s D) b) := by
  calc
    _ = conditionalCutMean K (averageTest (crossingTest s b)) D := hx
    _ = ∫⁻ m, (D.conductance (s D) : ℝ≥0∞) * sideWeight D (separates (s D) b) m ∂K D := by
      apply lintegral_congr_ae
      filter_upwards [hgood] with m hm
      exact average_crossingTest D m.rootSide m.edge s b he hm
    _ = _ := lintegral_const_mul' _ _ (by simp)

private theorem potential_split (K : Observations starDim → Measure CutMark) (D : Observations starDim)
    (u v : Name) (h : AEMeasurable (sideWeight D (fun A ↦ u ∈ A ∧ v ∈ A)) (K D)) :
    crossingPotential K D u = separatedMean K D u v +
      ∫⁻ m, sideWeight D (fun A ↦ u ∈ A ∧ v ∈ A) m ∂K D := by
  unfold crossingPotential separatedMean
  rw [← lintegral_add_right' _ h]
  apply lintegral_congr
  intro m
  by_cases hu : u ∈ m.rootSide <;> by_cases hv : v ∈ m.rootSide <;> simp [sideWeight, hu, hv]

/-- Lemma (cutgradient), simultaneously at every candidate edge with finite
endpoint potentials. Conductance stays inside observation-dependent tests
until the conditional means have been identified. -/
theorem cutGradient_ae {U : Type*} [MeasurableSpace U] {p : CriticalOffspring}
    {ν : Measure U} {view : U → SpatialTree starDim} {Q : Measure (Observations starDim)}
    [IsProbabilityMeasure Q] {K : Observations starDim → Measure CutMark}
    (hCut : CuttingIdentityStatement p ν view) (hView : Measurable view)
    (hPalm : PalmNormalized p ν view) (hDis : RepresentsCutIntensity p Q K)
    (hReg : GradientRegularity Q K) :
    ∀ᵐ D ∂Q, ∀ e ∈ D.pairs, crossingPotential K D e.1.carrier ≠ ⊤ →
      crossingPotential K D e.2.carrier ≠ ⊤ →
      spineCurrent K D e = (D.conductance e : ℝ) *
        ((crossingPotential K D e.1.carrier).toReal - (crossingPotential K D e.2.carrier).toReal) := by
  obtain ⟨s, hcover, htest⟩ := hReg.tests
  have hex : ∀ᵐ D ∂Q, ∀ n b, conditionalCutMean K (crossingTest (s n) b) D =
      conditionalCutMean K (averageTest (crossingTest (s n) b)) D := by
    exact ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun b ↦
      conditional_exchange hCut hView hPalm hDis (htest n b).1 (htest n b).2
  filter_upwards [hex, hcover, hReg.goodCuts] with D hx hc hg
  have hcnt : D.pairs.Countable := (Set.countable_range (fun n ↦ s n D)).mono (fun e he ↦ hc e he)
  have hm (u v : Name) : AEMeasurable (sideWeight D (fun A ↦ u ∈ A ∧ v ∈ A)) (K D) :=
    (Measurable.ite ((measurableSet_rootSide u).inter (measurableSet_rootSide v))
      (measurable_cutConductance hcnt).inv measurable_const).aemeasurable
  intro e he hu hv
  obtain ⟨n,rfl⟩ := hc e he
  let e := s n D
  let u := e.1.carrier
  let v := e.2.carrier
  let L := separatedMean K D u v
  let R := separatedMean K D v u
  let I := ∫⁻ m, sideWeight D (fun A ↦ u ∈ A ∧ v ∈ A) m ∂K D
  have hL : crossingPotential K D u = L + I := potential_split K D u v (hm u v)
  have hR : crossingPotential K D v = R + I := by
    simpa only [I, R, and_comm] using potential_split K D v u (hm v u)
  have hLI : L ≠ ⊤ ∧ I ≠ ⊤ := ENNReal.add_ne_top.mp (hL ▸ hu)
  have hRI : R ≠ ⊤ ∧ I ≠ ⊤ := ENNReal.add_ne_top.mp (hR ▸ hv)
  have hp : conditionalCutMean K (crossingTest (fun _ ↦ e) true) D =
      (D.conductance e : ℝ≥0∞) * L := directed_mean true he hg (hx n true)
  have hn : conditionalCutMean K (crossingTest (fun _ ↦ e) false) D =
      (D.conductance e : ℝ≥0∞) * R := directed_mean false he hg (hx n false)
  change (conditionalCutMean K (crossingTest (fun _ ↦ e) true) D).toReal -
      (conditionalCutMean K (crossingTest (fun _ ↦ e) false) D).toReal =
      (D.conductance e : ℝ) * ((crossingPotential K D u).toReal - (crossingPotential K D v).toReal)
  rw [hp, hn, hL, hR, ENNReal.toReal_add hLI.1 hLI.2, ENNReal.toReal_add hRI.1 hRI.2]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  ring

end BRW.Cut

namespace BRW.Cut

variable [ambientStar : StarDimension]

/-! The visit version uses the same forest for both tests. In particular
the reciprocal visit count is independent of the candidate being summed. -/

theorem visitForestValue_onObservation_average (p : CriticalOffspring)
    (s : Set (Observations starDim)) (Φ : TestInput → ℝ≥0∞) (t : OrdinarySample) :
    visitForestValue p (onObservation s Φ) t =
      visitForestValue p (onObservation s (averageTest Φ)) t := by
  unfold visitForestValue
  simp_rw [forest_onObservation_average s Φ]

/-- The local form with both measurability proofs, for use below the
listing lemmas. The two spine integrals have the same visit integral. -/
theorem exchange_onObservation_of_visitCut {p : CriticalOffspring} (hCut : VisitCutIdentity p)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) (hAvg : measurableTest (averageTest Φ))
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    (∫⁻ ω, kestenValue (onObservation s Φ) ω ∂spatialLaw p starDim) =
      ∫⁻ ω, kestenValue (onObservation s (averageTest Φ)) ω ∂spatialLaw p starDim := by
  rw [hCut _ (measurable_onObservation hs hΦ), hCut _ (measurable_onObservation hs hAvg)]
  simp_rw [visitForestValue_onObservation_average p s Φ]

theorem conditional_exchange_of_visitCut {p : CriticalOffspring}
    {Q : Measure (Observations starDim)} [IsProbabilityMeasure Q]
    {K : Observations starDim → Measure CutMark}
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) (hAvg : measurableTest (averageTest Φ)) :
    conditionalCutMean K Φ =ᵐ[Q] conditionalCutMean K (averageTest Φ) := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (hDis.measurable_mean _ hΦ) (hDis.measurable_mean _ hAvg)
  intro s hs _
  rw [hDis.setIntegral _ hΦ s hs, hDis.setIntegral _ hAvg s hs]
  exact exchange_onObservation_of_visitCut hCut hΦ hAvg hs

/-- Only the common part of the two side integrals cancels. Endpoint
finiteness justifies taking real parts of all three nonnegative pieces. -/
private theorem potential_sub_of_finite {K : Observations starDim → Measure CutMark}
    {D : Observations starDim} (hc : D.pairs.Countable) (u v : Name)
    (hu : crossingPotential K D u ≠ ⊤) (hv : crossingPotential K D v ≠ ⊤) :
    (crossingPotential K D u).toReal - (crossingPotential K D v).toReal =
      (separatedMean K D u v).toReal - (separatedMean K D v u).toReal := by
  have hm (a b : Name) : AEMeasurable (sideWeight D (fun A ↦ a ∈ A ∧ b ∈ A)) (K D) :=
    (Measurable.ite ((measurableSet_rootSide a).inter (measurableSet_rootSide b))
      (measurable_cutConductance hc).inv measurable_const).aemeasurable
  have hL := potential_split K D u v (hm u v)
  have hR := potential_split K D v u (hm v u)
  rw [hL] at hu ⊢
  rw [hR] at hv ⊢
  obtain ⟨hl, hl'⟩ := ENNReal.add_ne_top.mp hu
  obtain ⟨hr, hr'⟩ := ENNReal.add_ne_top.mp hv
  rw [ENNReal.toReal_add hl hl', ENNReal.toReal_add hr hr']
  simp only [and_comm, add_sub_add_right_eq_sub]

/-- Equation (cutgradient) from the visit identity, on a single full set
for all observed candidates with finite potentials at their endpoints. -/
theorem cutGradient_ae_of_visitCut {p : CriticalOffspring}
    {Q : Measure (Observations starDim)} [IsProbabilityMeasure Q]
    {K : Observations starDim → Measure CutMark}
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    (hReg : GradientRegularity Q K) :
    ∀ᵐ D ∂Q, ∀ e ∈ D.pairs, crossingPotential K D e.1.carrier ≠ ⊤ →
      crossingPotential K D e.2.carrier ≠ ⊤ →
      spineCurrent K D e = (D.conductance e : ℝ) *
        ((crossingPotential K D e.1.carrier).toReal -
         (crossingPotential K D e.2.carrier).toReal) := by
  obtain ⟨select, hcover, htest⟩ := hReg.tests
  have hex : ∀ᵐ D ∂Q, ∀ n b, conditionalCutMean K (crossingTest (select n) b) D =
      conditionalCutMean K (averageTest (crossingTest (select n) b)) D :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun b ↦
      conditional_exchange_of_visitCut hCut hDis (htest n b).1 (htest n b).2
  filter_upwards [hex, hcover, hReg.goodCuts] with D hx hc hg
  have hcnt : D.pairs.Countable := (Set.countable_range (fun n ↦ select n D)).mono hc
  intro e he hu hv
  obtain ⟨n, rfl⟩ := hc e he
  rw [potential_sub_of_finite hcnt _ _ hu hv, spineCurrent,
    directed_mean true he hg (hx n true), directed_mean false he hg (hx n false),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_sub]
  rfl

end BRW.Cut

namespace BRW.Cut

instance : MeasurableSpace (Observations 5) := @listedObservations fiveStarDimension

end BRW.Cut
