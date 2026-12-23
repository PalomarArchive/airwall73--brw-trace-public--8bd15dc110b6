module

public import BRW.ProofOutsideEstimate
public import BRW.ProofTelescopeEstimate
public import BRW.ProofShellEstimate
public import BRW.RecurrenceUnconditional
public import Batteries.Tactic.OpenPrivate
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! Theorem 1.6 with the five-dimensional interlacement inputs stated explicitly. -/

noncomputable section

open Filter LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW

open Cut
open Five hiding ordinarySpatialLaw terminalCoordinates

section CutTests

-- Reuse the listing and radius bounds underlying Proposition 3.10.
open BRW.Cut (farInverse reaches radiusMoment)
open private measurable_cutConductance_code measurable_radiusMoment lintegral_forestValue_farInverse_le
  lintegral_radiusMoment_le from BRW.ProofOutsideEstimate

private theorem measurableTest_inverseBoundary : measurableTest inverseBoundary :=
  measurable_cutConductance_code.inv

private theorem forestInverseMoment_of_spatial_bounds {U : Type*} [MeasurableSpace U]
    {p : CriticalOffspring} {ν : Measure U} {view : U → SpatialTree 5}
    (hRadius : OrdinaryRadiusTail p) (hHit : CubeHitMassBound ν view) :
    ForestInverseMoment p ν view := by
  obtain ⟨A, hA, htail⟩ := hRadius
  obtain ⟨B, _, hmass⟩ := hHit
  have hzero : farInverse 0 = inverseBoundary := by
    funext t
    simp [farInverse, reaches]
  have hradius : (∫⁻ t, radiusMoment 0 t ∂ordinarySpatialLaw p) < ⊤ :=
    (lintegral_radiusMoment_le hA htail (s := 0) le_rfl).trans_lt ENNReal.ofReal_lt_top
  have hforest : (∫⁻ t, ∫⁻ u, forestValue inverseBoundary t (view u) ∂ν ∂ordinarySpatialLaw p) < ⊤ := by
    calc
      _ ≤ ∫⁻ t, ENNReal.ofReal B * radiusMoment 0 t ∂ordinarySpatialLaw p := by
        rw [← hzero]
        exact lintegral_mono (lintegral_forestValue_farInverse_le hmass 0)
      _ < ⊤ := by
        rw [lintegral_const_mul _ (measurable_radiusMoment 0)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hradius
  exact ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num)
    (pow_ne_zero _ (leaf_probability_pos p).ne')) hforest

end CutTests

section ObservableEdges

open BRW.Cut (terminalCoordinates ExteriorGeometry pairsAt listed slotValue firstSlot forwardCrosses)
open BRW.Cut.ExteriorGeometry (pairsFinite)
open BRW.Cut (measurable_terminalCoordinates)
open private measurable_terminalStar measurable_toward exteriorGeometry_ae measurable_slotValue
  measurableSet_allListed measurable_listedEncard measurableSet_listed measurableSet_firstSlot
  tsum_listed measurable_conductance_code measurableSet_crosses measurable_cutConductance_code from
  BRW.ProofOutsideEstimate

attribute [local instance] Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideNameInhabited Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq

-- The legacy edge codes are indexed by the literal dimension five.
local instance edgeTerminalMeasurable : MeasurableSpace (NamedTerminal 5) :=
  @Cut.outsideTerminalMeasurable fiveStarDimension
local instance edgeTerminalInhabited : Inhabited (NamedTerminal 5) :=
  @Cut.outsideTerminalInhabited fiveStarDimension
local instance edgeTerminalMeasurableEq : MeasurableEq (NamedTerminal 5) :=
  @Cut.outsideTerminalMeasurableEq fiveStarDimension

def edgeCode (e : NamedEdge 5) : ℕ → Bool :=
  MeasurableSpace.mapNatBool _ (terminalCoordinates e.1, terminalCoordinates e.2)

private theorem measurable_edgeCode : Measurable edgeCode :=
  (MeasurableSpace.measurable_mapNatBool _).comp
    ((measurable_terminalCoordinates.comp measurable_fst).prodMk
      (measurable_terminalCoordinates.comp measurable_snd))

private theorem edgeCode_injective : Function.Injective edgeCode := by
  intro e f h
  have hcoords := MeasurableSpace.injective_mapNatBool _ h
  rcases e with ⟨⟨a, b, x, y⟩, ⟨c, d, u, v⟩⟩
  rcases f with ⟨⟨a', b', x', y'⟩, ⟨c', d', u', v'⟩⟩
  simpa [terminalCoordinates, Prod.mk.injEq, NamedTerminal.mk.injEq] using hcoords

-- A site and a finite prefix of the separating code specify an edge window.
abbrev EdgeWindow := Site 5 × (Σ n : ℕ, Fin n → Bool)

def inEdgeWindow (w : EdgeWindow) (e : NamedEdge 5) : Prop :=
  e.1.site = w.1 ∧ ∀ i : Fin w.2.1, edgeCode e i = w.2.2 i

private theorem measurableSet_inEdgeWindow (w : EdgeWindow) :
    MeasurableSet {e | inEdgeWindow w e} := by
  unfold inEdgeWindow
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_eq_fun (measurable_snd.comp (measurable_terminalStar.comp measurable_fst))
    measurable_const).inter (MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun ((measurable_pi_apply i.val).comp measurable_edgeCode) measurable_const)

def windowEdges (w : EdgeWindow) (D : Observations 5) : Set (NamedEdge 5) :=
  {e ∈ D.pairs | inEdgeWindow w e}

def selectInWindow (w : EdgeWindow) (D : Observations 5) : Unit ⊕ NamedEdge 5 :=
  if h : ∃! e, e ∈ windowEdges w D then .inr h.exists.choose else .inl ()

private theorem measurable_selectInWindow (w : EdgeWindow) : Measurable (selectInWindow w) := by
  intro s hs
  let pairs (z : TestCode) := z.2.2.2.1
  have hp : Measurable pairs := by unfold pairs; fun_prop
  have hcard := measurable_listedEncard hp (P := fun _ ↦ inEdgeWindow w)
    ((measurableSet_inEdgeWindow w).preimage measurable_snd)
  have hone : MeasurableSet {z : TestCode | ∃! e, e ∈ windowEdges w (decodeTest z).observations} := by
    have hm := measurableSet_eq_fun hcard (measurable_const (a := (1 : ℝ≥0∞)))
    change MeasurableSet {z : TestCode |
      ((windowEdges w (decodeTest z).observations).encard : ℝ≥0∞) = 1} at hm
    simpa only [← ENat.toENNReal_one, ENat.toENNReal_inj, Set.encard_eq_one,
      Set.singleton_iff_unique_mem] using hm
  have hin : MeasurableSet {z : TestCode |
      ∃ e ∈ windowEdges w (decodeTest z).observations, Sum.inr e ∈ s} := by
    have hm := (measurableSet_allListed hp (P := fun _ e ↦ ¬(inEdgeWindow w e ∧ Sum.inr e ∈ s))
      (((measurableSet_inEdgeWindow w).inter (hs.preimage measurable_inr)).preimage
        measurable_snd).compl).compl
    change MeasurableSet {z : TestCode |
      ¬ ∀ e ∈ (decodeTest z).observations.pairs, ¬(inEdgeWindow w e ∧ Sum.inr e ∈ s)} at hm
    simpa only [not_forall, not_not, exists_prop, and_assoc, windowEdges, Set.mem_ofPred_eq] using! hm
  change MeasurableSet {z : TestCode | selectInWindow w (decodeTest z).observations ∈ s}
  convert (hone.inter hin).union (hone.compl.inter (MeasurableSet.const (Sum.inl () ∈ s))) using 1
  ext z
  let E := windowEdges w (decodeTest z).observations
  change (if h : ∃! e, e ∈ E then Sum.inr h.exists.choose else Sum.inl ()) ∈ s ↔
    ((∃! e, e ∈ E) ∧ (∃ e ∈ E, Sum.inr e ∈ s)) ∨ (¬(∃! e, e ∈ E) ∧ Sum.inl () ∈ s)
  by_cases h : ∃! e, e ∈ E
  · rw [dite_eq_left h]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    refine ⟨fun he ↦ ⟨_, h.exists.choose_spec, he⟩, ?_⟩
    rintro ⟨e, he, hes⟩
    exact (h.unique he h.exists.choose_spec) ▸ hes
  · simp [h]

private theorem selectInWindow_mem {w : EdgeWindow} {D : Observations 5} {e : NamedEdge 5}
    (h : selectInWindow w D = .inr e) : e ∈ D.pairs := by
  unfold selectInWindow at h
  split at h
  · rename_i hu
    rw [← Sum.inr.inj h]
    exact hu.exists.choose_spec.1
  · cases h

private theorem exists_selectInWindow {D : Observations 5} (hD : ExteriorGeometry D)
    {e : NamedEdge 5} (he : e ∈ D.pairs) : ∃ w, selectInWindow w D = .inr e := by
  let others := (pairsAt D e.1.site) \ {e}
  let : Fintype others := (show others.Finite from (pairsFinite hD e.1.site).sdiff).fintype
  have hd (f : others) : ∃ n, edgeCode f.val n ≠ edgeCode e n :=
    Function.ne_iff.mp (edgeCode_injective.ne f.property.2)
  choose k hk using hd
  let n := Finset.univ.sup k + 1
  let w : EdgeWindow := (e.1.site, ⟨n, fun i ↦ edgeCode e i.val⟩)
  have hu : ∃! f, f ∈ windowEdges w D := by
    refine ⟨e, ⟨he, rfl, fun _ ↦ rfl⟩, ?_⟩
    intro f hf
    by_contra hne
    let u : others := ⟨f, ⟨hf.1, Or.inl hf.2.1⟩, hne⟩
    have hlt : k u < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
    exact hk u (hf.2.2 ⟨k u, hlt⟩)
  refine ⟨w, ?_⟩
  rw [selectInWindow, dite_eq_left hu, hu.unique hu.exists.choose_spec ⟨he, rfl, fun _ ↦ rfl⟩]

def candidateSlots (D : Observations 5) : Slots (NamedEdge 5) :=
  fun n ↦ selectInWindow ((exists_surjective_nat EdgeWindow).choose n) D

private theorem measurable_candidateSlots : Measurable candidateSlots :=
  measurable_pi_iff.mpr fun _ ↦ measurable_selectInWindow _

private theorem listed_candidateSlots {D : Observations 5} (hD : ExteriorGeometry D) :
    listed (candidateSlots D) = D.pairs := by
  ext e
  refine ⟨fun ⟨_, h⟩ ↦ selectInWindow_mem h, fun he ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_selectInWindow hD he
  obtain ⟨n, hn⟩ := (exists_surjective_nat EdgeWindow).choose_spec w
  exact ⟨n, by simp only [candidateSlots, hn, hw]⟩

private theorem measurable_decodedObservation :
    Measurable (fun z : TestCode ↦ (decodeTest z).observations) := fun _ hs ↦ hs

private theorem aemeasurable_crossingPotential {p : CriticalOffspring}
    {Q : Measure (Observations 5)} {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K)
    {u : Observations 5 → Name} (hu : Measurable u) :
    AEMeasurable (fun D ↦ crossingPotential K D (u D)) Q := by
  let Φ (t : TestInput) : ℝ≥0∞ :=
    if u t.observations ∈ t.rootSide then inverseBoundary t else 0
  refine hDis.measurable_mean Φ ?_
  have ha : Measurable (fun z : TestCode ↦ z.2.2.2.2.1) := by fun_prop
  exact Measurable.ite (measurableSet_listed ha (hu.comp measurable_decodedObservation))
    measurableTest_inverseBoundary measurable_const

private theorem measurable_observedConductance {e : Observations 5 → NamedEdge 5}
    (he : Measurable e) : Measurable (fun D : Observations 5 ↦ (D.conductance (e D) : ℝ)) := by
  intro s hs
  have ht : Measurable (fun z : TestCode ↦ z.2.1) := by fun_prop
  have hm : Measurable (fun z : TestCode ↦
      ((decodeTest z).observations.conductance (e (decodeTest z).observations) : ℝ≥0∞)) :=
    measurable_conductance_code ht (he.comp measurable_decodedObservation)
  exact (by simpa only [ENNReal.toReal_natCast] using hm.ennreal_toReal :
    Measurable (fun z : TestCode ↦
      ((decodeTest z).observations.conductance (e (decodeTest z).observations) : ℝ))) hs

private def namedPotentialEnergy (K : CutIntensity) (D : Observations 5) (e : NamedEdge 5) : ℝ≥0∞ :=
  let c := (D.conductance e : ℝ)
  let j := c * ((crossingPotential K D e.1.carrier).toReal -
    (crossingPotential K D e.2.carrier).toReal)
  ENNReal.ofReal (j ^ 2 / c)

-- Use the first slot of each edge to sum its energy once.
private theorem aemeasurable_outsideEnergy {p : CriticalOffspring}
    {Q : Measure (Observations 5)} {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K)
    (hNorm : RootNormalized Q K) (s : ℝ) :
    AEMeasurable (fun D ↦ outsideEnergy D (potentialCurrent K D) s) Q := by
  let e (n : ℕ) (D : Observations 5) := slotValue (candidateSlots D n)
  let A (n : ℕ) := {D | firstSlot (candidateSlots D) n ∧ s < rho (e n D).1.bond}
  let f (D : Observations 5) := ∑' n, (A n).indicator (fun D ↦ namedPotentialEnergy K D (e n D)) D
  have hf : AEMeasurable f Q := by
    apply AEMeasurable.tsum
    intro n
    have he : Measurable (e n) :=
      measurable_slotValue.comp ((measurable_pi_apply n).comp measurable_candidateSlots)
    have hcar := measurable_fst.comp measurable_terminalStar
    have hl := (aemeasurable_crossingPotential hDis
      (hcar.comp (measurable_fst.comp he))).ennreal_toReal
    have hr := (aemeasurable_crossingPotential hDis
      (hcar.comp (measurable_snd.comp he))).ennreal_toReal
    have hc := (measurable_observedConductance he).aemeasurable (μ := Q)
    have hsites := (measurable_snd.comp measurable_terminalStar).prodMk measurable_toward
    have hρ := (measurable_of_countable (fun xy : Site 5 × Site 5 ↦ rho s(xy.1, xy.2))).comp
      (hsites.comp (measurable_fst.comp he))
    exact (((hc.mul (hl.sub hr)).pow_const 2).div hc).ennreal_ofReal.indicator
      ((measurableSet_firstSlot measurable_candidateSlots n).inter
        (measurableSet_lt measurable_const hρ))
  apply hf.congr
  filter_upwards [exteriorGeometry_ae hDis hNorm] with D hD
  have hsum := tsum_listed (candidateSlots D) (fun e ↦ s < rho e.1.bond) (namedPotentialEnergy K D)
  rw [listed_candidateSlots hD] at hsum
  change f D = ∑' e : D.pairs, if s < rho e.val.1.bond then namedPotentialEnergy K D e.val else 0
  simp only [f, A, e, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← hsum, tsum_subtype, tsum_subtype D.pairs
    (fun v ↦ if s < rho v.1.bond then namedPotentialEnergy K D v else 0)]
  apply tsum_congr
  intro v
  by_cases hv : v ∈ D.pairs <;> by_cases hs : s < rho v.1.bond <;> simp [hv, hs]

private theorem crossingSum_crossingTest (select : Observations 5 → NamedEdge 5)
    (D : Observations 5) (A : Set Name) (b : Bool) :
    crossingSum (crossingTest select b) D A =
      if select D ∈ D.pairs ∧ forwardCrosses A (select D) b then (D.conductance (select D) : ℝ≥0∞)
      else 0 := by
  let e := select D
  by_cases h : e ∈ D.pairs ∧ forwardCrosses A e b
  · have he : e ∈ crossing D A := ⟨h.1, by
      cases b
      · exact Or.inr h.2
      · exact Or.inl h.2⟩
    let u : crossing D A := ⟨e, he⟩
    rw [ite_eq_left h, crossingSum, tsum_eq_single u]
    · change (D.conductance e : ℝ≥0∞) * (if e = e ∧ forwardCrosses A e b then 1 else 0) =
        (D.conductance e : ℝ≥0∞)
      simp [h.2]
    · intro v hv
      have hne : v.val ≠ e := fun hve ↦ hv (Subtype.ext hve)
      change (D.conductance v.val : ℝ≥0∞) *
        (if v.val = e ∧ forwardCrosses A e b then 1 else 0) = 0
      simp [hne]
  · rw [ite_eq_right h, crossingSum]
    apply ENNReal.tsum_eq_zero.mpr
    intro v
    have hn : ¬(v.val = e ∧ forwardCrosses A e b) := fun hv ↦ h ⟨hv.1 ▸ v.property.1, hv.2⟩
    change (D.conductance v.val : ℝ≥0∞) *
      (if v.val = e ∧ forwardCrosses A e b then 1 else 0) = 0
    simp [hn]

private theorem measurable_edgeTests {select : Observations 5 → NamedEdge 5}
    (hSelect : Measurable select) (b : Bool) :
    measurableTest (crossingTest select b) ∧ measurableTest (averageTest (crossingTest select b)) := by
  have ha : Measurable (fun z : TestCode ↦ z.2.2.2.2.1) := by fun_prop
  have hp : Measurable (fun z : TestCode ↦ z.2.2.2.1) := by fun_prop
  have ht : Measurable (fun z : TestCode ↦ z.2.1) := by fun_prop
  have he : Measurable (fun z : TestCode ↦ z.2.2.2.2.2) := by fun_prop
  have hs := hSelect.comp measurable_decodedObservation
  have hsep := measurableSet_crosses ha hs b
  have htest : measurableTest (crossingTest select b) :=
    Measurable.ite ((measurableSet_eq_fun he hs).inter hsep) measurable_const measurable_const
  refine ⟨htest, ?_⟩
  apply Measurable.ite ((measurableSet_eq_fun measurable_cutConductance_code measurable_const).union
    (measurableSet_eq_fun measurable_cutConductance_code measurable_const)) htest
  apply measurable_cutConductance_code.inv.mul
  simp_rw [crossingSum_crossingTest]
  exact Measurable.ite ((measurableSet_listed hp hs).inter hsep)
    (measurable_conductance_code ht hs) measurable_const

section GeneralDimension
variable [ambientStar : StarDimension]

-- The root side is finite and every one of its stars has finitely many incident edges.
private theorem cutConductance_actual {ω : SpatialSample starDim} (z : Draw ω) (hf : FiniteFibers ω)
    (hnames : Function.Injective z.1) (n : ℕ)
    (hroot : {w : List ℕ | w ∈ kestenTree ω.1 ∧ ¬(spine ω.1 (n + 1) <+: w)}.Finite)
    (hspine : namedSpineEdge ω z.1 n ∈ crossing (observed ω z) (kestenRootSide ω.1 z.1 n)) :
    cutConductance (observed ω z) (kestenRootSide ω.1 z.1 n) ≠ 0 ∧
      cutConductance (observed ω z) (kestenRootSide ω.1 z.1 n) ≠ ⊤ := by
  let D := observed ω z
  let A := kestenRootSide ω.1 z.1 n
  let rootStars := (fun v : Star (TreeSet ω) ↦ (z.1 (.inl v), SiteMap ω v.val)) '' rootSideStars ω.1 n
  have hstars : (rootSideStars ω.1 n).Finite := by
    apply (hroot.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    exact fun v hv ↦ ⟨v.property.1, hv⟩
  have hfinite : (crossing D A).Finite := by
    have hinc (v : Name × Site starDim) : (D.network.incident v).Finite :=
      finite_incident_candidates (hr := root_mem_ordinaryTree _) (f := z.1) (M := z.2) v
    apply ((hstars.image _ : rootStars.Finite).biUnion (fun v _ ↦ hinc v)).subset
    rintro e ⟨he, hsep⟩
    obtain ⟨⟨t, u⟩, hp, rfl⟩ := he
    let e := namedPair (SiteMap ω) z.1 (t, u)
    have he : e ∈ D.pairs := ⟨(t, u), hp, rfl⟩
    rcases hsep with h | h
    · have ht := (mem_kestenRootSide_iff ω.1 z.1 hnames n t.carrier).mp h.1
      exact Set.mem_biUnion (Set.mem_image_of_mem _ ht) ⟨he, Sym2.mem_iff.mpr (Or.inl rfl)⟩
    · have hu := (mem_kestenRootSide_iff ω.1 z.1 hnames n u.carrier).mp h.1
      exact Set.mem_biUnion (Set.mem_image_of_mem _ hu) ⟨he, Sym2.mem_iff.mpr (Or.inr rfl)⟩
  let spineEdge : crossing D A := ⟨namedSpineEdge ω z.1 n, hspine⟩
  have hpos : 0 < D.conductance spineEdge.val :=
    candidate_conductance_pos (hr := root_mem_ordinaryTree _) (f := z.1) (M := z.2) hf hspine.1
  change (∑' e : crossing D A, (D.conductance e.val : ℝ≥0∞)) ≠ 0 ∧
    (∑' e : crossing D A, (D.conductance e.val : ℝ≥0∞)) ≠ ⊤
  constructor
  · exact ne_of_gt ((by exact_mod_cast hpos : 0 < (D.conductance spineEdge.val : ℝ≥0∞)).trans_le
      (ENNReal.le_tsum (f := fun e : crossing D A ↦ (D.conductance e.val : ℝ≥0∞)) spineEdge))
  · let : Fintype (crossing D A) := hfinite.fintype
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun e _ ↦ ENNReal.natCast_ne_top (D.conductance e.val)

end GeneralDimension

private def badCutTest (t : TestInput) : ℝ≥0∞ :=
  if cutConductance t.observations t.rootSide = 0 ∨ cutConductance t.observations t.rootSide = ⊤
  then 1 else 0

private theorem measurable_badCutTest : measurableTest badCutTest :=
  Measurable.ite ((measurableSet_eq_fun measurable_cutConductance_code measurable_const).union
    (measurableSet_eq_fun measurable_cutConductance_code measurable_const)) measurable_const measurable_const

private theorem kestenValue_badCutTest_ae (p : CriticalOffspring) :
    kestenValue badCutTest =ᵐ[spatialLaw p starDim] 0 := by
  filter_upwards [finite_bondTerminals_ae p (show 4 < starDim by decide) (0 : Site starDim),
    Recurrence.spatial_spine_root_sides_finite_ae p starDim] with ω hf hroot
  unfold kestenValue
  rw [dite_eq_left (show FiniteFibers ω from hf)]
  apply (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf,
    namedSpineEdge_crossing_ae ω hf] with z hz hspine
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  obtain ⟨hzero, htop⟩ := cutConductance_actual z hf hz.1 n (hroot n) (hspine n)
  exact ite_eq_right (not_or.mpr ⟨hzero, htop⟩)

private theorem gradientRegularity_of_represents {p : CriticalOffspring}
    {Q : Measure (Observations 5)} {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K)
    (hNorm : RootNormalized Q K) : GradientRegularity Q K := by
  let select (n : ℕ) (D : Observations 5) := slotValue (candidateSlots D n)
  have hSelect (n : ℕ) : Measurable (select n) :=
    measurable_slotValue.comp ((measurable_pi_apply n).comp measurable_candidateSlots)
  have hcover : ∀ᵐ D ∂Q, ∀ e ∈ D.pairs, ∃ n, select n D = e := by
    filter_upwards [exteriorGeometry_ae hDis hNorm] with D hD e he
    rw [← listed_candidateSlots hD] at he
    obtain ⟨n, hn⟩ := he
    exact ⟨n, by unfold select; rw [hn]; rfl⟩
  refine ⟨⟨select, hcover, fun n b ↦ measurable_edgeTests (hSelect n) b⟩, ?_⟩
  have hon : onObservation Set.univ badCutTest = badCutTest := by
    funext t
    simp [onObservation]
  have hmass := hDis.setIntegral badCutTest measurable_badCutTest Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, hon, lintegral_congr_ae (kestenValue_badCutTest_ae p)] at hmass
  have hmean := (lintegral_eq_zero_iff' (hDis.measurable_mean _ measurable_badCutTest)).mp
    (hmass.trans lintegral_zero)
  filter_upwards [hcover, hmean] with D hc hm
  have hcount : D.pairs.Countable := (Set.countable_range (fun n ↦ select n D)).mono hc
  have hκ := Cut.measurable_cutConductance hcount
  have htest : Measurable (fun m : CutMark ↦ badCutTest ⟨D, m.rootSide, m.edge⟩) :=
    Measurable.ite ((measurableSet_eq_fun hκ measurable_const).union
      (measurableSet_eq_fun hκ measurable_const)) measurable_const measurable_const
  filter_upwards [(lintegral_eq_zero_iff htest).mp hm] with m h
  by_contra hbad
  have hb : cutConductance D m.rootSide = 0 ∨ cutConductance D m.rootSide = ⊤ := by
    simpa only [not_not] using not_and_or.mp hbad
  simp [badCutTest, hb] at h

end ObservableEdges

/-- The five-dimensional vertex-interlacement data, including the representation
of the conditional cut intensity and the two cited spatial estimates. -/
structure ZhuInterlacementInputs (p : CriticalOffspring) : Type (u + 1) where
  U : Type u
  inst : MeasurableSpace U
  ν : @Measure U inst
  view : U → Cut.SpatialTree 5
  K : Five.CutIntensity
  measurable_view : @Measurable U (Cut.SpatialTree 5) inst _ view
  palm : @Cut.PalmNormalized fiveStarDimension U inst p ν view
  cutting : @Cut.CuttingIdentityStatement fiveStarDimension U inst p ν view
  dis : Cut.RepresentsCutIntensity p (Five.observationLaw p) K
  norm : Cut.RootNormalized (Five.observationLaw p) K
  visit : Five.ZhuVisitBondDeficit p
  radius_tail : Cut.OrdinaryRadiusTail p
  hit_mass : @Cut.CubeHitMassBound U inst ν view

/-- The five-dimensional branch of Theorem 1.6 from the vertex-interlacement inputs. -/
theorem transience_of_zhu (p : CriticalOffspring) (Z : ZhuInterlacementInputs p) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  let : MeasurableSpace Z.U := Z.inst
  have hMoment := forestInverseMoment_of_spatial_bounds Z.radius_tail Z.hit_mass
  have hReg := gradientRegularity_of_represents Z.dis Z.norm
  have hOutside := outsideEstimate_proved Z.cutting Z.measurable_view Z.palm Z.dis hReg Z.norm
    Z.radius_tail Z.hit_mass
  exact transience_conditional_of_rootNormalized p Z.ν Z.view (observationLaw p) Z.K
    Z.cutting Z.measurable_view Z.palm Z.dis Z.norm hReg measurableTest_inverseBoundary hMoment
    hOutside (fun k ↦ aemeasurable_outsideEnergy Z.dis Z.norm (outsideScale k))
    (telescopeEstimate_proved p Z.K Z.dis Z.norm) (shellEstimate_proved p Z.visit)

/-- The original statement of Theorem 1.6, using interlacement inputs in dimension five. -/
theorem main_of_zhu (Z5 : ∀ p, ZhuInterlacementInputs p) :
    MainTheoremStatement :=
  ⟨fun p ↦ transience_of_zhu p (Z5 p), recurrence_unconditional⟩

end BRW

#print axioms BRW.transience_of_zhu
#print axioms BRW.main_of_zhu
