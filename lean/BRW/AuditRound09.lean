module

public import BRW.CutVisitExchange
import all BRW.ProofOutsideEstimate

@[expose] public section

open LatticeProb MeasureTheory BRW BRW.Cut
open scoped Classical ENNReal

#print axioms BRW.Cut.exchange_onObservation_visits
#print axioms BRW.Cut.cutGradient_ae_of_visitCut
#print axioms BRW.exists_cutIntensity_reffree
#print axioms BRW.Cut.exchange_onObservation
#print axioms BRW.exists_cutIntensity

#print axioms BRW.Cut.measurableTest_average
#print axioms BRW.Cut.exchange_onObservation_visits_paper
#print axioms BRW.Cut.exchange_visits
#print axioms BRW.Cut.conditional_exchange_visits
#print axioms BRW.Cut.conditional_exchange_visits_paper
#print axioms BRW.Cut.exists_spineCurrent_reffree

noncomputable section
namespace Round09

def bond : Sym2 (Site 5) := s(0, Pi.single (0 : Fin 5) (1 : ℤ))
def l : NamedTerminal 5 :=
  ⟨⟨1 / 3, by constructor <;> norm_num⟩, 0, (bondEnds bond).1, (bondEnds bond).2⟩
def r : NamedTerminal 5 :=
  ⟨⟨2 / 3, by constructor <;> norm_num⟩, 1, (bondEnds bond).2, (bondEnds bond).1⟩
def edge : NamedEdge 5 := (l, r)
def D : Observations 5 :=
  ⟨{(0, l.site), (1, r.site)}, {l, r}, 0, {edge}⟩
def A : Set Name := {0}

-- This test reads all three arguments. Reversing the supplied last edge
-- gives zero before averaging and three after averaging.
def probe (t : TestInput) : ℝ≥0∞ :=
  if t.edge = edge ∧ t.observations.root ∈ t.rootSide then 3 else 0

section
open private measurableSet_listed from BRW.ProofOutsideEstimate
attribute [local instance] Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideNameInhabited Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq

theorem probe_measurable : measurableTest probe := by
  have he : Measurable (fun z : TestCode ↦ z.2.2.2.2.2) := by fun_prop
  have ha : Measurable (fun z : TestCode ↦ z.2.2.2.2.1) := by fun_prop
  have hr : Measurable (fun z : TestCode ↦ z.2.2.1) := by fun_prop
  exact Measurable.ite ((measurableSet_eq_fun he (measurable_const (a := edge))).inter
    (measurableSet_listed ha hr)) measurable_const measurable_const
end

theorem average_measurable : measurableTest (averageTest probe) :=
  measurableTest_average probe_measurable

private theorem lr : l ≠ r := fun h ↦
  zero_ne_one (congrArg NamedTerminal.carrier h : (0 : Name) = 1)

theorem one_edge : crossing D A = {edge} := by
  ext e
  change (e ∈ ({edge} : Set (NamedEdge 5)) ∧ _) ↔ e ∈ ({edge} : Set (NamedEdge 5))
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rw [Set.mem_singleton_iff.mp h]
  exact Or.inl ⟨rfl, one_ne_zero⟩

theorem conductance : D.conductance edge = 8 := by
  have ht : D.terminalsOn edge.1.bond = {l, r} := by
    ext t
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases Set.mem_insert_iff.mp h with h | h
    · rw [h]; rfl
    · rw [Set.mem_singleton_iff.mp h]
      exact Sym2.eq_swap
  rw [Observations.conductance, ht, Set.ncard_pair lr]

private theorem singleton_sum (f : NamedEdge 5 → ℝ≥0∞) :
    (∑' i : crossing D A, f i.val) = f edge := by
  rw [one_edge]
  let u : ({edge} : Set (NamedEdge 5)) := ⟨edge, rfl⟩
  rw [tsum_eq_single u]
  intro i hi
  exact (hi (Subtype.ext i.property)).elim

theorem kappa : cutConductance D A = 8 := by
  rw [cutConductance, singleton_sum (fun e ↦ (D.conductance e : ℝ≥0∞)), conductance]
  norm_num

theorem normalizer : (cutConductance D A)⁻¹ = 1 / 8 := by rw [kappa, one_div]

theorem numerator : crossingSum probe D A = 24 := by
  rw [crossingSum, singleton_sum (fun e ↦ (D.conductance e : ℝ≥0∞) * probe ⟨D, A, e⟩),
    conductance, show probe ⟨D, A, edge⟩ = 3 from ite_eq_left ⟨rfl, rfl⟩]
  norm_num

theorem normalized (e : NamedEdge 5) :
    averageTest probe ⟨D, A, e⟩ = 3 ∧ paperAverage probe ⟨D, A, e⟩ = 3 := by
  have h : (8 : ℝ≥0∞)⁻¹ * 24 = 3 := by
    rw [show (24 : ℝ≥0∞) = 8 * 3 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  norm_num [averageTest, paperAverage, kappa, numerator, h]

-- An independent measurability check at this observation, using only
-- the singleton calculation, without the general averaging theorem.
local instance : MeasurableSpace (NamedTerminal 5) := @Cut.outsideTerminalMeasurable fiveStarDimension

theorem fixed_average_measurable :
    Measurable (fun e : NamedEdge 5 ↦ averageTest probe ⟨D, A, e⟩) := by
  have h : (fun e : NamedEdge 5 ↦ averageTest probe ⟨D, A, e⟩) = fun _ ↦ 3 :=
    funext fun e ↦ (normalized e).1
  rw [h]
  exact measurable_const

-- A listing with repeated copies of the sole pair must still count it once.
open BRW.Cut (entries)

def two {α : Type} (a b : α) : Slots α :=
  fun n ↦ if n = 0 then .inr a else .inr b

private theorem entries_two {α : Type} (a b : α) : entries (two a b) = {a, b} := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    by_cases h : n = 0
    · exact Or.inl (Sum.inr.inj ((ite_eq_left h).symm.trans hn)).symm
    · exact Or.inr (Sum.inr.inj ((ite_eq_right h).symm.trans hn)).symm
  · rintro (rfl | h)
    · exact ⟨0, ite_eq_left rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨1, ite_eq_right one_ne_zero⟩

def code : TestCode :=
  (two (0, l.site) (1, r.site), two l r, 0, two edge edge, two 0 0, edge.swap)

theorem repeated_pair :
    probe (decodeTest code) = 0 ∧ averageTest probe (decodeTest code) = 3 := by
  have hd : decodeTest code = ⟨D, A, edge.swap⟩ := by
    simp [code, decodeTest, entries_two, D, A]
  rw [hd]
  exact ⟨ite_eq_right (fun h ↦ lr (congrArg Prod.snd h.1)), (normalized _).1⟩

theorem exceptional (Φ : TestInput → ℝ≥0∞) (t : TestInput)
    (h : cutConductance t.observations t.rootSide = 0 ∨
      cutConductance t.observations t.rootSide = ⊤) :
    averageTest Φ t = Φ t ∧ paperAverage Φ t = 0 := by
  refine ⟨ite_eq_left h, ?_⟩
  rcases h with h | h <;> simp [paperAverage, h]

#check probe_measurable
#check average_measurable
#check one_edge
#check conductance
#check kappa
#check normalizer
#check numerator
#check normalized
#check fixed_average_measurable
#check repeated_pair
#check exceptional
#print axioms Round09.average_measurable
#print axioms Round09.normalized
#print axioms Round09.fixed_average_measurable
#print axioms Round09.repeated_pair
#print axioms Round09.exceptional

end Round09
