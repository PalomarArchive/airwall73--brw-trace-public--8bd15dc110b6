module

public import BRW.CutVisitExchange
public import BRW.MergedHits
import all BRW.ProofCutIntensity
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! Dec23 (4.6). Countably many observation-dependent selections suffice
for every finite set of named stars and every individual candidate. The
selections read the public lists only, without exposing parentage. -/

noncomputable section
open LatticeProb MeasureTheory TopologicalSpace
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five
open BRW.Cut (observationFinite terminalSites)
open private observationFinite_ae continuous_terminalSites from BRW.ProofCutIntensity
open BRW.Cut (listed)
open private measurableSet_allListed measurableSet_listed from BRW.ProofOutsideEstimate

attribute [local instance] Cut.cutIntensitySiteBorel Cut.cutIntensityNameBorel
  Cut.cutIntensityTerminalTopology Cut.cutIntensityTerminalSpace
  Cut.cutIntensityTerminalBorel Cut.cutIntensityTerminalPolish
  Cut.outsideTerminalInhabited Cut.outsideNameInhabited Cut.outsideProductMeasurableEq

variable [ambientStar : StarDimension]

abbrev SideCode := Finset (Site starDim) × OpenCode Name
abbrev EdgeCode := (Site starDim × Site starDim) × OpenCode (NamedEdge starDim)

def side (D : Observations starDim) (i : SideCode) : Set Name :=
  {u | u ∈ hitRegion i.2 ∧ ∃ x ∈ i.1, (u,x) ∈ D.stars}

def selected (D : Observations starDim) (i : EdgeCode) : Set (NamedEdge starDim) :=
  {e ∈ D.pairs | terminalSites e.1 = i.1 ∧ e ∈ hitRegion i.2}

theorem selections (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p,
      (∀ A : Set Name, A.Finite → A ⊆ Prod.fst '' D.stars → ∃ i, side D i = A) ∧
      (∀ e ∈ D.pairs, ∃ j, selected D j = {e}) := by
  filter_upwards [observationFinite_ae p] with D hd
  constructor
  · intro A ha hs
    have hex (u : A) : ∃ x, (u.val,x) ∈ D.stars := by
      obtain ⟨⟨v,x⟩,hv,he⟩ := hs u.property
      exact ⟨x,he ▸ hv⟩
    choose x hx using hex
    let _ := ha.fintype
    let B := Finset.univ.image x
    let S := {u : Name | ∃ y ∈ B, (u,y) ∈ D.stars}
    have hf : S.Finite := by
      have ht := B.finite_toSet.biUnion fun y _ ↦ hd.1 y
      refine (ht.image Prod.fst).subset ?_
      rintro u ⟨y,hy,hu⟩
      exact ⟨(u,y), Set.mem_biUnion hy ⟨hu,rfl⟩,rfl⟩
    obtain ⟨L,hL⟩ := code_on_finite S A hf ha
    refine ⟨(B,L), Set.Subset.antisymm (fun u hu ↦ (hL u hu.2).mp hu.1) ?_⟩
    intro u hu
    have h : u ∈ S := ⟨x ⟨u,hu⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hx ⟨u,hu⟩⟩
    exact ⟨(hL u h).mpr hu,h⟩
  · intro e he
    obtain ⟨L,hL⟩ := code_on_finite _ {e} (hd.2.2 (terminalSites e.1)) (Set.finite_singleton _)
    exact ⟨(terminalSites e.1,L), Set.Subset.antisymm
      (fun f hf ↦ (hL _ ⟨hf.1,hf.2.1⟩).mp hf.2.2)
      (Set.singleton_subset_iff.mpr ⟨he,rfl,(hL _ ⟨he,rfl⟩).mpr rfl⟩)⟩

def occursTest (i : SideCode) (t : TestInput) : ℝ≥0∞ :=
  if t.rootSide = side t.observations i then 1 else 0

def jointTest (i : SideCode) (j : EdgeCode) (t : TestInput) : ℝ≥0∞ :=
  if t.rootSide = side t.observations i ∧ t.edge ∈ selected t.observations j then 1 else 0

theorem measurable_side_eq (i : SideCode) :
    MeasurableSet {z : TestCode | (decodeTest z).rootSide = side (decodeTest z).observations i} := by
  let S (z : TestCode) := z.1
  let A (z : TestCode) := z.2.2.2.2.1
  have hA : Measurable A := by unfold A; fun_prop
  have hS : Measurable S := measurable_fst
  have hL := (open_hitRegion i.2).measurableSet
  have h₁ : MeasurableSet {z : TestCode | ∀ u ∈ listed (A z),
      u ∈ hitRegion i.2 ∧ ∃ x ∈ i.1, (u,x) ∈ listed (S z)} := by
    refine measurableSet_allListed hA (P := fun z u ↦ u ∈ hitRegion i.2 ∧
      ∃ x ∈ i.1, (u,x) ∈ listed (S z)) ?_
    simp only [Set.ofPred_and,Set.ofPred_exists]
    exact (measurable_snd hL).inter (.iUnion fun x ↦ (MeasurableSet.const _).inter
      (measurableSet_listed (hS.comp measurable_fst) (measurable_snd.prodMk measurable_const)))
  have h₂ : MeasurableSet {z : TestCode | ∀ a ∈ listed (S z),
      a.1 ∈ hitRegion i.2 ∧ a.2 ∈ i.1 → a.1 ∈ listed (A z)} := by
    refine measurableSet_allListed hS (P := fun z a ↦ a.1 ∈ hitRegion i.2 ∧
      a.2 ∈ i.1 → a.1 ∈ listed (A z)) ?_
    have hn : Measurable (fun q : TestCode × (Name × Site starDim) ↦ q.2.1) :=
      measurable_fst.comp measurable_snd
    have hm := (hn hL).inter ((measurable_snd.comp measurable_snd) i.1.measurableSet)
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact hm.compl.union (measurableSet_listed (hA.comp measurable_fst) hn)
  convert h₁.inter h₂ using 1
  ext z
  change listed (A z) = {u | u ∈ hitRegion i.2 ∧ ∃ x ∈ i.1, (u,x) ∈ listed (S z)} ↔ _
  constructor
  · intro he
    exact ⟨fun u hu ↦ he.subset hu,fun a ha h ↦ he.symm.subset
      (show a.1 ∈ {u | u ∈ hitRegion i.2 ∧ ∃ x ∈ i.1, (u,x) ∈ listed (S z)}
        from ⟨h.1,a.2,h.2,ha⟩)⟩
  · rintro ⟨h₁,h₂⟩
    refine Set.Subset.antisymm h₁ ?_
    rintro u ⟨hu,x,hx,ha⟩
    exact h₂ (u,x) ha ⟨hu,hx⟩

theorem measurable_occursTest (i : SideCode) : measurableTest (occursTest i) :=
  Measurable.ite (measurable_side_eq i) measurable_const measurable_const

theorem measurable_jointTest (i : SideCode) (j : EdgeCode) : measurableTest (jointTest i j) := by
  have he : Measurable (fun z : TestCode ↦ z.2.2.2.2.2) := by fun_prop
  have hp : Measurable (fun z : TestCode ↦ z.2.2.2.1) := by fun_prop
  exact Measurable.ite ((measurable_side_eq i).inter
    ((measurableSet_listed hp he).inter
      ((measurableSet_eq_fun (continuous_terminalSites.measurable.comp
        (measurable_fst.comp he)) measurable_const).inter
        (he (open_hitRegion j.2).measurableSet)))) measurable_const measurable_const

end BRW.Merged.Star
