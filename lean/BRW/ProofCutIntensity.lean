module

public import BRW.TransienceConditional
public import BRW.ProofCuttingIdentity
public import Mathlib.Probability.Kernel.Disintegration.Integral
import all BRW.ProofCuttingIdentity
import all BRW.ObservationTransferFive
import all BRW.ObservationMeasurabilityFive

@[expose] public section

/-! Disintegrate the expected spine-cut counting measure one spine level at
a time. The listing space is standard Borel. On the actual observations,
finite spatial fibres let countably many observable tests recover all the
listed data, so the conditional laws are concentrated on the right observation. -/

noncomputable section

open Filter LatticeProb MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Classical ENNReal ProbabilityTheory Topology

namespace BRW.Cut

variable [ambientStar : StarDimension]

open BRW.Cut (Forest.toSlots)
open private Forest.measurable_toSlots Forest.listed_toSlots from BRW.ProofCuttingIdentity
open BRW.Cut (observationListing)
open private measurable_observationListing decode_observationListing measurable_namedTerminal
  from BRW.ObservationMeasurabilityFive
open private measurable_rootHit kestenValue_rootHit from BRW.ObservationTransferFive

abbrev TreeAddress := List ℕ
abbrev TerminalIndex := TreeAddress × Bool
abbrev PairIndex := TerminalIndex × TerminalIndex
abbrev Coding.Bond := Sym2 (Site starDim)
open Coding (Bond)
abbrev Names := (TreeAddress ⊕ TerminalIndex) → Name
abbrev Completion := Bond → Finset PairIndex
abbrev Seed := Names × Completion
abbrev Sample := SpatialSample starDim

local instance cutIntensityTerminalSpace : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap (fun t ↦ (t.name, t.carrier, t.site, t.toward)) inferInstance

local instance cutIntensityAddressSpace : MeasurableSpace TreeAddress := ⊤
local instance cutIntensityAddressDiscrete : DiscreteMeasurableSpace TreeAddress := ⟨fun _ ↦ trivial⟩
local instance cutIntensityTerminalEncodable : Encodable TerminalIndex := inferInstanceAs
  (Encodable (List ℕ × Bool))
local instance cutIntensityPairEncodable : Encodable (Bond × PairIndex) := Encodable.ofCountable _

def carrierAddress (t : TerminalIndex) : TreeAddress :=
  if t.2 = true then t.1 else t.1.dropLast

def towardAddress (t : TerminalIndex) : TreeAddress :=
  if t.2 = true then t.1.dropLast else t.1

def terminalRecord (ω : Sample) (f : Names) (t : TerminalIndex) : NamedTerminal starDim :=
  ⟨f (.inr t), f (.inl (carrierAddress t)),
    Five.SiteMap ω (carrierAddress t), Five.SiteMap ω (towardAddress t)⟩

private theorem measurable_isStar (w : TreeAddress) :
    MeasurableSet {ω : Sample | IsStar (Five.TreeSet ω) w} := by
  change MeasurableSet {ω : Sample | w = [] ∨ ∃ j : ℕ, w ++ [j] ∈ kestenTree ω.1}
  simp only [Set.ofPred_or, Set.ofPred_exists]
  exact (MeasurableSet.const _).union (.iUnion fun j ↦
    (measurableSet_mem_kestenTree (w ++ [j])).preimage measurable_fst)

private theorem measurable_star (w : TreeAddress) :
    MeasurableSet {ω : Sample | w ∈ Five.TreeSet ω ∧ IsStar (Five.TreeSet ω) w} :=
  ((measurableSet_mem_kestenTree w).preimage measurable_fst).inter (measurable_isStar w)

private theorem measurable_terminal (t : TerminalIndex) :
    MeasurableSet {ω : Sample | IsTerminal (Five.TreeSet ω) t} := by
  have hw : MeasurableSet {ω : Sample | t.1 ∈ Five.TreeSet ω} :=
    (measurableSet_mem_kestenTree t.1).preimage measurable_fst
  have hp : MeasurableSet {ω : Sample | t.1.dropLast ∈ Five.TreeSet ω} :=
    (measurableSet_mem_kestenTree t.1.dropLast).preimage measurable_fst
  have hs : MeasurableSet {ω : Sample | t.2 = true → IsStar (Five.TreeSet ω) t.1} := by
    exact (MeasurableSet.const (t.2 = true)).himp (measurable_isStar t.1)
  exact ((MeasurableSet.const _).inter (hw.inter hp)).inter hs

private theorem measurable_positionAt (w : TreeAddress) :
    Measurable (fun ω : Sample ↦ Five.SiteMap ω w) :=
  (measurable_position 0 w).comp measurable_snd

def terminalSide (ω : Sample) (b : Bond) (left : Bool) : Set TerminalIndex :=
  {t | IsTerminal (Five.TreeSet ω) t ∧
    s(Five.SiteMap ω t.1.dropLast, Five.SiteMap ω t.1) = b ∧
    (Five.SiteMap ω (carrierAddress t) = (bondEnds b).1 ↔ left = true)}

private theorem mem_terminalSide (ω : Sample) (b : Bond) (left : Bool)
    (t : Terminal (Five.TreeSet ω)) :
    t.val ∈ terminalSide ω b left ↔ t.bond (Five.SiteMap ω) = b ∧
      (t.site (Five.SiteMap ω) = (bondEnds b).1 ↔ left = true) := by
  have hsite : t.site (Five.SiteMap ω) = Five.SiteMap ω (carrierAddress t.val) := by
    by_cases h : t.val.2 = true <;> simp [Terminal.site, Terminal.carrier, carrierAddress, h]
  simp only [terminalSide, Set.mem_ofPred_eq, t.property, true_and, Terminal.bond, hsite]

private theorem measurable_terminalSide (b : Bond) (left : Bool) (t : TerminalIndex) :
    MeasurableSet {ω : Sample | t ∈ terminalSide ω b left} := by
  have hb : MeasurableSet {ω : Sample | s(Five.SiteMap ω t.1.dropLast, Five.SiteMap ω t.1) = b} :=
    ((measurable_of_countable (f := fun xy : Site starDim × Site starDim ↦ (s(xy.1, xy.2) = b))).comp
      ((measurable_positionAt t.1.dropLast).prodMk (measurable_positionAt t.1))).setOf
  have hs := measurableSet_eq_fun (measurable_positionAt (carrierAddress t))
    (measurable_const (a := (bondEnds b).1))
  exact (measurable_terminal t).inter (hb.inter (hs.iff (MeasurableSet.const _)))

private theorem finite_terminalSide (ω : Sample) (hf : Five.FiniteFibers ω) (b : Bond) (left : Bool) :
    (terminalSide ω b left).Finite := by
  refine ((hf b).image Subtype.val).subset ?_
  intro t ht
  exact ⟨⟨t, ht.1⟩, ht.2.1, rfl⟩

def finiteSide (ω : Sample) (b : Bond) (left : Bool) : Finset TerminalIndex :=
  if h : (terminalSide ω b left).Finite then h.toFinset else ∅

private theorem measurable_finiteSide (b : Bond) (left : Bool) :
    Measurable (fun ω ↦ finiteSide ω b left) := by
  apply measurable_to_countable'
  intro f
  have he (g : Finset TerminalIndex) : MeasurableSet {ω : Sample | terminalSide ω b left = ↑g} := by
    simp only [Set.ext_iff, Set.ofPred_forall]
    exact .iInter fun t ↦ (measurable_terminalSide b left t).iff (MeasurableSet.const _)
  have hfin : MeasurableSet {ω : Sample | (terminalSide ω b left).Finite} := by
    have heq : {ω : Sample | (terminalSide ω b left).Finite} =
        ⋃ f : Finset TerminalIndex, {ω : Sample | terminalSide ω b left = ↑f} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨h.toFinset, h.coe_toFinset.symm⟩, fun ⟨f, h⟩ ↦ h ▸ f.finite_toSet⟩
    rw [heq]
    exact .iUnion he
  have heq : {ω : Sample | finiteSide ω b left = f} =
      {ω : Sample | terminalSide ω b left = ↑f} ∪
        ({ω : Sample | (terminalSide ω b left).Finite}ᶜ ∩ {ω : Sample | ∅ = f}) := by
    ext ω
    by_cases hf : (terminalSide ω b left).Finite
    · simp only [finiteSide, mem_union, mem_inter_iff, mem_compl_iff,
        mem_ofPred_eq, hf, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ hf.coe_toFinset.symm.trans (congrArg (fun g : Finset TerminalIndex ↦ (g : Set TerminalIndex)) h),
        fun h ↦ Finset.coe_injective (hf.coe_toFinset.trans h)⟩
    · have hn : terminalSide ω b left ≠ ↑f := fun h ↦ hf (h ▸ f.finite_toSet)
      simp [finiteSide, hf, hn]
  change MeasurableSet {ω : Sample | finiteSide ω b left = f}
  rw [heq]
  exact (he f).union (hfin.compl.inter (MeasurableSet.const _))

def truePartners (t u : TerminalIndex) : Prop :=
  t.1 = u.1 ∧ (!t.2) = u.2

def pairIndexEmbedding {L R : Finset TerminalIndex} : (↥L × ↥R) ↪ PairIndex where
  toFun q := (q.1.val, q.2.val)
  inj' _ _ h := Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

def indexTruth (L R : Finset TerminalIndex) : Finset (↥L × ↥R) :=
  Finset.univ.filter fun q ↦ truePartners q.1.val q.2.val

private theorem indexTruth_matching (L R : Finset TerminalIndex) :
    Shearer.IsMatching (indexTruth L R) := by
  have unique {t u v : TerminalIndex} (hu : truePartners t u) (hv : truePartners t v) : u = v :=
    Prod.ext (hu.1.symm.trans hv.1) (hu.2.symm.trans hv.2)
  have symm {t u : TerminalIndex} (h : truePartners t u) : truePartners u t :=
    ⟨h.1.symm, by rw [← h.2, Bool.not_not]⟩
  have hmem {q : ↥L × ↥R} (h : q ∈ indexTruth L R) : truePartners q.1.val q.2.val :=
    (Finset.mem_filter.mp h).2
  constructor
  · intro q hq r hr he
    exact Prod.ext he (Subtype.ext (unique (hmem hq) (he ▸ hmem hr)))
  · intro q hq r hr he
    exact Prod.ext (Subtype.ext (unique (symm (hmem hq)) (he ▸ symm (hmem hr)))) he

def indexedBondLaw (sides : Finset TerminalIndex × Finset TerminalIndex) :
    Measure (Finset PairIndex) :=
  (Shearer.conditionedLaw (indexTruth sides.1 sides.2)).map (Finset.map pairIndexEmbedding)

instance indexedBondLaw_probability (sides : Finset TerminalIndex × Finset TerminalIndex) :
    IsProbabilityMeasure (indexedBondLaw sides) := by
  let _ := Shearer.conditionedLaw_probability _ (indexTruth_matching sides.1 sides.2)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr ‹_›

def completionGivenTree (ω : Sample) : Measure Completion :=
  Measure.infinitePi fun b ↦ indexedBondLaw (finiteSide ω b true, finiteSide ω b false)

instance (ω : Sample) : IsProbabilityMeasure (completionGivenTree ω) := by
  unfold completionGivenTree
  infer_instance

theorem measurable_completionGivenTree : Measurable completionGivenTree := by
  let C : Bond → Set (Set (Finset PairIndex)) := fun _ ↦ {s | MeasurableSet s}
  have hgen : (inferInstance : MeasurableSpace Completion) = .generateFrom (squareCylinders C) :=
    generateFrom_squareCylinders.symm
  have hpi : IsPiSystem (squareCylinders C) := by
    apply isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
    intro b
    change MeasurableSet (Set.univ : Set (Finset PairIndex))
    exact MeasurableSet.univ
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hpi ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have ht' : ∀ b, MeasurableSet (t b) := fun b ↦ ht b (Set.mem_univ b)
  simp only [completionGivenTree, Measure.infinitePi_pi _ (fun b _ ↦ ht' b)]
  exact Finset.measurable_fun_prod _ fun b _ ↦ (Measure.measurable_coe (ht' b)).comp
    ((measurable_of_countable indexedBondLaw).comp
      ((measurable_finiteSide b true).prodMk (measurable_finiteSide b false)))

def completionKernel : Kernel Sample Completion :=
  ⟨completionGivenTree, measurable_completionGivenTree⟩

instance : IsMarkovKernel completionKernel :=
  ⟨fun ω ↦ inferInstanceAs (IsProbabilityMeasure (completionGivenTree ω))⟩

def seedKernel : Kernel Sample Seed :=
  (Kernel.const Sample (nameLaw (TreeAddress ⊕ TerminalIndex))).prod completionKernel

instance : IsMarkovKernel seedKernel := inferInstanceAs
  (IsMarkovKernel ((Kernel.const Sample (nameLaw (TreeAddress ⊕ TerminalIndex))).prod completionKernel))

def encodePair (ω : Sample) (b : Bond) :
    (LeftTerminal (Five.TreeSet ω) (Five.SiteMap ω) b ×
      RightTerminal (Five.TreeSet ω) (Five.SiteMap ω) b) ↪ PairIndex where
  toFun q := (q.1.val.val, q.2.val.val)
  inj' _ _ h := Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst h)))
    (Subtype.ext (Subtype.ext (congrArg Prod.snd h)))

def encodeCompletion (ω : Sample)
    (M : BondDraw (Five.TreeSet ω) (Five.SiteMap ω)) : Completion :=
  fun b ↦ (M b).map (encodePair ω b)

private theorem measurable_encodeCompletion (ω : Sample) : Measurable (encodeCompletion ω) :=
  Measurable.of_eval fun b ↦ (measurable_of_countable
    (Finset.map (encodePair ω b))).comp (measurable_pi_apply b)

def restrictNameIndex (ω : Sample) :
    Star (Five.TreeSet ω) ⊕ Terminal (Five.TreeSet ω) → TreeAddress ⊕ TerminalIndex :=
  Sum.map Subtype.val Subtype.val

def restrictNames (ω : Sample) (f : Names) : TreeNames (Five.TreeSet ω) :=
  f ∘ restrictNameIndex ω

private theorem measurable_restrictNames (ω : Sample) : Measurable (restrictNames ω) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (restrictNameIndex ω i)

private theorem map_restrictNames (ω : Sample) :
    (nameLaw (TreeAddress ⊕ TerminalIndex)).map (restrictNames ω) =
      nameLaw (Star (Five.TreeSet ω) ⊕ Terminal (Five.TreeSet ω)) :=
  Measure.map_infinitePi_infinitePi_of_inj
    (Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩)

private def sideEquiv (ω : Sample) (hf : Five.FiniteFibers ω) (b : Bond) (left : Bool) :
    {t : Terminal (Five.TreeSet ω) // t.bond (Five.SiteMap ω) = b ∧
      (t.site (Five.SiteMap ω) = (bondEnds b).1 ↔ left = true)} ≃ ↥(finiteSide ω b left) where
  toFun t := ⟨t.val.val, by
    rw [finiteSide, dite_eq_left (finite_terminalSide ω hf b left), Set.Finite.mem_toFinset]
    exact (mem_terminalSide ω b left t.val).mpr t.property⟩
  invFun t := by
    have h := finite_terminalSide ω hf b left
    have hside : finiteSide ω b left = h.toFinset := dite_eq_left h
    have hv : t.val ∈ h.toFinset := (congrArg (fun f : Finset TerminalIndex ↦ t.val ∈ f) hside).mp t.property
    have ht := h.mem_toFinset.mp hv
    exact ⟨⟨t.val, ht.1⟩, (mem_terminalSide ω b left ⟨t.val, ht.1⟩).mp ht⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem indexedBondLaw_eq (ω : Sample) (hf : Five.FiniteFibers ω) (b : Bond) :
    let _ := leftTerminalFintype (Five.TreeSet ω) (Five.SiteMap ω) b (hf b)
    let _ := rightTerminalFintype (Five.TreeSet ω) (Five.SiteMap ω) b (hf b)
    indexedBondLaw (finiteSide ω b true, finiteSide ω b false) =
      (Shearer.conditionedLaw (treeTruePairs (Five.TreeSet ω) (Five.SiteMap ω) hf b)).map
        (Finset.map (encodePair ω b)) := by
  let T := Five.TreeSet ω
  let S := Five.SiteMap ω
  let := leftTerminalFintype T S b (hf b)
  let := rightTerminalFintype T S b (hf b)
  let eL : LeftTerminal T S b ≃ ↥(finiteSide ω b true) :=
    (Equiv.subtypeEquivRight fun _ ↦ by simp [S]).trans (sideEquiv ω hf b true)
  let eR : RightTerminal T S b ≃ ↥(finiteSide ω b false) :=
    (Equiv.subtypeEquivRight fun _ ↦ by simp [S]).trans (sideEquiv ω hf b false)
  let e := eL.prodCongr eR
  let q := treeTruePairs T S hf b
  have he (u : LeftTerminal T S b × RightTerminal T S b) :
      truePartners (e u).1.val (e u).2.val ↔ TruePair u.1.val u.2.val := by
    simp [e, eL, eR, sideEquiv, Equiv.subtypeEquivRight_apply, truePartners, TruePair]
  have hq : e.finsetCongr q = indexTruth _ _ := by
    ext v
    change v ∈ q.map e.toEmbedding ↔ _
    rw [Finset.mem_map]
    simp only [indexTruth, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (he u).mpr ((mem_bondTruePairs T S b).mp hu)
    · intro hv
      refine ⟨e.symm v, (mem_bondTruePairs T S b).mpr ((he _).mp ?_), e.apply_symm_apply v⟩
      rwa [e.apply_symm_apply]
  change (Shearer.conditionedLaw (indexTruth _ _)).map (Finset.map pairIndexEmbedding) =
    (Shearer.conditionedLaw q).map _
  rw [← hq, ← conditionedLaw_relabel eL eR q,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext m
  rw [Function.comp_apply]
  change (m.map e.toEmbedding).map pairIndexEmbedding = m.map (encodePair ω b)
  rw [Finset.map_map]
  congr 1

private theorem map_encodeCompletion (ω : Sample) (hf : Five.FiniteFibers ω) :
    (treeCompletionLaw (Five.TreeSet ω) (Five.SiteMap ω) hf).map (encodeCompletion ω) =
      completionKernel ω := by
  let T := Five.TreeSet ω
  let S := Five.SiteMap ω
  let (b : Bond) := leftTerminalFintype T S b (hf b)
  let (b : Bond) := rightTerminalFintype T S b (hf b)
  let (b : Bond) := Shearer.conditionedLaw_probability _ (treeTruePairs_matching T S hf b)
  unfold treeCompletionLaw Shearer.independentCompletions encodeCompletion
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
  change Measure.infinitePi _ = completionGivenTree ω
  unfold completionGivenTree
  exact congrArg Measure.infinitePi (funext fun b ↦ (indexedBondLaw_eq ω hf b).symm)

def spineTest (ω : Sample) (z : Five.Draw ω) (n : ℕ) : TestInput :=
  ⟨Five.observed ω z, kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩

private theorem measurable_spineTest (ω : Sample) (n : ℕ)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    Measurable (fun z : Five.Draw ω ↦ Φ (spineTest ω z n)) := by
  let T := Five.TreeSet ω
  let S := Five.SiteMap ω
  let hr : [] ∈ T := root_mem_ordinaryTree _
  let : Encodable (Star T) := Encodable.ofCountable _
  let c (z : Five.Draw ω) := observationListing S hr z
  let a (z : Five.Draw ω) := Forest.toSlots (fun w : Star T ↦ w ∈ rootSideStars ω.1 n)
    (fun w ↦ z.1 (.inl w))
  have hc : Measurable c := measurable_observationListing S hr
  have ha : Measurable a := Forest.measurable_toSlots (fun _ ↦ MeasurableSet.const _)
    (fun w ↦ (measurable_pi_apply (Sum.inl w : Star T ⊕ Terminal T)).comp measurable_fst)
  have he : Measurable (fun z : Five.Draw ω ↦ namedSpineEdge ω z.1 n) := by
    have hp := measurable_namedTerminal S (spineParentTerminal ω.1 n)
    have hq := measurable_namedTerminal S (spineChildTerminal ω.1 n)
    have hor (z : Five.Draw ω) :
        (namedTerminal S z.1 (spineParentTerminal ω.1 n)).site =
          (bondEnds (namedTerminal S z.1 (spineParentTerminal ω.1 n)).bond).1 ↔
        (spineParentTerminal ω.1 n).site S =
          (bondEnds ((spineParentTerminal ω.1 n).bond S)).1 := by
      rw [namedTerminal_bond]
      rfl
    by_cases h : (spineParentTerminal ω.1 n).site S =
        (bondEnds ((spineParentTerminal ω.1 n).bond S)).1
    · have heq (z : Five.Draw ω) : namedSpineEdge ω z.1 n =
          (namedTerminal S z.1 (spineParentTerminal ω.1 n), namedTerminal S z.1 (spineChildTerminal ω.1 n)) :=
        ite_eq_left ((hor z).mpr h)
      simpa only [heq] using hp.prodMk hq
    · have heq (z : Five.Draw ω) : namedSpineEdge ω z.1 n =
          (namedTerminal S z.1 (spineChildTerminal ω.1 n), namedTerminal S z.1 (spineParentTerminal ω.1 n)) :=
        ite_eq_right (fun hz ↦ h ((hor z).mp hz))
      simpa only [heq] using hq.prodMk hp
  let code (z : Five.Draw ω) : TestCode :=
    ((c z).1, (c z).2.1, (c z).2.2.1, (c z).2.2.2.1, a z, namedSpineEdge ω z.1 n)
  have hcode : Measurable code :=
    hc.fst.prodMk (hc.snd.fst.prodMk (hc.snd.snd.fst.prodMk
      (hc.snd.snd.snd.fst.prodMk (ha.prodMk he))))
  have hdec (z : Five.Draw ω) : decodeTest (code z) = spineTest ω z n := by
    have hside : {u | ∃ k, a z k = Sum.inr u} = kestenRootSide ω.1 z.1 n := by
      ext u
      rw [Set.mem_ofPred_eq, Forest.listed_toSlots, kestenRootSide, Set.mem_image]
      exact exists_congr fun _ ↦ and_congr_right' eq_comm
    change TestInput.mk (decodeTest (c z)).observations {u | ∃ k, a z k = Sum.inr u} _ = _
    rw [decode_observationListing, hside]
    rfl
  have hm : Measurable (fun z ↦ Φ (decodeTest (code z))) := hΦ.comp hcode
  simpa only [hdec] using hm

private theorem measurable_spineAddress (n : ℕ) :
    Measurable (fun ω : Sample ↦ spine ω.1 n) := by
  apply measurable_to_countable'
  intro w
  convert (measurableSet_eq_spine w n).preimage (measurable_fst (β := StepField starDim)) using 1
  ext ω
  exact eq_comm

def orientedPair (ω : Sample) (w : TreeAddress) : PairIndex :=
  if Five.SiteMap ω w.dropLast = (bondEnds s(Five.SiteMap ω w.dropLast, Five.SiteMap ω w)).1
  then ((w, false), (w, true)) else ((w, true), (w, false))

private theorem measurable_orientedPair : Measurable (fun x : Sample × TreeAddress ↦ orientedPair x.1 x.2) := by
  apply measurable_from_prod_countable_left
  intro w
  exact (measurable_of_countable (f := fun xy : Site starDim × Site starDim ↦
    if xy.1 = (bondEnds s(xy.1, xy.2)).1 then ((w, false), (w, true)) else ((w, true), (w, false)))).comp
    ((measurable_positionAt w.dropLast).prodMk (measurable_positionAt w))

def namedPairFromIndices (x : Sample × Seed) (q : PairIndex) : NamedEdge starDim :=
  (terminalRecord x.1 x.2.1 q.1, terminalRecord x.1 x.2.1 q.2)

private theorem measurable_name (i : TreeAddress ⊕ TerminalIndex) :
    Measurable (fun x : Sample × Seed ↦ x.2.1 i) :=
  (measurable_pi_apply i).comp measurable_snd.fst

private theorem measurable_record (t : TerminalIndex) :
    Measurable (fun x : Sample × Seed ↦ terminalRecord x.1 x.2.1 t) :=
  measurable_comap_iff.mpr ((measurable_name (.inr t)).prodMk
    ((measurable_name (.inl (carrierAddress t))).prodMk
      (((measurable_positionAt (carrierAddress t)).comp measurable_fst).prodMk
        ((measurable_positionAt (towardAddress t)).comp measurable_fst))))

private theorem measurable_namedPairFromIndices (q : PairIndex) :
    Measurable (fun x ↦ namedPairFromIndices x q) :=
  (measurable_record q.1).prodMk (measurable_record q.2)

def sampleCode (n : ℕ) (x : Sample × Seed) : TestCode :=
  (Forest.toSlots (fun w : TreeAddress ↦ w ∈ Five.TreeSet x.1 ∧ IsStar (Five.TreeSet x.1) w)
      (fun w ↦ (x.2.1 (.inl w), Five.SiteMap x.1 w)),
    Forest.toSlots (IsTerminal (Five.TreeSet x.1)) (terminalRecord x.1 x.2.1),
    x.2.1 (.inl []),
    Forest.toSlots (fun q : Bond × PairIndex ↦ q.2 ∈ x.2.2 q.1)
      (fun q ↦ namedPairFromIndices x q.2),
    Forest.toSlots (fun w : TreeAddress ↦ (w ∈ Five.TreeSet x.1 ∧ IsStar (Five.TreeSet x.1) w) ∧
      ¬ spine x.1.1 (n + 1) <+: w) (fun w ↦ x.2.1 (.inl w)),
    namedPairFromIndices x (orientedPair x.1 (spine x.1.1 (n + 1))))

private theorem measurable_sampleCode (n : ℕ) : Measurable (sampleCode n) := by
  have hstars := Forest.measurable_toSlots
    (fun w ↦ (measurable_star w).preimage (measurable_fst (β := Seed)))
    (fun w ↦ (measurable_name (.inl w)).prodMk ((measurable_positionAt w).comp measurable_fst))
  have hterm := Forest.measurable_toSlots
    (fun t ↦ (measurable_terminal t).preimage (measurable_fst (β := Seed))) measurable_record
  have hpairs := Forest.measurable_toSlots
    (fun q : Bond × PairIndex ↦ ((measurable_pi_apply q.1).comp measurable_snd.snd)
      (measurableSet_mem_finset q.2)) (fun q ↦ measurable_namedPairFromIndices q.2)
  have haddress : Measurable (fun x : Sample × Seed ↦ spine x.1.1 (n + 1)) :=
    (measurable_spineAddress (n + 1)).comp measurable_fst
  have hside := Forest.measurable_toSlots (fun w ↦ ((measurable_star w).preimage measurable_fst).inter
    (((measurable_of_countable (fun v : TreeAddress ↦ v <+: w)).comp haddress).setOf.compl))
    (fun w ↦ measurable_name (.inl w))
  have hp : Measurable (fun y : (Sample × Seed) × PairIndex ↦ namedPairFromIndices y.1 y.2) :=
    measurable_from_prod_countable_left fun q ↦ measurable_namedPairFromIndices q
  have he := hp.comp
    (measurable_id.prodMk (measurable_orientedPair.comp (measurable_fst.prodMk haddress)))
  exact hstars.prodMk (hterm.prodMk ((measurable_name (.inl [])).prodMk
    (hpairs.prodMk (hside.prodMk he))))

private theorem terminalRecord_eq (ω : Sample) (f : Names) (t : Terminal (Five.TreeSet ω)) :
    terminalRecord ω f t.val = namedTerminal (Five.SiteMap ω) (restrictNames ω f) t := by
  cases h : t.val.2 <;> simp [terminalRecord, namedTerminal, Terminal.site, Terminal.carrier,
    Terminal.toward, restrictNames, restrictNameIndex, carrierAddress, towardAddress, h]

private theorem decode_sampleCode (ω : Sample) (f : Names)
    (M : BondDraw (Five.TreeSet ω) (Five.SiteMap ω)) (n : ℕ) :
    decodeTest (sampleCode n (ω, f, encodeCompletion ω M)) = spineTest ω (restrictNames ω f, M) n := by
  let T := Five.TreeSet ω
  let S := Five.SiteMap ω
  let g := restrictNames ω f
  have hedge : namedPairFromIndices (ω, f, encodeCompletion ω M) (orientedPair ω (spine ω.1 (n + 1))) =
      namedSpineEdge ω g n := by
    unfold namedSpineEdge orientedPair
    dsimp only
    rw [← terminalRecord_eq ω f (spineParentTerminal ω.1 n),
      ← terminalRecord_eq ω f (spineChildTerminal ω.1 n)]
    let w := spine ω.1 (n + 1)
    let u := terminalRecord ω f (w, false)
    let v := terminalRecord ω f (w, true)
    let left := S w.dropLast = (bondEnds s(S w.dropLast, S w)).1
    change namedPairFromIndices (ω, f, encodeCompletion ω M)
      (if left then ((w, false), (w, true)) else ((w, true), (w, false))) =
        if left then (u, v) else (v, u)
    split <;> rfl
  change TestInput.mk (Observations.mk _ _ _ _) _ _ = TestInput.mk (Observations.mk _ _ _ _) _ _
  rw [TestInput.mk.injEq, Observations.mk.injEq]
  refine ⟨⟨?_, ?_, rfl, ?_⟩, ?_, hedge⟩
  · ext a
    change (∃ k, Forest.toSlots _ _ k = .inr a) ↔ ∃ w : Star T, _
    rw [Forest.listed_toSlots]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w.val, w.property, rfl⟩
  · ext a
    change (∃ k, Forest.toSlots _ _ k = .inr a) ↔ ∃ t : Terminal T, _
    rw [Forest.listed_toSlots]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (terminalRecord_eq ω f ⟨t, ht⟩).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, (terminalRecord_eq ω f t).symm⟩
  · ext e
    change (∃ k, Forest.toSlots _ _ k = .inr e) ↔ e ∈ namedPair S g '' drawPairs M
    rw [Forest.listed_toSlots]
    constructor
    · rintro ⟨⟨b, q⟩, hq, rfl⟩
      change q ∈ (M b).map (encodePair ω b) at hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
      exact ⟨forgetBondPair r, ⟨b, r, hr, rfl⟩,
        Prod.ext (terminalRecord_eq ω f r.1.val).symm (terminalRecord_eq ω f r.2.val).symm⟩
    · rintro ⟨_, ⟨b, r, hr, rfl⟩, rfl⟩
      exact ⟨(b, encodePair ω b r), Finset.mem_map.mpr ⟨r, hr, rfl⟩,
        Prod.ext (terminalRecord_eq ω f r.1.val).symm (terminalRecord_eq ω f r.2.val).symm⟩
  · ext u
    change (∃ k, Forest.toSlots _ _ k = .inr u) ↔ u ∈ kestenRootSide ω.1 g n
    rw [Forest.listed_toSlots, kestenRootSide, Set.mem_image]
    constructor
    · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
      exact ⟨⟨w, hw⟩, hs, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.val, ⟨w.property, hw⟩, rfl⟩

private theorem lintegral_seedLevel (ω : Sample) (hf : Five.FiniteFibers ω) (n : ℕ)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    (∫⁻ z, Φ (decodeTest (sampleCode n (ω, z))) ∂seedKernel ω) =
      ∫⁻ z, Φ (spineTest ω z n) ∂Five.drawLaw ω hf := by
  let μ := nameLaw (TreeAddress ⊕ TerminalIndex)
  let η := treeCompletionLaw (Five.TreeSet ω) (Five.SiteMap ω) hf
  let raw := Prod.map (id : Names → Names) (encodeCompletion ω)
  let M := BondDraw (Five.TreeSet ω) (Five.SiteMap ω)
  let actual := Prod.map (restrictNames ω) (id : M → M)
  have hr : Measurable raw := measurable_id.prodMap (measurable_encodeCompletion ω)
  have ha : Measurable actual := (measurable_restrictNames ω).prodMap measurable_id
  have hraw : (μ.prod η).map raw = seedKernel ω := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_encodeCompletion ω),
      Measure.map_id, map_encodeCompletion, seedKernel, Kernel.prod_apply, Kernel.const_apply]
  have hactual : (μ.prod η).map actual = Five.drawLaw ω hf := by
    rw [← Measure.map_prod_map _ _ (measurable_restrictNames ω) measurable_id,
      Measure.map_id, map_restrictNames]
    rfl
  have hm : Measurable (fun z : Seed ↦ Φ (decodeTest (sampleCode n (ω, z)))) :=
    (hΦ.comp (measurable_sampleCode n)).comp measurable_prodMk_left
  rw [← hraw, ← hactual, lintegral_map hm hr,
    lintegral_map (measurable_spineTest ω n hΦ) ha]
  exact lintegral_congr fun z ↦ congrArg Φ (decode_sampleCode ω z.1 z.2 n)

def codedObservation (c : TestCode) : Observations starDim :=
  (decodeTest c).observations

private theorem measurable_codedObservation : Measurable codedObservation :=
  fun _ hs ↦ hs

private theorem measurable_localizedTest {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ)
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    measurableTest (onObservation s Φ) :=
  Measurable.ite (measurable_codedObservation hs) hΦ measurable_const

def listedObservationGivenTree (n : ℕ) (ω : Sample) : Measure (Observations starDim) :=
  (seedKernel ω).map (fun z ↦ codedObservation (sampleCode n (ω, z)))

private theorem measurable_listedObservationGivenTree (n : ℕ) :
    Measurable (listedObservationGivenTree n) := by
  have hm := measurable_codedObservation.comp (measurable_sampleCode n)
  have hmω (ω : Sample) : Measurable (fun z : Seed ↦ codedObservation (sampleCode n (ω, z))) :=
    hm.comp measurable_prodMk_left
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [listedObservationGivenTree, Measure.map_apply (hmω _) hs]
  exact Kernel.measurable_kernel_prodMk_left (hm hs)

private theorem listedObservationGivenTree_eq (n : ℕ) (ω : Sample) (hf : Five.FiniteFibers ω) :
    listedObservationGivenTree n ω = Five.observationGivenTree ω := by
  ext s hs
  let Φ : TestInput → ℝ≥0∞ := onObservation s (fun _ ↦ 1)
  have hOne : measurableTest (fun _ ↦ 1) := measurable_const
  have hΦ : measurableTest Φ := measurable_localizedTest hOne hs
  have hc : Measurable (fun z : Seed ↦ codedObservation (sampleCode n (ω, z))) :=
    (measurable_codedObservation.comp (measurable_sampleCode n)).comp measurable_prodMk_left
  have ho := Five.measurable_observed ω
  rw [listedObservationGivenTree, Five.observationGivenTree, dite_eq_left hf,
    Measure.map_apply hc hs, Measure.map_apply ho hs,
    ← lintegral_indicator_one (μ := seedKernel ω) (hc hs),
    ← lintegral_indicator_one (μ := Five.drawLaw ω hf) (ho hs)]
  simpa only [Φ, onObservation, codedObservation, spineTest, Set.indicator_apply,
    Set.mem_preimage, Pi.one_apply] using lintegral_seedLevel ω hf n hΦ

private theorem aemeasurable_observationGivenTree (p : CriticalOffspring) :
    AEMeasurable Five.observationGivenTree (spatialLaw p starDim) :=
  (measurable_listedObservationGivenTree 0).aemeasurable.congr
    ((finite_bondTerminals_ae p starDim_gt (0 : Site starDim)).mono (listedObservationGivenTree_eq 0))

def observedCode (n : ℕ) (x : Sample × Seed) : Observations starDim × TestCode :=
  (codedObservation (sampleCode n x), sampleCode n x)

private theorem measurable_observedCode (n : ℕ) : Measurable (observedCode n) :=
  (measurable_codedObservation.comp (measurable_sampleCode n)).prodMk (measurable_sampleCode n)

def levelLaw (p : CriticalOffspring) (n : ℕ) : Measure (Observations starDim × TestCode) :=
  ((spatialLaw p starDim) ⊗ₘ seedKernel).map (observedCode n)

instance (p : CriticalOffspring) (n : ℕ) : IsProbabilityMeasure (levelLaw p n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_observedCode n).aemeasurable).mpr inferInstance

private theorem levelLaw_fst (p : CriticalOffspring) (n : ℕ) :
    (levelLaw p n).fst = Five.observationLaw p := by
  ext s hs
  have hm := measurable_codedObservation.comp (measurable_sampleCode n)
  have he : observedCode n ⁻¹' (Prod.fst ⁻¹' s) =
      (codedObservation ∘ sampleCode n) ⁻¹' s := rfl
  rw [Measure.fst_apply hs, levelLaw, Measure.map_apply (measurable_observedCode n) (measurable_fst hs),
    he, Measure.compProd_apply (hm hs), Five.observationLaw,
    Measure.bind_apply hs (aemeasurable_observationGivenTree p)]
  apply lintegral_congr_ae
  filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hf
  have hmω : Measurable (fun z : Seed ↦ codedObservation (sampleCode n (ω, z))) :=
    hm.comp measurable_prodMk_left
  rw [← listedObservationGivenTree_eq n ω hf, listedObservationGivenTree,
    Measure.map_apply hmω hs]
  rfl

private def levelValue (Φ : TestInput → ℝ≥0∞) (n : ℕ) (ω : Sample) : ℝ≥0∞ :=
  if hf : Five.FiniteFibers ω then ∫⁻ z, Φ (spineTest ω z n) ∂Five.drawLaw ω hf else 0

private theorem levelValue_eq_ae (p : CriticalOffspring) (n : ℕ) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    levelValue Φ n =ᵐ[spatialLaw p starDim] fun ω ↦ ∫⁻ z, Φ (decodeTest (sampleCode n (ω, z))) ∂seedKernel ω := by
  filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hf
  rw [levelValue, dite_eq_left hf]
  exact (lintegral_seedLevel ω hf n hΦ).symm

private theorem aemeasurable_levelValue (p : CriticalOffspring) (n : ℕ) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) : AEMeasurable (levelValue Φ n) (spatialLaw p starDim) :=
  ((hΦ.comp (measurable_sampleCode n)).lintegral_kernel_prod_right' (κ := seedKernel)).aemeasurable.congr
    (levelValue_eq_ae p n hΦ).symm

private theorem kestenValue_eq_levels_ae (p : CriticalOffspring) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    kestenValue Φ =ᵐ[spatialLaw p starDim] fun ω ↦ ∑' n, levelValue Φ n ω := by
  filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hf
  unfold kestenValue
  simp only [levelValue, dite_eq_left (show Five.FiniteFibers ω from hf)]
  change (∫⁻ z, ∑' n, Φ (spineTest ω z n) ∂Five.drawLaw ω hf) = _
  exact lintegral_tsum fun n ↦ (measurable_spineTest ω n hΦ).aemeasurable

abbrev TerminalCoordinates := Name × Name × Site starDim × Site starDim

def Coding.terminalCoordinates : NamedTerminal starDim ≃ TerminalCoordinates where
  toFun t := (t.name, t.carrier, t.site, t.toward)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _, _⟩; rfl

open Coding (terminalCoordinates)

local instance cutIntensitySiteBorel : BorelSpace (Site starDim) :=
  let : DiscreteMeasurableSpace (Site starDim) := ⟨fun s ↦ s.to_countable.measurableSet⟩
  DiscreteMeasurableSpace.toBorelSpace

local instance cutIntensityNameBorel : BorelSpace Name := by
  change BorelSpace ((Set.Icc (0 : ℝ) 1) : Type)
  infer_instance

local instance cutIntensityTerminalTopology : TopologicalSpace (NamedTerminal starDim) :=
  TopologicalSpace.induced terminalCoordinates inferInstance

set_option synthInstance.maxSize 512 in
local instance cutIntensityTerminalBorel : BorelSpace (NamedTerminal starDim) where
  measurable_eq := by
    rw [show borel (NamedTerminal starDim) = _ from borel_comap]
    change MeasurableSpace.comap terminalCoordinates _ = MeasurableSpace.comap terminalCoordinates _
    rw [BorelSpace.measurable_eq (α := TerminalCoordinates)]

local instance cutIntensityTerminalPolish : PolishSpace (NamedTerminal starDim) :=
  terminalCoordinates.polishSpace_induced

local instance cutIntensitySumBorel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace α] [TopologicalSpace β] [BorelSpace α] [BorelSpace β] : BorelSpace (α ⊕ β) where
  measurable_eq := by
    apply le_antisymm
    · intro s hs
      obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hs
      let : MeasurableSpace (α ⊕ β) := borel _
      let : BorelSpace (α ⊕ β) := ⟨rfl⟩
      have hl' : MeasurableSet ((Sum.inl : α → α ⊕ β) '' (Sum.inl ⁻¹' s)) :=
        Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.mpr hl
      have hr' : MeasurableSet ((Sum.inr : β → α ⊕ β) '' (Sum.inr ⁻¹' s)) :=
        Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.mpr hr
      have he : Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) = s := by
        ext x
        cases x <;> simp [Set.mem_image]
      rw [← he]
      exact hl'.union hr'
    · apply MeasurableSpace.generateFrom_le
      intro s hs
      exact measurableSet_sum_iff.mpr ⟨(isOpen_sum_iff.mp hs).1.measurableSet,
        (isOpen_sum_iff.mp hs).2.measurableSet⟩

local instance cutIntensityStandardBorelSlot {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] :
    StandardBorelSpace (Unit ⊕ α) := by
  let := upgradeStandardBorel α
  infer_instance

set_option synthInstance.maxSize 512 in
local instance cutIntensityCodeBorel : StandardBorelSpace TestCode := by
  dsimp only [TestCode, Slots]
  infer_instance

def terminalSites (t : NamedTerminal starDim) : Site starDim × Site starDim :=
  (t.site, t.toward)

private theorem continuous_terminalSites : Continuous terminalSites := by
  have h : Continuous (terminalCoordinates : NamedTerminal starDim → TerminalCoordinates) :=
    continuous_induced_dom
  exact (continuous_snd.snd : Continuous (fun a : TerminalCoordinates ↦ a.2.2)).comp h

private def listed {α : Type*} (a : Slots α) : Set α :=
  {x | ∃ n, a n = .inr x}

def observationFinite (D : Observations starDim) : Prop :=
  (∀ x : Site starDim, {a ∈ D.stars | a.2 = x}.Finite) ∧
  (∀ xy : Site starDim × Site starDim, {t ∈ D.terminals | terminalSites t = xy}.Finite) ∧
  (∀ xy : Site starDim × Site starDim, {e ∈ D.pairs | terminalSites e.1 = xy}.Finite)

private theorem measurableSet_finite_listed {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    [MeasurableEq (Unit ⊕ α)] {a : X → Slots α} (ha : Measurable a) {s : Set α} (hs : MeasurableSet s) :
    MeasurableSet {x | (listed (a x) ∩ s).Finite} := by
  have he (x : X) : (listed (a x) ∩ s).Finite ↔
      ∃ f : Finset ℕ, ∀ n, a x n ∈ Sum.inr '' s → ∃ k : f, a x k.val = a x n := by
    constructor
    · intro hf
      let index (u : α) := if hu : u ∈ listed (a x) then hu.choose else 0
      refine ⟨hf.toFinset.image index, fun n hn ↦ ?_⟩
      obtain ⟨u, hu, hn⟩ := hn
      have hlu : u ∈ listed (a x) := ⟨n, hn.symm⟩
      refine ⟨⟨index u, Finset.mem_image.mpr ⟨u, hf.mem_toFinset.mpr ⟨hlu, hu⟩, rfl⟩⟩, ?_⟩
      rw [← hn]
      simpa only [index, dite_eq_left hlu] using hlu.choose_spec
    · rintro ⟨f, hf⟩
      refine (((f.finite_toSet.image (a x)).preimage Sum.inr_injective.injOn)).subset ?_
      rintro u ⟨⟨n, hn⟩, hu⟩
      obtain ⟨k, hk⟩ := hf n ⟨u, hu, hn.symm⟩
      exact ⟨k.val, k.property, hk.trans hn⟩
  simp only [he, Set.ofPred_exists, Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro f
  apply MeasurableSet.iInter
  intro n
  have hv (i : ℕ) := (measurable_pi_apply i).comp ha
  apply ((hv n) hs.inr_image).himp
  change MeasurableSet {x | ∃ k : f, a x k.val = a x n}
  rw [Set.ofPred_exists]
  exact .iUnion fun k : f ↦ measurableSet_eq_fun (hv k.val) (hv n)

private theorem measurableSet_observationFinite : MeasurableSet {D | observationFinite D} := by
  change MeasurableSet {c : TestCode | observationFinite (codedObservation c)}
  have h {α : Type} [MeasurableSpace α] [StandardBorelSpace α] {a : TestCode → Slots α}
      (ha : Measurable a) {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
      {f : α → β} (hf : Measurable f) :
      MeasurableSet {c | ∀ b, {u ∈ listed (a c) | f u = b}.Finite} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun b ↦ measurableSet_finite_listed ha (hf (MeasurableSet.singleton b))
  unfold observationFinite
  exact (h (by fun_prop : Measurable (fun c : TestCode ↦ c.1)) measurable_snd).inter
    ((h (by fun_prop : Measurable (fun c : TestCode ↦ c.2.1))
      continuous_terminalSites.measurable).inter
    (h (by fun_prop : Measurable (fun c : TestCode ↦ c.2.2.2.1))
      (continuous_terminalSites.measurable.comp measurable_fst)))

private theorem observationFinite_observed (ω : Sample) (z : Five.Draw ω) (hf : Five.FiniteFibers ω)
    (hstars : ∀ x : Site starDim, {w : List ℕ | w ∈ Five.TreeSet ω ∧ Five.SiteMap ω w = x}.Finite) :
    observationFinite (Five.observed ω z) := by
  let S := Five.SiteMap ω
  let hr : [] ∈ Five.TreeSet ω := root_mem_ordinaryTree _
  refine ⟨fun x ↦ ?_, fun xy ↦ ?_, fun xy ↦ ?_⟩
  · have hs : {v : Star (Five.TreeSet ω) | S v.val = x}.Finite :=
      ((hstars x).preimage Subtype.val_injective.injOn).subset fun v hv ↦ ⟨v.property.1, hv⟩
    refine (hs.image (fun v ↦ (z.1 (.inl v), S v.val))).subset ?_
    rintro a ⟨⟨w, rfl⟩, hx⟩
    exact ⟨w, hx, rfl⟩
  · refine ((hf s(xy.1, xy.2)).image (namedTerminal S z.1)).subset ?_
    rintro t ⟨⟨v, rfl⟩, hv⟩
    have he := congrArg (fun xy : Site starDim × Site starDim ↦ s(xy.1, xy.2)) hv
    exact ⟨v, (namedTerminal_bond S z.1 v).symm.trans he, rfl⟩
  · refine (observedEdgesOn S z.1 z.2 s(xy.1, xy.2)).finite_toSet.subset ?_
    rw [← observeDraw_edgesOn S hr]
    exact fun e he ↦ ⟨he.1, congrArg (fun xy : Site starDim × Site starDim ↦ s(xy.1, xy.2)) he.2⟩

private theorem observationFinite_ae (p : CriticalOffspring) :
    ∀ᵐ D ∂Five.observationLaw p, observationFinite D := by
  apply ae_iff.mpr
  change Five.observationLaw p {D | observationFinite D}ᶜ = 0
  rw [Five.observationLaw, Measure.bind_apply measurableSet_observationFinite.compl
    (aemeasurable_observationGivenTree p)]
  have he : (fun ω ↦ Five.observationGivenTree ω {D | observationFinite D}ᶜ) =ᵐ[spatialLaw p starDim]
      fun _ ↦ 0 := by
    filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim),
      finite_particles_at_all_sites p starDim_gt (0 : Site starDim)] with ω hf hs
    rw [Five.observationGivenTree, dite_eq_left (show Five.FiniteFibers ω from hf),
      Measure.map_apply (Five.measurable_observed ω) measurableSet_observationFinite.compl]
    have hn : Five.observed ω ⁻¹' {D | observationFinite D}ᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz (observationFinite_observed ω z hf hs)
    rw [hn, measure_empty]
  rw [lintegral_congr_ae he, lintegral_zero]

private theorem isClosed_of_finiteFibres {α β : Type*} [TopologicalSpace α] [T1Space α]
    [TopologicalSpace β] [DiscreteTopology β] {f : α → β} (hf : Continuous f) {s : Set α}
    (h : ∀ b, {a ∈ s | f a = b}.Finite) : IsClosed s := by
  have he : sᶜ = ⋃ b, f ⁻¹' {b} \ {a ∈ s | f a = b} := by
    ext a
    simp only [mem_compl_iff, mem_iUnion, Set.mem_sdiff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun ha ↦ ⟨f a, rfl, fun hab ↦ ha hab.1⟩,
      fun ⟨b, hb, hab⟩ ha ↦ hab ⟨ha, hb⟩⟩
  rw [← isOpen_compl_iff, he]
  exact isOpen_iUnion fun b ↦ ((isOpen_discrete _).preimage hf).sdiff (h b).isClosed

private def sameHits {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    (s t : Set α) : Prop :=
  ∀ u : countableBasis α, (s ∩ u.val).Nonempty ↔ (t ∩ u.val).Nonempty

private theorem eq_of_sameHits {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    {s t : Set α} (hs : IsClosed s) (ht : IsClosed t) (h : sameHits s t) : s = t := by
  have sub {s t : Set α} (ht : IsClosed t) (h : sameHits s t) : s ⊆ t := by
    intro x hx
    by_contra hxt
    obtain ⟨u, hu, hxu, hut⟩ :=
      (isBasis_countableBasis α).exists_subset_of_mem_open (show x ∈ tᶜ from hxt) ht.isOpen_compl
    obtain ⟨y, hyt, hyu⟩ := (h ⟨u, hu⟩).mp ⟨x, hx, hxu⟩
    exact hut hyu hyt
  exact Subset.antisymm (sub ht h) (sub hs (fun u ↦ (h u).symm))

private theorem measurableSet_observationHits {α : Type*} [MeasurableSpace α]
    {a : TestCode → Slots α} (ha : Measurable a) {f : Observations starDim → Set α}
    (hf : ∀ c, f (codedObservation c) = listed (a c)) {u : Set α} (hu : MeasurableSet u) :
    MeasurableSet {D | (f D ∩ u).Nonempty} := by
  change MeasurableSet {c : TestCode | (f (codedObservation c) ∩ u).Nonempty}
  simp_rw [hf]
  have he : {c : TestCode | (listed (a c) ∩ u).Nonempty} =
      ⋃ n, {c : TestCode | a c n ∈ Sum.inr '' u} := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, Set.Nonempty, mem_inter_iff, listed, mem_image]
    exact ⟨fun ⟨x, ⟨n, hn⟩, hu⟩ ↦ ⟨n, x, hu, hn.symm⟩,
      fun ⟨n, x, hu, hn⟩ ↦ ⟨x, ⟨n, hn.symm⟩, hu⟩⟩
  rw [he]
  exact .iUnion fun n ↦ ((measurable_pi_apply n).comp ha) hu.inr_image

private def agrees (D E : Observations starDim) : Prop :=
  D.root = E.root ∧ sameHits D.stars E.stars ∧
    sameHits D.terminals E.terminals ∧ sameHits D.pairs E.pairs

private theorem measurableSet_agrees : MeasurableSet {x : Observations starDim × TestCode |
    agrees x.1 (codedObservation x.2)} := by
  have hroot : Measurable (fun D : Observations starDim ↦ D.root) := by
    intro s hs
    change MeasurableSet ((fun c : TestCode ↦ c.2.2.1) ⁻¹' s)
    exact (by fun_prop : Measurable (fun c : TestCode ↦ c.2.2.1)) hs
  have h {α : Type} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
      [SecondCountableTopology α] {a : TestCode → Slots α} (ha : Measurable a)
      {f : Observations starDim → Set α} (hf : ∀ c, f (codedObservation c) = listed (a c)) :
      MeasurableSet {x : Observations starDim × TestCode | sameHits (f x.1) (f (codedObservation x.2))} := by
    simp only [sameHits, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    have hu := measurableSet_observationHits ha hf (isOpen_of_mem_countableBasis u.property).measurableSet
    exact (hu.preimage measurable_fst).iff (hu.preimage (measurable_codedObservation.comp measurable_snd))
  exact (measurableSet_eq_fun (hroot.comp measurable_fst)
    (hroot.comp (measurable_codedObservation.comp measurable_snd))).inter
      ((h (by fun_prop : Measurable (fun c : TestCode ↦ c.1)) (f := Observations.stars) (fun _ ↦ rfl)).inter
        ((h (by fun_prop : Measurable (fun c : TestCode ↦ c.2.1)) (f := Observations.terminals) (fun _ ↦ rfl)).inter
          (h (by fun_prop : Measurable (fun c : TestCode ↦ c.2.2.2.1)) (f := Observations.pairs) (fun _ ↦ rfl))))

private theorem eq_of_agrees {D E : Observations starDim} (hD : observationFinite D)
    (hE : observationFinite E) (h : agrees D E) : D = E := by
  have hs := eq_of_sameHits (isClosed_of_finiteFibres continuous_snd hD.1)
    (isClosed_of_finiteFibres continuous_snd hE.1) h.2.1
  have ht := eq_of_sameHits (isClosed_of_finiteFibres continuous_terminalSites hD.2.1)
    (isClosed_of_finiteFibres continuous_terminalSites hE.2.1) h.2.2.1
  have hp := eq_of_sameHits (isClosed_of_finiteFibres (continuous_terminalSites.comp continuous_fst) hD.2.2)
    (isClosed_of_finiteFibres (continuous_terminalSites.comp continuous_fst) hE.2.2) h.2.2.2
  cases D
  cases E
  rw [Observations.mk.injEq]
  exact ⟨hs, ht, h.1, hp⟩

local instance cutIntensityTerminalNonempty : Nonempty (NamedTerminal starDim) :=
  ⟨⟨0, 0, 0, 0⟩⟩

private theorem condKernel_fibre (p : CriticalOffspring) (n : ℕ) :
    ∀ᵐ D ∂Five.observationLaw p, ∀ᵐ c ∂(levelLaw p n).condKernel D, codedObservation c = D := by
  have hf : ∀ᵐ x ∂(levelLaw p n).fst, observationFinite x := by
    rw [levelLaw_fst]
    exact observationFinite_ae p
  have h₁ : ∀ᵐ x ∂levelLaw p n, observationFinite x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hf
  have h₂ : ∀ᵐ x ∂levelLaw p n, observationFinite x.1 ↔ observationFinite (codedObservation x.2) := by
    rw [levelLaw]
    apply (ae_map_iff (measurable_observedCode n).aemeasurable
      ((measurableSet_observationFinite.preimage measurable_fst).iff
        (measurableSet_observationFinite.preimage
          (measurable_codedObservation.comp measurable_snd)))).2
    exact ae_of_all _ fun _ ↦ Iff.rfl
  have h₃ : ∀ᵐ x ∂levelLaw p n, agrees x.1 (codedObservation x.2) := by
    rw [levelLaw]
    apply (ae_map_iff (measurable_observedCode n).aemeasurable measurableSet_agrees).2
    exact ae_of_all _ fun _ ↦ ⟨rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  have he : ∀ᵐ x ∂levelLaw p n, codedObservation x.2 = x.1 := by
    filter_upwards [h₁, h₂, h₃] with x hx hfx hagree
    exact (eq_of_agrees hx (hfx.mp hx) hagree).symm
  rw [← (levelLaw p n).disintegrate (levelLaw p n).condKernel] at he
  rw [← levelLaw_fst p n]
  exact Measure.ae_ae_of_ae_compProd he

def codedMark (c : TestCode) : CutMark :=
  decodeMark c.2.2.2.2

private theorem measurable_codedMark : Measurable codedMark := by
  have hd : Measurable decodeMark := fun _ hs ↦ hs
  exact hd.comp (by fun_prop : Measurable (fun c : TestCode ↦ c.2.2.2.2))

private theorem measurable_testSection (c : TestCode) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    Measurable (fun m : CutMark ↦ Φ ⟨codedObservation c, m.rootSide, m.edge⟩) := by
  let withMark (z : Slots Name × NamedEdge starDim) : TestCode :=
    (c.1, c.2.1, c.2.2.1, c.2.2.2.1, z.1, z.2)
  have hm : Measurable withMark :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  intro s hs
  change MeasurableSet ((Φ ∘ decodeTest ∘ withMark) ⁻¹' s)
  exact (hΦ.comp hm) hs

def spineCutIntensity (p : CriticalOffspring) : Observations starDim → Measure CutMark :=
  fun D ↦ Measure.sum (fun n ↦ ((levelLaw p n).condKernel D).map codedMark)

private def codeMean (p : CriticalOffspring) (n : ℕ) (Φ : TestInput → ℝ≥0∞)
    (D : Observations starDim) : ℝ≥0∞ :=
  ∫⁻ c, Φ (decodeTest c) ∂(levelLaw p n).condKernel D

private theorem measurable_codeMean (p : CriticalOffspring) (n : ℕ) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) : Measurable (codeMean p n Φ) :=
  (hΦ.comp (measurable_snd : Measurable (Prod.snd : Observations starDim × TestCode → TestCode))).lintegral_kernel_prod_right'

private theorem cutMean_eq_levels_ae (p : CriticalOffspring) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    conditionalCutMean (spineCutIntensity p) Φ =ᵐ[Five.observationLaw p]
      fun D ↦ ∑' n, codeMean p n Φ D := by
  have he (n : ℕ) : ∀ᵐ D ∂Five.observationLaw p,
      (∫⁻ m, Φ ⟨D, m.rootSide, m.edge⟩ ∂((levelLaw p n).condKernel D).map codedMark) =
        codeMean p n Φ D := by
    filter_upwards [condKernel_fibre p n] with D hD
    obtain ⟨c, hc⟩ := hD.exists
    rw [lintegral_map (hc ▸ measurable_testSection c hΦ) measurable_codedMark, codeMean]
    apply lintegral_congr_ae
    filter_upwards [hD] with v hv
    exact congrArg (fun E ↦ Φ ⟨E, (codedMark v).rootSide, (codedMark v).edge⟩) hv.symm
  filter_upwards [ae_all_iff.mpr he] with D hD
  rw [conditionalCutMean, spineCutIntensity, lintegral_sum_measure]
  exact tsum_congr hD

private theorem setIntegral_codeMean (p : CriticalOffspring) (n : ℕ)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ)
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    (∫⁻ D in s, codeMean p n Φ D ∂Five.observationLaw p) =
      ∫⁻ ω, levelValue (onObservation s Φ) n ω ∂spatialLaw p starDim := by
  have hm : Measurable (fun x : Observations starDim × TestCode ↦ Φ (decodeTest x.2)) :=
    hΦ.comp measurable_snd
  unfold codeMean
  rw [← levelLaw_fst p n, Measure.setLIntegral_condKernel_univ_right hm hs,
    ← lintegral_indicator (hs.prod MeasurableSet.univ), levelLaw,
    lintegral_map (hm.indicator (hs.prod MeasurableSet.univ)) (measurable_observedCode n)]
  have he (x : Sample × Seed) :
      (s ×ˢ (Set.univ : Set TestCode)).indicator (fun y ↦ Φ (decodeTest y.2)) (observedCode n x) =
        onObservation s Φ (decodeTest (sampleCode n x)) := by
    simp [Set.indicator_apply, observedCode, codedObservation, onObservation]
  simp_rw [he]
  have hLoc := measurable_localizedTest hΦ hs
  have hmLoc : Measurable (fun x : Sample × Seed ↦ onObservation s Φ (decodeTest (sampleCode n x))) :=
    hLoc.comp (measurable_sampleCode n)
  rw [Measure.lintegral_compProd hmLoc]
  exact lintegral_congr_ae (levelValue_eq_ae p n hLoc).symm

private theorem spineCutIntensity_represents (p : CriticalOffspring) :
    RepresentsCutIntensity p (Five.observationLaw p) (spineCutIntensity p) := by
  constructor
  · intro Φ hΦ
    exact (Measurable.tsum (fun n ↦ measurable_codeMean p n hΦ)).aemeasurable.congr
      (cutMean_eq_levels_ae p hΦ).symm
  · intro Φ hΦ s hs
    have hLoc := measurable_localizedTest hΦ hs
    rw [lintegral_congr_ae (ae_restrict_of_ae (cutMean_eq_levels_ae p hΦ)),
      lintegral_tsum (fun n ↦ (measurable_codeMean p n hΦ).aemeasurable),
      lintegral_congr_ae (kestenValue_eq_levels_ae p hLoc),
      lintegral_tsum (fun n ↦ aemeasurable_levelValue p n hLoc)]
    exact tsum_congr fun n ↦ setIntegral_codeMean p n hΦ hs

private theorem spineCutIntensity_rootNormalized (p : CriticalOffspring) :
    RootNormalized (Five.observationLaw p) (spineCutIntensity p) := by
  have hm := aemeasurable_observationGivenTree p
  let := Five.observationLaw_probability hm
  have hRep := spineCutIntensity_represents p
  unfold RootNormalized
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (hRep.measurable_mean _ measurable_rootHit) aemeasurable_const
  intro s hs _
  rw [hRep.setIntegral _ measurable_rootHit s hs, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Five.observationLaw,
    Measure.bind_apply hs hm]
  apply lintegral_congr_ae
  filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim)] with ω hf
  rw [Five.observationGivenTree, dite_eq_left (show Five.FiniteFibers ω from hf),
    Measure.map_apply (Five.measurable_observed ω) hs]
  exact kestenValue_rootHit ω hf hs

theorem general_cutIntensity (p : CriticalOffspring) :
    ∃ K : Observations starDim → Measure CutMark,
      RepresentsCutIntensity p (Five.observationLaw p) K ∧
      RootNormalized (Five.observationLaw p) K :=
  ⟨spineCutIntensity p, spineCutIntensity_represents p, spineCutIntensity_rootNormalized p⟩

end BRW.Cut

namespace BRW

set_option linter.unusedVariables false in
/-- The cut counting measure in Proposition 3.6 (paper line 625) admits the
disintegration used in §3.4 (lines 718–727). The construction uses the Kesten
experiment and the normalization counts the unique first spine edge. The Palm
hypotheses are retained in the interface used with the cutting identity. -/
theorem exists_cutIntensity (p : CriticalOffspring)
    {U : Type*} [MeasurableSpace U] (ν : Measure U) (view : U → Cut.SpatialTree 5)
    (hView : Measurable view) (hPalm : Cut.PalmNormalized p ν view) :
    ∃ K : Five.CutIntensity,
      Cut.RepresentsCutIntensity p (Five.observationLaw p) K ∧
      Cut.RootNormalized (Five.observationLaw p) K :=
  ⟨Cut.spineCutIntensity p, Cut.spineCutIntensity_represents p, Cut.spineCutIntensity_rootNormalized p⟩

end BRW

#print axioms BRW.exists_cutIntensity

namespace BRW

/-- Disintegrating the actual spine levels needs only the offspring law.
The normalized test counts the first spine edge exactly once. -/
theorem exists_cutIntensity_reffree (p : CriticalOffspring) :
    ∃ K : Five.CutIntensity, Cut.RepresentsCutIntensity p (Five.observationLaw p) K ∧
      Cut.RootNormalized (Five.observationLaw p) K :=
  ⟨Cut.spineCutIntensity p, Cut.spineCutIntensity_represents p,
    Cut.spineCutIntensity_rootNormalized p⟩

end BRW
