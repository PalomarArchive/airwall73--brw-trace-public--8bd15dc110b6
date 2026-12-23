module

public import BRW.SimplifiedDimers
public import BRW.OrdinaryPoint
public import BRW.RecurrenceWeightInduction

@[expose] public section

/-! Rooted incidence weights in §6.1, using the stopped ordinary-tree
description immediately after (w). The sampling counts each compatible
assignment of distinct exit labels, even when their lattice bonds coincide. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- One prescribed outward incidence, including its actual lattice bond. -/
structure Port (a : Site d) where
  inside : Site d
  outside : Site d
  inside_mem : inside ∈ sites a
  outside_notMem : outside ∉ sites a
  adjacent : (lattice d).Adj inside outside

/-- The corresponding incidence of an actual joining bond, oriented out of the first colony. -/
def portOfBond {y : Site d} {ω : SpatialSample d} {C D : Colony y ω} {x v : Site d}
    (h : (x,v) ∈ joiningBonds C D) : Port (colonyBase y ω C) := by
  change (x,v) ∈ bonds _ _ at h
  unfold bonds at h
  split at h
  · simp at h
  next hne =>
    obtain ⟨hs,ha⟩ := mem_filter.mp h
    obtain ⟨hx,hv⟩ := mem_product.mp hs
    exact ⟨x,v,hx,fun hC ↦ hne ((base_of_mem_colony C v hC).symm.trans (base_of_mem_colony D v hv)),ha⟩

/-- The formal entrance at the root points in the second coordinate direction. -/
def formalRootPort (hd : 2 ≤ d) : Port (0 : Site d) := by
  let j : Fin d := ⟨1,by omega⟩
  have hj : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
  refine ⟨0,unit j,mem_insert_self ..,?_,⟨j,Or.inl (by simp)⟩⟩
  intro h
  rcases mem_insert.mp h with he | he
  · have he' := congrFun he j; simp [unit] at he'
  · have he' := congrFun (mem_singleton.mp he) j; simp [unit,Pi.single_eq_of_ne hj] at he'

/-- The children at which an ordinary branch first leaves this dimer. All
strict ancestors up to and including its parent must lie in the dimer. -/
def exits (a x : Site d) (X : Ord.Sample d) : Set (List ℕ) :=
  {w | w ≠ [] ∧ w ∈ ordinaryTree X.1 ∧ position x X.2 w ∉ sites a ∧
    ∀ u : List ℕ, u <+: w → u ≠ w → position x X.2 u ∈ sites a}

/-- An assignment of distinct exit labels covers the stopped boundary once
and records the two prescribed sites of each exit. -/
def Fits {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ)
    (g : (I.erase j) → List ℕ) (X : Ord.Sample d) : Prop :=
  Function.Injective g ∧ Set.range g = exits a (port j).inside X ∧
    ∀ b, position (port j).inside X.2 (g b).dropLast = (port b).inside ∧
      position (port j).inside X.2 (g b) = (port b).outside

/-- Number of labellings compatible with a sampled stopped tree. -/
def labelCount {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ) (X : Ord.Sample d) : ℝ≥0∞ :=
  ∑' g : (I.erase j) → List ℕ, if Fits port I j g X then 1 else 0

/-- First exit along a specified address is a measurable ordinary-tree event. -/
theorem measurableSet_exit (a x : Site d) (w : List ℕ) : MeasurableSet {X : Ord.Sample d | w ∈ exits a x X} := by
  have hs u : MeasurableSet {X : Ord.Sample d | position x X.2 u ∈ sites a} :=
    ((measurable_position x u).comp measurable_snd) (sites a).measurableSet
  apply (MeasurableSet.const _).inter ((measurable_fst (measurableSet_mem_ordinaryTree w)).inter ((hs w).compl.inter ?_))
  change MeasurableSet {X : Ord.Sample d | ∀ u : List ℕ, u <+: w → u ≠ w → position x X.2 u ∈ sites a}
  simp only [Set.ofPred_forall]
  exact .iInter fun u ↦ .iInter fun _ ↦ .iInter fun _ ↦ hs u

/-- The number of compatible assignments is measurable even for repeated prescribed bonds. -/
theorem measurable_labelCount {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ) :
    Measurable (labelCount port I j) := by
  apply Measurable.tsum
  intro g
  refine Measurable.ite ?_ measurable_const measurable_const
  have hr : MeasurableSet {X : Ord.Sample d | Set.range g = exits a (port j).inside X} := by
    simp only [Set.ext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro w
    by_cases hw : w ∈ Set.range g
    · simpa only [hw,true_iff] using measurableSet_exit a (port j).inside w
    · have hset : {X : Ord.Sample d | w ∈ Set.range g ↔ w ∈ exits a (port j).inside X} =
          {X : Ord.Sample d | w ∈ exits a (port j).inside X}ᶜ := by
        ext X
        change (w ∈ Set.range g ↔ w ∈ exits a (port j).inside X) ↔ ¬w ∈ exits a (port j).inside X
        simp [hw]
      rw [hset]
      exact (measurableSet_exit a (port j).inside w).compl
  apply (MeasurableSet.const _).inter (hr.inter ?_)
  change MeasurableSet {X : Ord.Sample d | ∀ b, position (port j).inside X.2 (g b).dropLast = (port b).inside ∧
    position (port j).inside X.2 (g b) = (port b).outside}
  simp only [Set.ofPred_forall]
  exact .iInter fun b ↦ (measurableSet_eq_fun ((measurable_position _ _).comp measurable_snd) measurable_const).inter
    (measurableSet_eq_fun ((measurable_position _ _).comp measurable_snd) measurable_const)

/-- Given any compatible assignment, the others inject into permutations of
the same exit labels. Thus each sample contributes at most (|I|-1)! . -/
theorem labelCount_le_factorial {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) {j : ℕ} (hj : j ∈ I)
    (X : Ord.Sample d) : labelCount port I j X ≤ ((I.card-1).factorial : ℝ≥0∞) := by
  let L := ↥(I.erase j)
  let S := {g : L → List ℕ | Fits port I j g X}
  have he : labelCount port I j X = ∑' _g : S, (1 : ℝ≥0∞) := by
    exact (_root_.tsum_subtype S (fun _ ↦ (1 : ℝ≥0∞))).symm
  rw [he]
  by_cases h : Nonempty S
  · let toExits (g : S) : L ≃ exits a (port j).inside X :=
      (Equiv.ofInjective g.val g.property.1).trans (Equiv.subtypeEquivRight fun w ↦ Set.ext_iff.mp g.property.2.1 w)
    let φ (g : S) : Equiv.Perm L := (toExits g).trans (toExits h.some).symm
    have hi : Function.Injective φ := by
      intro g k hk
      apply Subtype.ext
      funext b
      have hh := (toExits h.some).symm.injective (congrArg (fun e : Equiv.Perm L ↦ e b) hk)
      exact congrArg Subtype.val hh
    refine (ENNReal.tsum_comp_le_tsum_of_injective hi (fun _ ↦ (1:ℝ≥0∞))).trans_eq ?_
    simp [L,tsum_fintype,Fintype.card_perm,Finset.card_erase_of_mem hj]
  · let _ : IsEmpty S := not_nonempty_iff.mp h
    simp

/-- The weight at a specified entrance by stopping each ordinary branch on
exit. The empty incidence set has weight one. -/
def rootedWeight (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ) : ℝ≥0∞ :=
  if I = ∅ then 1 else ∫⁻ X, labelCount port I j X ∂Ord.law p d

/-- Factorial upper bound for the stopped-tree weight at each prescribed entrance. -/
theorem rootedWeight_le_factorial (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a)
    {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) : rootedWeight p port I j ≤ ((I.card-1).factorial : ℝ≥0∞) := by
  rw [rootedWeight,ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨_,hj⟩)]
  exact (lintegral_mono (fun X ↦ labelCount_le_factorial port I hj X)).trans_eq (by simp)

/-- The sterile one-particle configuration contributes p₀ for every singleton
incidence, for both possible entrance sites. -/
theorem singleton_weight_lower (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a) (j : ℕ) :
    p.μ 0 ≤ rootedWeight p port {j} j := by
  let A := {X : Ord.Sample d | X.1 [] = 0}
  have hs : MeasurableSet A := ((measurable_pi_apply []).comp measurable_fst) (measurableSet_singleton 0)
  have hroot : MeasurePreserving (fun X : Ord.Sample d ↦ X.1 []) (Ord.law p d) p.μ.toMeasure :=
    (show MeasurePreserving (fun f : OffspringField ↦ f []) (ordinaryLaw p) p.μ.toMeasure from
      ⟨measurable_pi_apply _,BranchingProcess.map_coord _ _⟩).comp measurePreserving_fst
  have hm : Ord.law p d A = p.μ 0 := (hroot.measure_preimage (measurableSet_singleton 0).nullMeasurableSet).trans
    (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _))
  rw [← hm,← lintegral_indicator_one hs,rootedWeight,ite_eq_right (singleton_ne_empty j)]
  apply lintegral_mono
  intro X
  by_cases hx : X ∈ A
  · rw [Set.indicator_of_mem hx]
    let L := ↥(({j} : Finset ℕ).erase j)
    have hn (b : L) : False := by simpa [L] using b.property
    let g (b : L) : List ℕ := (hn b).elim
    have he : exits a (port j).inside X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      cases w with
      | nil => exact hw.1 rfl
      | cons k w =>
        have hh : [k] ∈ ordinaryTree X.1 :=
          Descriptive.Tree.mem_of_append (x := [k]) (y := w) hw.2.1
        obtain ⟨_,hk⟩ := (child_mem_ordinaryTree X.1 [] k).mp hh
        exact Nat.not_lt_zero _ (hx ▸ hk)
    have hf : Fits port {j} j g X := by
      refine ⟨fun b ↦ (hn b).elim,?_,fun b ↦ (hn b).elim⟩
      rw [he]; exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨b,_⟩ ↦ hn b
    exact (show (1:ℝ≥0∞) = (if Fits port {j} j g X then 1 else 0) from (ite_eq_left hf).symm).le.trans
      (ENNReal.le_tsum (f := fun f ↦ if Fits port {j} j f X then (1:ℝ≥0∞) else 0) g)
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- Choose the least label as entrance to evaluate the stopped-tree weight.
The empty incidence set has weight one. -/
def weight (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) : ℝ≥0∞ :=
  if h : I.Nonempty then rootedWeight p port I (I.min' h) else 1

/-- The actual sampled weight with a fixed choice of entrance is finite for every label set. -/
theorem weight_ne_top (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) :
    weight p port I ≠ ⊤ := by
  unfold weight
  split
  next h => exact ((rootedWeight_le_factorial p port (min'_mem _ h)).trans_lt (ENNReal.natCast_lt_top _)).ne
  next => exact ENNReal.one_ne_top

open BRW.Colonies.DeletionExpansion (coefficient)
open BRW.Colonies.DeletionExpansion (coefficient_spec)

/-- For the stopped dimer weights, the uniform deletion estimate of §6.1
implies the strictly positive subset expansion, with one epsilon for all
port assignments and all dimers. -/
theorem coefficients_of_deletion (p : CriticalOffspring) (C : ℝ≥0)
    (hd : ∀ (a : Site d) (port : ℕ → Port a) (I : Finset ℕ),
      ∑ i ∈ I, (weight p port (I.erase i)).toNNReal ≤ C * (weight p port I).toNNReal) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (a : Site d) (port : ℕ → Port a),
      ∃ B : Finset ℕ → ℝ≥0, ∀ I, 0 < B I ∧
        weight p port I = ∑ J ∈ I.powerset, (B J : ℝ≥0∞)*(ε:ℝ≥0∞)^(I.card-J.card) := by
  let ε := (2*C+1)⁻¹
  have he : 0 < ε := inv_pos.mpr (by positivity)
  have hc : ε*C < 1 := by
    change (2*C+1)⁻¹*C < 1
    rw [mul_comm,← div_eq_mul_inv,div_lt_one (by positivity)]
    have hn : (0:ℝ≥0) ≤ C := zero_le
    linarith
  refine ⟨ε,he,fun a port ↦ ?_⟩
  let w (I : Finset ℕ) := (weight p port I).toNNReal
  have hw : ∀ I, 0 < w I := by
    intro I
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · simp [w,weight]
      · have h := (ih (I.erase i) (erase_ssubset hi)).trans_le
          ((single_le_sum (f := fun j ↦ w (I.erase j)) (fun _ _ ↦ zero_le) hi).trans (hd a port I))
        by_contra! hn
        have hz := le_antisymm hn zero_le
        change 0 < C * w I at h
        simp [hz] at h
  refine ⟨coefficient ε w,fun I ↦ ?_⟩
  obtain ⟨hp,hs⟩ := coefficient_spec ε w hc hw (hd a port) I
  refine ⟨hp,?_⟩
  have hh := congrArg (fun a : ℝ≥0 ↦ (a:ℝ≥0∞)) hs
  rw [show ((w I : ℝ≥0):ℝ≥0∞) = weight p port I from ENNReal.coe_toNNReal (weight_ne_top p port I)] at hh
  refine hh.trans ?_
  simp only [ENNReal.ofNNReal_finsetSum,ENNReal.coe_mul,ENNReal.coe_pow]
  exact sum_congr rfl fun J hJ ↦ by rw [card_sdiff_of_subset (mem_powerset.mp hJ)]

end BRW.Simplified.Dimer
