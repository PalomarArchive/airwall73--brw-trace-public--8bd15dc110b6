module

public import BRW.SimplifiedContacts
import all BRW.ProofContactsGrowLinearly
import all BRW.SimplifiedContacts

@[expose] public section

/-! Exact pair law from §§1.3 and 8.2. Conditional on a genealogy,
the difference of any two specified particle sites in distinct bushes
has the walk marginal at their tree distance. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Scale
open Recurrence Simplified
open BRW (InBushAt bushSize meanAtDepth pathAddress)
open private bushSize_zero bushSize_eq_tsum measurable_bushSize bushSize_pair_mean pathAddress_length
  displacement_mass from BRW.ProofContactsGrowLinearly
open BRW.Simplified (near offsets pairAt atDepth)
open private measurable_near mem_offsets measurable_pairAt measurable_atDepth
  from BRW.SimplifiedContacts

variable {d : ℕ} [NeZero d]

def population (i h : ℕ) (g : KestenSample) := bushSize i h g

def generation (p : CriticalOffspring) (h : ℕ) := meanAtDepth p h

theorem population_mean (p : CriticalOffspring) (i h : ℕ) :
    (∫⁻ g, population i h g ∂kestenLaw p) = generation p h := by
  have he := bushSize_pair_mean p (show i ≠ i+1 by omega) h 0
  rw [show meanAtDepth p 0 = 1 from rfl,mul_one] at he
  simp only [bushSize_zero,mul_one] at he
  exact he

theorem generation_zero (p : CriticalOffspring) : generation p 0 = 1 := rfl

theorem generation_pos (p : CriticalOffspring) (j : ℕ) :
    generation p (j+1) = p.variance := rfl

theorem displacement (g : KestenSample) {i j h k : ℕ} (hij : i < j)
    {w z : List ℕ} (hw : w ∈ bush g i) (hz : z ∈ bush g j)
    (hl : w.length = i+h) (hr : z.length = j+k) (u : Site d) :
    edgeStepLaw d {δ | position 0 δ z - position 0 δ w = u} =
      srwMass (h+(j-i)+k) 0 u := by
  have hp : spine g (i+1) <+: z := (spine_prefix g hij).trans hz.2.1
  obtain ⟨a,rfl⟩ := hw.2.1
  obtain ⟨b,rfl⟩ := (spine_prefix g hij.le).trans hz.2.1
  let r := spine g i
  have hdis (s : Fin a.length) (t : Fin b.length) : pathAddress r a s ≠ pathAddress r b t := by
    intro he
    have hv : pathAddress r b t <+: r ++ b :=
      (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
    have hv' : spine g (i+1) <+: pathAddress r b t := by
      apply List.prefix_of_prefix_length_le hp hv
      rw [length_spine,pathAddress_length]
      simp [r]
    rw [← he] at hv'
    exact hw.2.2 (hv'.trans ((List.prefix_append_right_inj _).mpr (List.take_prefix _ _)))
  have hlen : a.length+b.length = h+(j-i)+k := by
    simp only [List.length_append,length_spine] at hl hr
    omega
  rw [← hlen]
  exact displacement_mass r a b hdis u

def shortOffsets (d : ℕ) := (offsets d).filter (fun u ↦ graphNorm u ≤ 3)

theorem mem_short (u : Site d) : u ∈ shortOffsets d ↔ graphNorm u ≤ 3 :=
  mem_filter.trans ⟨And.right,fun h ↦ ⟨mem_offsets h,h⟩⟩

def shortMass (d : ℕ) [NeZero d] (m : ℕ) : ℝ≥0∞ :=
  ∑ u ∈ shortOffsets d, srwMass m 0 u

theorem short_probability (g : KestenSample) {i j h k : ℕ} (hij : i < j)
    {w z : List ℕ} (hw : InBushAt g i h w) (hz : InBushAt g j k z) :
    edgeStepLaw d {δ | near w z δ} = shortMass d (h+(j-i)+k) := by
  let E (u : Site d) := {δ | position 0 δ z - position 0 δ w = u}
  have he : {δ : StepField d | near w z δ} = ⋃ u ∈ shortOffsets d, E u := by
    ext δ
    simp [E,mem_short,near]
  have hd : Set.PairwiseDisjoint (shortOffsets d : Set _) E := by
    intro a _ b _ hne
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hne (ha.symm.trans hb)
  have hm (a : Site d) : MeasurableSet (E a) :=
    measurableSet_eq_fun ((measurable_position 0 z).sub (measurable_position 0 w)) measurable_const
  rw [he,measure_biUnion_finset hd (fun u _ ↦ hm u)]
  exact sum_congr rfl fun u _ ↦ displacement g hij hw.2 hz.2 hw.1 hz.1 u

def pairsAt (i j h k : ℕ) (ω : SpatialSample d) := atDepth i j h k ω

theorem pairs_given_tree (g : KestenSample) {i j : ℕ} (hij : i < j) (h k : ℕ) :
    (∫⁻ δ, pairsAt i j h k (g,δ) ∂edgeStepLaw d) =
    shortMass d (h+(j-i)+k) * (population i h g * population j k g) := by
  let B (i h : ℕ) (w : List ℕ) : ℝ≥0∞ := if InBushAt g i h w then 1 else 0
  let C := shortMass d (h+(j-i)+k)
  have hm (w : List ℕ × List ℕ) : Measurable (fun δ : StepField d ↦ pairAt i j h k w (g,δ)) :=
    (measurable_pairAt i j h k w).comp measurable_prodMk_left
  unfold pairsAt atDepth population
  rw [lintegral_tsum (fun w ↦ (hm w).aemeasurable),bushSize_eq_tsum g i h,bushSize_eq_tsum g j k]
  calc
    _ = ∑' w : List ℕ × List ℕ, C * (B i h w.1 * B j k w.2) := by
      apply tsum_congr
      intro w
      by_cases hw : InBushAt g i h w.1 <;> by_cases hz : InBushAt g j k w.2 <;>
        simp only [pairAt,B,hw,hz,true_and,false_and,and_false,ite_true,ite_false,
          mul_one,mul_zero,lintegral_zero]
      have he := lintegral_indicator_one (μ := edgeStepLaw d) (measurable_near w.1 w.2)
      simp only [Set.indicator_apply,Pi.one_apply,Set.mem_ofPred_eq] at he
      rw [he]
      exact short_probability g hij hw hz
    _ = _ := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
      rfl

theorem pairs_mean (p : CriticalOffspring) {i j : ℕ} (hij : i < j) (h k : ℕ) :
    (∫⁻ ω, pairsAt i j h k ω ∂spatialLaw p d) =
    shortMass d (h+(j-i)+k) * (generation p h * generation p k) := by
  have hme : Measurable (fun ω : SpatialSample d ↦ pairsAt i j h k ω) := measurable_atDepth i j h k
  rw [spatialLaw,lintegral_prod _ hme.aemeasurable]
  simp_rw [pairs_given_tree _ hij]
  have hm : Measurable (fun g ↦ population i h g * population j k g) :=
    (measurable_bushSize i h).mul (measurable_bushSize j k)
  rw [lintegral_const_mul _ hm]
  exact congrArg (_ * ·) (bushSize_pair_mean p hij.ne h k)

end BRW.Merged.Scale
