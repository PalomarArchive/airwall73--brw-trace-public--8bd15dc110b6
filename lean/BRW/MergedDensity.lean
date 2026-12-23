module

public import BRW.SimplifiedLocal
import all BRW.SimplifiedFiniteSpine
import all BRW.SimplifiedAnnulus

@[expose] public section

/-! Dec23 (3.4). The indicator of reaching i is part of the left
measure. This also treats i = 0, where the annulus excludes the root. -/

noncomputable section
open MeasureTheory LatticeProb Filter
open scoped ENNReal Topology Classical
namespace BRW.Merged
open Simplified Simplified.Local
open private measurable_slot measurable_prefixEvent measurableSet_endpoint preimage_prefix readPrefix_truncate
  from BRW.SimplifiedFiniteSpine
open private prefix_site_in_cube from BRW.SimplifiedAnnulus

variable {d : ℕ}

def longEnough (i : ℕ) : Set (SpineRecord d) := {r | i < r.emptySlot.length}

theorem measurable_length (i : ℕ) : MeasurableSet (longEnough (d := d) i) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  let _ : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ ↦ trivial⟩
  exact measurable_slot (Set.to_countable {w : List ℕ | i < w.length}).measurableSet

theorem measurable_location (i : ℕ) :
    Measurable (fun ω : SpatialSample d ↦ spatialSpine 0 ω i) :=
  measurable_to_countable' (measurableSet_endpoint i)

variable [NeZero d]

def density (R i : ℕ) (ω : SpatialSample d) : ℝ≥0∞ :=
  (annulusGreen R (0 : Site d))⁻¹ * annulusGreen R (spatialSpine 0 ω i)

theorem measurable_density (R i : ℕ) : Measurable (density (d := d) R i) :=
  measurable_const.mul ((measurable_of_countable (annulusGreen R)).comp (measurable_location i))

theorem prefix_at (p : CriticalOffspring) (R i : ℕ)
    {S : Set (SpineRecord d)} (hS : MeasurableSet S) (x : Site d) :
    finiteSpineLaw p R (prefixEvent i S x) =
      (annulusGreen R (0 : Site d))⁻¹ *
        (spatialLaw p d {ω | truncateSpine i ω ∈ S ∧ spatialSpine 0 ω i = x} *
          annulusGreen R x) := by
  cases i with
  | succ i => exact finiteSpineLaw_prefix p R i S hS x
  | zero =>
    let E := {ω : SpatialSample d | truncateSpine 0 ω ∈ S ∧ spatialSpine 0 ω 0 = x}
    have hm : MeasurableSet E := ((measurable_truncateSpine _) hS).inter (measurableSet_endpoint _ x)
    have hH := measurable_prefixEvent 0 hS x
    have h (z) (hz : z ∈ spineAnnulus d R) :
        endpointMeasure p z (prefixEvent 0 S x) = spatialLaw p d E * srwGreen x z := by
      have hn : z ≠ 0 := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hz).2
          ((mem_latticeCube_iff_dist_le _ _ (by positivity)).2 (by simp))
      have hz0 : spatialLaw p d E * srwMass 0 x z = 0 := by
        by_cases he : x = 0
        · simp [srwMass, he, Ne.symm hn]
        · have hE : E = ∅ := by simp [E,spatialSpine,spine,Ne.symm he]
          simp [hE]
      rw [endpointMeasure,Measure.sum_apply _ hH,srwGreen,← ENNReal.tsum_mul_left]
      conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable,hz0,zero_add]
      refine tsum_congr fun n ↦ ?_
      rw [Measure.map_apply (measurable_truncateSpine _) hH,
        preimage_prefix (Nat.zero_le _), Measure.restrict_apply hm]
      simpa only [zero_add] using prefix_endpoint_mass p 0 (n+1) S hS x z
    rw [finiteSpineLaw,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    exact congrArg (_ * ·) ((Finset.sum_congr rfl h).trans (Finset.mul_sum ..).symm)

theorem prefix_law (p : CriticalOffspring) (R i : ℕ) :
    ((finiteSpineLaw p R).restrict (longEnough i)).map (readPrefix i) =
      ((spatialLaw p d).withDensity (density R i)).map (truncateSpine i) := by
  ext S hS
  let H := prefixEvent i S
  let E (x : Site d) := {ω : SpatialSample d | truncateSpine i ω ∈ S ∧ spatialSpine 0 ω i = x}
  have hE (x) : MeasurableSet (E x) :=
    ((measurable_truncateSpine _) hS).inter (measurableSet_endpoint _ _)
  have hH (x) : MeasurableSet (H x) := measurable_prefixEvent i hS _
  have hdH : Pairwise (fun x y ↦ Disjoint (H x) (H y)) := fun _ _ hxy ↦
    Set.disjoint_left.mpr fun _ hx hy ↦ hxy (Sum.inr.inj (hx.2.2.symm.trans hy.2.2))
  have hdE : Pairwise (fun x y ↦ Disjoint (E x) (E y)) := fun _ _ hxy ↦
    Set.disjoint_left.mpr fun _ hx hy ↦ hxy (hx.2.symm.trans hy.2)
  have h₁ : finiteSpineLaw p R (readPrefix i ⁻¹' S ∩ longEnough i) =
      finiteSpineLaw p R (⋃ x, H x) := by
    refine le_antisymm (finiteSpineLaw_mono_on_truncations p R
      (((measurable_readPrefix _) hS).inter (measurable_length _)) (.iUnion hH) ?_) ?_
    · intro n ω h
      have hl : i ≤ n+1 := by simpa [longEnough,truncateSpine] using h.2
      have he : ω ∈ truncateSpine (n+1) ⁻¹' prefixEvent i S (spatialSpine 0 ω i) := by
        rw [preimage_prefix hl]
        have hm : truncateSpine (n+1) ω ∈ readPrefix i ⁻¹' S := h.1
        exact ⟨(readPrefix_truncate hl ω) ▸ (show readPrefix i (truncateSpine (n+1) ω) ∈ S from hm),rfl⟩
      exact Set.mem_iUnion.mpr ⟨_,he⟩
    · apply measure_mono
      intro r hr
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hr
      exact ⟨hx.2.1,hx.1⟩
  have h₂ : truncateSpine i ⁻¹' S = ⋃ x, E x := by
    ext ω
    exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨_,h,rfl⟩,fun h ↦ by
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
      exact hx.1⟩
  rw [Measure.map_apply (measurable_readPrefix _) hS,Measure.restrict_apply
    ((measurable_readPrefix _) hS),h₁,measure_iUnion hdH hH,
    Measure.map_apply (measurable_truncateSpine _) hS,h₂,measure_iUnion hdE hE]
  refine tsum_congr fun x ↦ ?_
  have he : (∫⁻ ω in E x, density R i ω ∂spatialLaw p d) =
      ∫⁻ _ in E x, (annulusGreen R (0 : Site d))⁻¹ * annulusGreen R x ∂spatialLaw p d := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hE x)] with ω hw
    rw [density,hw.2]
  rw [withDensity_apply _ (hE x),he,setLIntegral_const]
  exact (prefix_at p R i hS x).trans (by dsimp [E]; ac_rfl)

theorem prefix_density (p : CriticalOffspring) (R i : ℕ)
    {F : SpineRecord d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r in longEnough i, F (readPrefix i r) ∂finiteSpineLaw p R) =
      ∫⁻ ω, density R i ω * F (truncateSpine i ω) ∂spatialLaw p d := by
  rw [← lintegral_map hF (measurable_readPrefix i),prefix_law,
    lintegral_map hF (measurable_truncateSpine i)]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_density R i)
    (hF.comp (measurable_truncateSpine i))

end BRW.Merged
