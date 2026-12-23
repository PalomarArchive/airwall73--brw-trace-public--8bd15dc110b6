module

public import BRW.SimplifiedEndpointRayTransport
public import BRW.SimplifiedBoundarySum
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! The finite two-tree identity for arbitrary nonnegative public tests
in every dimension at least five. The left side samples the original endpoint tree once;
the right side samples the two ordinary trees and their pooled marks once. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine

/-- The product-cylinder readout for every actual edge of a finite spine, indexed in its original order. -/
theorem jointCut_edges {ω : SpatialSample starDim}
    (h : ∀ i k : ℕ, ∃! t : SpatialCutPrefix × SpatialCutPrefix, t.1.1.exitWord.length=i+1 ∧
      t.2.1.exitWord.length=k+1 ∧ ω∈jointCut t.1 t.2) (n : ℕ) (i : Fin (n+1)) :
    ∃! t : SpatialCutPrefix × SpatialCutPrefix, endpointDepth t.1 t.2=n+1 ∧ ω∈jointCut t.1 t.2 ∧ t.1.1.exitWord.length=i.val+1 := by
  obtain ⟨q,⟨hl,hr,hq⟩,hu⟩ := h i.val (n-i.val)
  have hi := i.isLt
  refine ⟨q,⟨by dsimp [endpointDepth]; omega,hq,hl⟩,?_⟩
  rintro t ⟨ht,hw,ha⟩
  have hb := List.length_pos_iff.mpr t.2.1.exit_nonempty
  dsimp [endpointDepth] at ht
  exact hu t ⟨ha,by omega,hw⟩

/-- Agreement with a measurable chartwise test at each cut gives both native measurability and equality of the auxiliary integrals. -/
theorem native_test_integral {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) {n : ℕ} (hn : endpointDepth c d=n)
    (i : Fin n) (hi : c.1.exitWord.length=i.val+1) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    Measurable (fun X ↦ Φ (vacantRayTest ω n i X)) ∧
      ∀ hf : (vacantNetwork ω n).vertices.Finite,
        (∫⁻ X, Φ (vacantRayTest ω n i X) ∂(vacantNetwork ω n).law hf) =
        ∫⁻ Y, Φ (pooledTest ((reversed_facing_iff z c d).mpr hz) Y) ∂joinedPairLaw ((reversed_facing_iff z c d).mpr hz) := by
  subst n
  have H := endpoint_randomization_preserving h hz
  have hm := measurable_pooled_test ((reversed_facing_iff z c d).mpr hz) hΦ
  simp_rw [vacantRayTest_transport h hz i hi]
  exact ⟨hm.comp H.measurable,fun _ ↦ H.lintegral_comp hm⟩

/-- The common-draw sum on the native finite ray equals the earlier disintegration into facing ordinary prefix charts. -/
theorem vacantPathIntegral_charts (p : CriticalOffspring) (z : Site starDim) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    vacantPathIntegral p z Φ = endpointPairIntegral p z (fun c f ↦ if h : facingPrefixes z c f then
      ∫⁻ X, Φ (pooledTest h X) ∂joinedPairLaw h else 0) := by
  let μ := spatialLaw p starDim
  let val (q : SpatialCutPrefix × SpatialCutPrefix) :=
    let f := reversePrefix q.2 (facingStep q.1)
    if h : facingPrefixes z q.1 f then ∫⁻ X, Φ (pooledTest h X) ∂joinedPairLaw h else 0
  apply tsum_congr; intro n
  apply lintegral_congr_ae
  apply (ae_restrict_iff' (measurableSet_endpoint (n+1) z)).mpr
  filter_upwards [jointCut_partition p] with ω part hz
  let V : Set (SpatialCutPrefix × SpatialCutPrefix) := {q | endpointDepth q.1 q.2=n+1 ∧ ω∈jointCut q.1 q.2}
  have index (q : V) : ∃ i : Fin (n+1), q.val.1.1.exitWord.length=i.val+1 := by
    have ht := q.property.1
    dsimp [endpointDepth] at ht
    have hp := List.length_pos_iff.mpr q.val.1.1.exit_nonempty
    exact ⟨⟨q.val.1.1.exitWord.length-1,by omega⟩,by simp; omega⟩
  let idx (q : V) := (index q).choose
  have hi (q : V) : q.val.1.1.exitWord.length=(idx q).val+1 := (index q).choose_spec
  have I : Function.Bijective idx := by
    constructor
    · intro a b he
      obtain ⟨q,_,hu⟩ := jointCut_edges part n (idx b)
      exact Subtype.ext ((hu _ ⟨a.property.1,a.property.2,he ▸ hi a⟩).trans (hu _ ⟨b.property.1,b.property.2,hi b⟩).symm)
    · intro i
      obtain ⟨q,⟨ht,hw,hh⟩,_⟩ := jointCut_edges part n i
      let a : V := ⟨q,ht,hw⟩
      exact ⟨a,Fin.ext (Nat.add_right_cancel ((hi a).symm.trans hh))⟩
  let e := Equiv.ofBijective idx I
  have H (q : V) : Measurable (fun X ↦ Φ (vacantRayTest ω (n+1) (idx q) X)) ∧
      ∀ hf : (vacantNetwork ω (n+1)).vertices.Finite, (∫⁻ X, Φ (vacantRayTest ω (n+1) (idx q) X) ∂(vacantNetwork ω _).law hf)=val q.val := by
    have site := jointCut_endpoint q.property.2
    rw [show q.val.1.1.exitWord.length+(q.val.2.1.exitWord.length-1)=n+1 from q.property.1] at site
    have hs := site.symm.trans (show spatialSpine 0 ω (n+1)=z from hz)
    dsimp only [val]
    rw [dite_eq_left ((reversed_facing_iff ..).mpr hs)]
    exact native_test_integral q.property.2 hs q.property.1 _ (hi q) Φ hΦ
  have hf : (vacantNetwork ω (n+1)).vertices.Finite := by
    let a := e.symm ⟨0,by omega⟩
    rw [← a.property.1]; exact vacantNetwork_finite a.property.2
  rw [vacantRaySum,dite_eq_left hf,lintegral_finsetSum _ (fun i _ ↦ by obtain ⟨a,rfl⟩ := I.2 i; exact (H a).1)]
  change (∑ i : Fin (n+1), _) = ∑' q : SpatialCutPrefix × SpatialCutPrefix,
    if endpointDepth q.1 q.2=n+1 then (jointCut q.1 q.2).indicator (fun _ ↦ val q) ω else 0
  let F (i : Fin (n+1)) := ∫⁻ X, Φ (vacantRayTest ω (n+1) i X) ∂(vacantNetwork ω (n+1)).law hf
  calc
    (∑ i, F i) = ∑' i, F i := (tsum_fintype F).symm
    _ = ∑' q : V, F (e q) := (e.tsum_eq F).symm
    _ = ∑' q : V, val q.val := tsum_congr fun q ↦ (H q).2 hf
    _ = _ := by
      rw [tsum_subtype V val]
      apply tsum_congr; intro q
      by_cases ht : endpointDepth q.1 q.2=n+1 <;> by_cases hw : ω∈jointCut q.1 q.2 <;> simp [V,ht,hw]

/-- Equation (pairlaw) in every dimension at least five with the original whole endpoint observation, one named completion on each side, and all measurable public tests. -/
theorem vacant_path_forest_pairlaw (p : CriticalOffspring) (z : Site starDim) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    vacantPathIntegral p z Φ = (2 * (starDim : ℝ≥0∞))/(p.μ 0)^2 * ∫⁻ T, forestBoundaryMean z T Φ ∂(Ord.law p starDim).prod (Ord.law p starDim) :=
  (vacantPathIntegral_charts p z Φ hΦ).trans (endpoint_forest_boundary_pairlaw p z Φ hΦ)

end BRW.Simplified
