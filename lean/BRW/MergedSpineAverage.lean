module

public import BRW.MergedSpineAtoms

@[expose] public section

/-! Expand arbitrary nonnegative conditional integrals over their
countable support. No approximation of an unbounded test by continuous
or cylinder functions is required. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five
variable [ambientStar : StarDimension] {p : CriticalOffspring} {D : Observations starDim}
  (Φ : TestInput → ℝ≥0∞)

def row (D : Observations starDim) (A : subsets D) (e : crossing D A.val) : CutMark → ℝ≥0∞ :=
  {m : CutMark | m.rootSide = A.val ∧ m.edge = e.val}.indicator
    (fun _ ↦ Φ ⟨D,A.val,e.val⟩)

theorem read_atom {m : CutMark} (hm : m ∈ BRW.Merged.Star.atoms D) :
    Φ ⟨D,m.rootSide,m.edge⟩ = ∑' A : subsets D, ∑' e : crossing D A.val, row Φ D A e m := by
  let a : subsets D := ⟨m.rootSide,hm.1⟩
  let f : crossing D a.val := ⟨m.edge,hm.2⟩
  rw [tsum_eq_single a]
  · rw [tsum_eq_single f]
    · exact (Set.indicator_of_mem
        (show m ∈ {z : CutMark | z.rootSide = a.val ∧ z.edge = f.val} from ⟨rfl,rfl⟩)
        (fun _ : CutMark ↦ Φ ⟨D,a.val,f.val⟩)).symm
    · exact fun e he ↦ Set.indicator_of_notMem
        (show m ∉ {z : CutMark | z.rootSide = a.val ∧ z.edge = e.val}
          from fun h ↦ he (Subtype.ext h.2.symm)) _
  · intro A hA
    exact ENNReal.tsum_eq_zero.mpr fun e ↦ Set.indicator_of_notMem
      (show m ∉ {z : CutMark | z.rootSide = A.val ∧ z.edge = e.val}
        from fun h ↦ hA (Subtype.ext h.1.symm)) _

theorem Regular.atomic_mean (r : Regular p D) (hc : (subsets D).Countable)
    (ha : ∀ᵐ m ∂intensity p D, m ∈ BRW.Merged.Star.atoms D) :
    conditionalCutMean (intensity p) Φ D =
      ∑' A : subsets D, ∑' e : crossing D A.val,
        joint (intensity p) D A.val e.val * Φ ⟨D,A.val,e.val⟩ := by
  let _ := hc.to_subtype
  let _ (A : subsets D) := (r.geom.crossing_finite A.property.1).to_subtype
  have hm (A : subsets D) (e : crossing D A.val) : Measurable (row Φ D A e) :=
    measurable_const.indicator (measurable_atom A.property.1 e.val)
  unfold conditionalCutMean
  rw [lintegral_congr_ae (ha.mono fun _ h ↦ read_atom Φ h)]
  rw [lintegral_tsum (fun A ↦ (Measurable.tsum (hm A)).aemeasurable)]
  refine tsum_congr fun A ↦ ?_
  rw [lintegral_tsum (fun e ↦ (hm A e).aemeasurable)]
  refine tsum_congr fun e ↦ ?_
  rw [row,lintegral_indicator_const (measurable_atom A.property.1 e.val),joint,mul_comm]

theorem Regular.boundary_mean (r : Regular p D) (hc : (subsets D).Countable)
    (ha : ∀ᵐ m ∂intensity p D, m ∈ BRW.Merged.Star.atoms D) :
    conditionalCutMean (intensity p) Φ D = ∑' A : subsets D,
      (alpha (intensity p) D A.val * (cutConductance D A.val)⁻¹) * crossingSum Φ D A.val := by
  rw [r.atomic_mean Φ hc ha]
  refine tsum_congr fun A ↦ ?_
  rw [crossingSum,← ENNReal.tsum_mul_left]
  refine tsum_congr fun e ↦ ?_
  rw [(r.exchange A.val A.property.1 A.property.2).2 _ e.property,div_eq_mul_inv]
  ac_rfl

theorem conditional_endpoint_exchange (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, ∀ Ψ : TestInput → ℝ≥0∞,
      conditionalCutMean (intensity p) Ψ D =
        conditionalCutMean (intensity p) (averageTest Ψ) D := by
  filter_upwards [regular p,subsets_countable p,bounded_posterior p] with D r hc hb Ψ
  change Regular p D at r
  have ha := r.atoms hc hb
  rw [r.boundary_mean Ψ hc ha,r.boundary_mean (averageTest Ψ) hc ha]
  exact tsum_congr fun _ ↦ congrArg (_ * ·) (crossingSum_average ..).symm

end BRW.Merged.Star
