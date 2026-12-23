module

public import BRW.MergedStarBounds
public import BRW.MergedStarSegment
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! The conditional intensity current is the posterior mean of the
oriented full-spine indicator, with no infinite signed integral. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five
open BRW.Cut (listed)
open private measurableSet_listed from BRW.ProofOutsideEstimate
open BRW.Cut (separates fromName toName)
attribute [local instance] Cut.cutIntensitySiteBorel Cut.cutIntensityNameBorel
  Cut.cutIntensityTerminalTopology Cut.cutIntensityTerminalSpace
  Cut.cutIntensityTerminalBorel Cut.cutIntensityTerminalPolish
  Cut.outsideTerminalInhabited Cut.outsideNameInhabited Cut.outsideProductMeasurableEq

variable [ambientStar : StarDimension]

def oriented (D : Observations starDim) (e : NamedEdge starDim) (b : Bool) (m : CutMark) :=
  crossingTest (fun _ ↦ e) b ⟨D,m.rootSide,m.edge⟩

def uses (D : Observations starDim) (e : NamedEdge starDim) (b : Bool) (x : Sample) :=
  ∑' n, oriented D e b (mark n x)

def full (D : Observations starDim) (e : NamedEdge starDim) (x : Sample) :=
  (uses D e true x).toReal - (uses D e false x).toReal

variable {D : Observations starDim} {p : CriticalOffspring} {x : Sample}
  {e : NamedEdge starDim}

theorem measurable_oriented (D : Observations starDim) (e : NamedEdge starDim) (b : Bool) :
    Measurable (oriented D e b) := by
  have hm (v : Name) : MeasurableSet {m : CutMark | v ∈ m.rootSide} := by
    change MeasurableSet {z : Slots Name × NamedEdge starDim | v ∈ listed z.1}
    exact measurableSet_listed measurable_fst measurable_const
  exact Measurable.ite ((measurable_mark_edge e).inter
    ((hm (fromName e b)).inter (hm (toName e b)).compl)) measurable_const measurable_const

theorem measurable_uses (D : Observations starDim) (e : NamedEdge starDim) (b : Bool) :
    Measurable (uses D e b) :=
  Measurable.tsum (fun n ↦ (measurable_oriented D e b).comp (measurable_mark n))

theorem Spine.uses_one (h : Spine D x) {n : ℕ} (he : edgeAt x n = e) (b : Bool) :
    uses D e b x = oriented D e b (mark n x) := by
  refine tsum_eq_single n fun m hm ↦ ?_
  exact ite_eq_right fun ha ↦ hm (h.edge_injective (ha.1.trans he.symm))

theorem uses_none (D : Observations starDim) (he : ∀ n, edgeAt x n ≠ e) (b : Bool) :
    uses D e b x = 0 :=
  ENNReal.tsum_eq_zero.mpr fun n ↦ ite_eq_right fun ha ↦ he n ha.1

theorem Spine.uses_le_one (h : Spine D x) (e : NamedEdge starDim) (b : Bool) :
    uses D e b x ≤ 1 := by
  by_cases he : ∃ n, edgeAt x n = e
  · obtain ⟨n,hn⟩ := he
    rw [h.uses_one hn]
    unfold oriented crossingTest
    split <;> simp
  · rw [uses_none D (not_exists.mp he)]
    simp

theorem Spine.full_on (h : Spine D x) {n : ℕ} (he : edgeAt x n = e) :
    full D e x = sign e (sideAt x n) := by
  rw [full,h.uses_one he,h.uses_one he]
  change (mark n x).edge = e at he
  by_cases ha : e.1.carrier ∈ (mark n x).rootSide <;>
    by_cases hb : e.2.carrier ∈ (mark n x).rootSide <;>
    simp [oriented,crossingTest,separates,fromName,toName,he,ha,hb,sign,sideAt]

theorem Regular.full_mean (r : Regular p D) (e : NamedEdge starDim) :
    (∫ x, full D e x ∂posterior p D) = spineCurrent (intensity p) D e := by
  have hb (b : Bool) := r.path.mono fun x hx ↦ hx.uses_le_one e b
  have hi (b : Bool) : Integrable (fun x ↦ (uses D e b x).toReal) (posterior p D) := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_uses D e b).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [hb b] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx
  have hm (b : Bool) :
      (∫ x, (uses D e b x).toReal ∂posterior p D) =
      (conditionalCutMean (intensity p) (crossingTest (fun _ ↦ e) b) D).toReal := by
    rw [integral_toReal (measurable_uses D e b).aemeasurable
      ((hb b).mono fun _ h ↦ h.trans_lt ENNReal.one_lt_top)]
    change _ = (∫⁻ m, oriented D e b m ∂intensity p D).toReal
    rw [r.dis,lintegral_sum_measure]
    unfold uses
    rw [lintegral_tsum (f := fun n x ↦ oriented D e b (mark n x))
      (fun n ↦ ((measurable_oriented D e b).comp (measurable_mark n)).aemeasurable)]
    simp_rw [lintegral_map (measurable_oriented D e b) (measurable_mark _)]
  unfold full
  rw [integral_sub (hi true) (hi false),hm,hm]
  rfl

end BRW.Merged.Star
