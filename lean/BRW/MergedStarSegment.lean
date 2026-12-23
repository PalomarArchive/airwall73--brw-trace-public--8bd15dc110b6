module

public import BRW.MergedStarFlux

@[expose] public section

/-! Dec23 §5.1 on the observed star network. The same conditional
sample realizes the current, the flux bound and the middle term. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified.Segment

variable [ambientStar : StarDimension]

def mean (p : CriticalOffspring) (D : Observations starDim) (s t : ℝ) (e : D.pairs) : ℝ :=
  ∫ x, current D s t x e ∂posterior p D

def cost (D : Observations starDim) (s t : ℝ) :=
  value D s t Set.univ (fun A ↦ ((cutConductance D A).toReal)⁻¹)

variable {p : CriticalOffspring} {D : Observations starDim} (r : Regular p D)
  {s t : ℝ}

include r

/-- Equation (5.1) keeps parallel candidate edges distinct. -/
theorem Regular.mean_eq (s : ℝ) (ht : 0 ≤ t) :
    mean p D s t = (net r.geom).combination (window r.loc s t) (weight p D) := by
  funext e
  rw [mean,show (fun x ↦ current D s t x e) = value D s t {e.val} (sign e.val) from rfl,
    (r.expected s ht {e.val} (fun A ↦ measurable_single A e.val) (sign e.val)).2]
  apply sum_congr rfl
  intro A ha
  have he : sign e.val A = cutSign ends A e.val := by
    by_cases h₁ : e.val.1.carrier ∈ A <;> by_cases h₂ : e.val.2.carrier ∈ A <;>
      simp [sign,cutSign,ends,h₁,h₂]
  rw [he]
  exact r.joint_eq A (from_stars ha) e

/-- Equation (5.4) with the identical two cutoffs and posterior. -/
theorem Regular.middle (s : ℝ) (ht : 0 ≤ t) :
    Integrable (cost D s t) (posterior p D) ∧
    (∫ x, cost D s t x ∂posterior p D) =
      ∑ A ∈ window r.loc s t, weight p D A / (net r.geom).kappa A := by
  obtain ⟨hi,he⟩ := r.expected s ht Set.univ measurable_occ
    (fun A ↦ ((cutConductance D A).toReal)⁻¹)
  refine ⟨hi,he.trans ?_⟩
  apply sum_congr rfl
  intro A _
  rw [r.occurs, cut_conductance r.geom,ENNReal.toReal_ofReal ((net r.geom).kappa_nonneg A),
    div_eq_mul_inv]

/-- A path can enter and leave B many times. The inequality is valid for
every B, including a side realized only on a different compatible path. -/
theorem Regular.flux_le (s : ℝ) (ht : 0 ≤ t) (B : Finset Name) :
    (net r.geom).flux B (mean p D s t) ≤ 1 := by
  let G := net r.geom
  let μ := posterior p D
  have hi (e : D.pairs) : Integrable (fun x ↦ current D s t x e) μ :=
    (r.expected s ht {e.val} (fun A ↦ measurable_single A e.val) (sign e.val)).1
  have hi' (e : D.pairs) := (hi e).mul_const (cutSign G.ends B e)
  have h : (∫ x, G.flux B (current D s t x) ∂μ) ≤ ∫ _ : Sample, (1 : ℝ) ∂μ := by
    apply integral_mono_ae (integrable_finsetSum _ (fun e _ ↦ hi' e)) (integrable_const _)
    exact r.path.mono fun _ hx ↦ hx.flux_le r.geom r.loc ht B
  unfold Network.flux at h
  rw [integral_finsetSum _ (fun e _ ↦ hi' e),integral_const,probReal_univ,one_smul] at h
  simp_rw [integral_mul_const] at h
  exact h

/-- The conclusions hold simultaneously for the same network, on the
whole family of real windows and against arbitrary unit flows. -/
theorem Regular.segment (hs : 0 ≤ s) (hst : s < t) :
    let G := net r.geom
    let θ := ENNReal.ofReal (∫ x, cost D s t x ∂posterior p D)
    G.energy (mean p D s t) ≤ θ ∧
      ∀ J, G.UnitFlow D.root J → θ ≤ G.energy J := by
  have ht := hs.trans hst.le
  dsimp only
  rw [r.mean_eq s ht,(r.middle s ht).2]
  apply Network.segment
  · exact fun _ ha ↦ (from_window ha).2.1
  · exact fun _ _ ↦ ENNReal.toReal_nonneg
  · intro A _
    rw [← r.mean_eq s ht]
    exact r.flux_le s ht A

end BRW.Merged.Star
