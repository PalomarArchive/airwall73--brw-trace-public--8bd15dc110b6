module

public import BRW.MergedStarEvents

@[expose] public section

/-! The genuine signed sum along a spine, reindexed without multiplicity
by the possible observed sides. One event works for every choice of the
two real radii. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified.Segment

variable [ambientStar : StarDimension]

def value (D : Observations starDim) (s t : ℝ) (U : Set (NamedEdge starDim))
    (g : Set Name → ℝ) (x : Sample) :=
  ∑' n, if kept D s t (sideAt x n) ∧ edgeAt x n ∈ U then g (sideAt x n) else 0

variable {D : Observations starDim} {x : Sample} {s t : ℝ}

theorem Spine.finite_value (h : Spine D x) (hl : Local D) (ht : 0 ≤ t)
    (U : Set (NamedEdge starDim)) (g : Set Name → ℝ) :
    value D s t U g x = ∑ n ∈ range (box hl t).card,
      if kept D s t (sideAt x n) ∧ edgeAt x n ∈ U then g (sideAt x n) else 0 :=
  tsum_eq_sum fun _ hn ↦ ite_eq_right fun hk ↦ hn (mem_range.mpr (h.level_lt hl ht hk.1.2))

theorem Spine.reindex (h : Spine D x) (hl : Local D) (ht : 0 ≤ t)
    (U : Set (NamedEdge starDim)) (g : Set Name → ℝ) :
    value D s t U g x =
      ∑ A ∈ window hl s t, (event A U).indicator (fun _ ↦ g A) x := by
  let S := window hl s t
  let q (n : ℕ) (A : Finset Name) :=
    if sideAt x n = (A : Set Name) ∧ edgeAt x n ∈ U then g A else 0
  have row (n : ℕ) :
      (if kept D s t (sideAt x n) ∧ edgeAt x n ∈ U then g (sideAt x n) else 0) =
      ∑ A ∈ S, q n A := by
    by_cases hk : kept D s t (sideAt x n) ∧ edgeAt x n ∈ U
    · obtain ⟨A,ha,he⟩ := (in_window_iff hl ht (h.root n) (h.stars n)).mpr hk.1
      rw [ite_eq_left hk,sum_eq_single_of_mem A ha]
      · rw [he]
        exact (ite_eq_left ⟨he,hk.2⟩).symm
      · intro B _ hb
        exact ite_eq_right fun hm ↦ hb (coe_injective (hm.1.symm.trans he))
    · rw [ite_eq_right hk]
      symm
      apply sum_eq_zero
      intro A ha
      exact ite_eq_right fun hm ↦ hk ⟨(in_window_iff hl ht (h.root n) (h.stars n)).mp
        ⟨A,ha,hm.1⟩,hm.2⟩
  rw [h.finite_value hl ht, sum_congr rfl (fun n _ ↦ row n),sum_comm]
  apply sum_congr rfl
  intro A ha
  by_cases he : x ∈ event A U
  · rw [Set.indicator_of_mem he]
    obtain ⟨n,hn⟩ := he
    have hk := (in_window_iff hl ht (h.root n) (h.stars n)).mp ⟨A,ha,hn.1⟩
    rw [sum_eq_single_of_mem n (mem_range.mpr (h.level_lt hl ht hk.2))]
    · exact ite_eq_left hn
    · intro m _ hm
      exact ite_eq_right fun hh ↦ hm (h.nested.injective (hh.1.trans hn.1.symm))
  · rw [Set.indicator_of_notMem he]
    exact sum_eq_zero fun n _ ↦ ite_eq_right fun hn ↦ he ⟨n,hn⟩

variable {p : CriticalOffspring} (r : Regular p D)
include r

theorem Regular.expected (s : ℝ) (ht : 0 ≤ t) (U : Set (NamedEdge starDim))
    (hm : ∀ A, MeasurableSet (eventMark A U)) (g : Set Name → ℝ) :
    Integrable (value D s t U g) (posterior p D) ∧
    (∫ x, value D s t U g x ∂posterior p D) =
      ∑ A ∈ window r.loc s t, (posterior p D).real (event A U) * g A := by
  let f (A : Finset Name) := (event A U).indicator (fun _ ↦ g A)
  have h (A : Finset Name) : Integrable (f A) (posterior p D) :=
    (integrable_const _).indicator (measurable_event (hm A))
  have he : value D s t U g =ᵐ[posterior p D]
      (fun x ↦ ∑ A ∈ window r.loc s t, f A x) :=
    r.path.mono fun _ hx ↦ hx.reindex r.loc ht U g
  refine ⟨(integrable_finsetSum _ (fun A _ ↦ h A)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun A _ ↦ h A)]
  apply sum_congr rfl
  intro A _
  unfold f
  rw [integral_indicator (measurable_event (hm A)),setIntegral_const,
    smul_eq_mul]

end BRW.Merged.Star
