module

public import BRW.MergedStarFull
public import BRW.MergedTerminalTips

@[expose] public section

/-! The edgewise bounded convergence step in Proposition 5.4. -/

noncomputable section
open LatticeProb MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace BRW.Merged.Star
open Cut Five Simplified

variable {D : Observations 5} {x : Sample} {p : CriticalOffspring}

theorem Spine.current_on (h : Spine D x) (s t : ℝ) (e : D.pairs)
    {n : ℕ} (he : edgeAt x n = e.val) :
    current D s t x e = if kept D s t (sideAt x n) then sign e.val (sideAt x n) else 0 := by
  unfold current value
  rw [tsum_eq_single n]
  · simp only [he, Set.mem_singleton_iff, and_true]
  · exact fun m hm ↦ ite_eq_right fun ha ↦ hm (h.edge_injective (ha.2.trans he.symm))

theorem current_none (s t : ℝ) (e : D.pairs) (he : ∀ n, edgeAt x n ≠ e.val) :
    current D s t x e = 0 := by
  unfold current value
  simp [he]

theorem Spine.current_bound (h : Spine D x) (s t : ℝ) (e : D.pairs) :
    ‖current D s t x e‖ ≤ 1 := by
  by_cases he : ∃ n, edgeAt x n = e.val
  · obtain ⟨n,hn⟩ := he
    rw [h.current_on s t e hn,Real.norm_eq_abs]
    unfold sign
    split_ifs <;> norm_num
  · rw [current_none s t e (not_exists.mp he),norm_zero]
    exact zero_le_one

theorem Spine.exterior (h : Spine D x) (ht : BothTips D) (e : D.pairs)
    {s : ℝ} (hs : s < maxRadius (Five.project e)) {n : ℕ} (he : edgeAt x n = e.val) :
    beyond D (sideAt x n) s := by
  obtain ⟨ha,hb,hu,hv⟩ := ht e.val e.property
  have hx : s < dist e.val.1.site 0 ∨ s < dist e.val.1.toward 0 := by
    have hp : Five.project e = s(e.val.1.site,e.val.1.toward) := rfl
    rcases Sym2.eq_iff.mp ((bondEnds_mk (Five.project e)).trans hp) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa only [maxRadius,h₁,h₂,lt_max_iff] using hs
    · simpa only [maxRadius,h₁,h₂,lt_max_iff,or_comm] using hs
  have hc := h.cross n
  rw [he] at hc
  right
  rcases hc.2 with h|h
  · exact ⟨_,ha,h.1,hx⟩
  · refine ⟨_,hb,h.1,?_⟩
    rw [← hu,← hv]
    exact hx.symm

theorem Spine.eventually_full (h : Spine D x) (ht : BothTips D)
    (hb : ∀ n, ∀ᶠ t : ℝ in atTop, ¬ beyond D (sideAt x n) t)
    (e : D.pairs) {s : ℝ} (hs : s < maxRadius (Five.project e)) :
    ∀ᶠ t : ℝ in atTop, current D s t x e = full D e.val x := by
  by_cases he : ∃ n, edgeAt x n = e.val
  · obtain ⟨n,hn⟩ := he
    filter_upwards [hb n] with t h₀
    rw [h.current_on s t e hn,ite_eq_left (show kept D s t (sideAt x n) from
      ⟨h.exterior ht e hs hn,h₀⟩),h.full_on hn]
  · have ha := not_exists.mp he
    filter_upwards with t
    rw [current_none s t e ha, full,uses_none D ha,uses_none D ha,sub_self]

theorem mean_tendsto (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, ∀ e : Candidate D, ∀ s : ℝ, s < maxRadius (Five.project e) →
    Tendsto (fun t ↦ mean p D s t e) atTop (𝓝 (Five.current (intensity p) D e)) := by
  filter_upwards [regular p, bounded_posterior p,both_tips_ae (represents p) (normalized p)]
    with D r hb ht e s hs
  rw [Five.current,← r.full_mean]
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun t x ↦ current D s t x e) (fun _ ↦ (1 : ℝ))
  · filter_upwards [eventually_ge_atTop 0] with t ht'
    exact (r.expected s ht' {e.val} (fun A ↦ measurable_single A e.val)
      (sign e.val)).1.aestronglyMeasurable
  · exact .of_forall fun t ↦ r.path.mono fun _ h ↦ h.current_bound s t e
  · exact integrable_const _
  · filter_upwards [r.path,hb] with x h hx
    exact tendsto_const_nhds.congr' ((h.eventually_full ht hx e hs).mono fun _ he ↦ he.symm)

end BRW.Merged.Star
