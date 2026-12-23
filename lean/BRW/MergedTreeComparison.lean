module

public import BRW.MergedTreeTilt

@[expose] public section

/-! Dec23 §1.4. Joint edge inclusions decrease under expansion.
Induct on the specified finite set and use the single-edge estimate
and the two tilted inclusion probabilities at every t > 0. -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace BRW.Merged.Network
variable {V E W D : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype D]

private theorem joint_le {a b c x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcb : c ≤ b) (hb : 0 ≤ b) (hbz : b ≤ z)
    (hcomp : ∀ t : ℝ, 0 < t → (t * a + c) / (t + b) ≤ (t * x + y) / (t + z)) :
    c ≤ y := by
  have hm : c * z ≤ y * b := by
    let f (t : ℝ) := (t * a + c) * (t + z)
    let g (t : ℝ) := (t * x + y) * (t + b)
    have hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
      apply Continuous.continuousWithinAt
      unfold f
      fun_prop
    have hg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
      apply Continuous.continuousWithinAt
      unfold g
      fun_prop
    have hp : f ≤ᶠ[𝓝[>] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (hcomp t ht)
    simpa [f,g] using le_of_tendsto_of_tendsto hf hg hp
  rcases hz.eq_or_lt with hz|hz
  · exact hcb.trans (hbz.trans (hz.symm.le.trans hy))
  exact le_of_mul_le_mul_right (hm.trans (mul_le_mul_of_nonneg_left hbz hy)) hz

variable {G : Network V E} {H : Network W D} {v : V ↪ W} {i : E ↪ D}

omit [Fintype V] in
theorem inclusion_nonneg (hc : G.Connected) (S : Finset E) :
    0 ≤ G.inclusion S := div_nonneg (G.forcedMass_nonneg S) (treeTotal_pos hc).le

theorem Expansion.inclusion (h : Expansion G H v i) (hc : G.Connected) (hd : H.Connected)
    (S : Finset E) : H.inclusion (S.map i) ≤ G.inclusion S := by
  induction S using Finset.induction_on generalizing G H with
  | empty =>
    simp [inclusion,forcedMass_empty,(treeTotal_pos hc).ne',(treeTotal_pos hd).ne']
  | @insert e S _ ih =>
    rw [map_insert]
    refine joint_le (a := H.inclusion (S.map i)) (x := G.inclusion S)
      (inclusion_nonneg hc _) (inclusion_nonneg hc {e})
      (H.inclusion_mono hd
        (S := {i e}) (by simp)) (inclusion_nonneg hd _) (h.edge hc hd e) ?_
    intro t ht
    have hh := ih (h.tilt e t ht) (G.tilt_connected hc e t ht) (H.tilt_connected hd (i e) t ht)
    rwa [H.tilt_inclusion hd,G.tilt_inclusion hc] at hh

end BRW.Merged.Network
