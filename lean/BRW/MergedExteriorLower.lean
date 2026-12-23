module

public import BRW.MergedExteriorCoefficient
public import BRW.MergedExteriorLowerTest

@[expose] public section

/-! Lower bound via the corrected, positive-part Green test. The
choices of comparison radius and constants precede the target set. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

theorem lower (hd : 5 ≤ d) (p : CriticalOffspring) :
    ∃ K c : ℝ, 2 ≤ K ∧ 0 < c ∧ ∀ r R : ℝ, 1 ≤ r → K*r ≤ R →
      ∀ Q : Finset (Site d), Q ⊆ latticeCube 0 r →
      ∀ z : Site d, 6*R ≤ dist z 0 → c*g z 0/R^2 * volume Q p R ≤ hit Q p z := by
  obtain ⟨K,c,hK,hc,h⟩ := coefficient (d := d) hd p
  obtain ⟨L,hL,hh⟩ := suppress (d := d) hd
  refine ⟨max K L,c,hK.trans (le_max_left ..),hc,fun r R hr hR Q hQ z hz ↦ ?_⟩
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left K L) (by linarith : 0 ≤ r)).trans hR
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right K L) (by linarith : 0 ≤ r)).trans hR
  obtain ⟨a,ha,hi,ho⟩ := hh r R hr h₂ z hz
  obtain ⟨b,hb,hdef,hc⟩ := h r R hr h₁ Q hQ z hz
  refine barrier_test hd Q p R _ z ha hb (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hf : 2*r < dist x 0 := by
      by_contra! hn
      unfold potential at hx
      linarith only [hx,hi x hn,mul_nonneg hb (correction_nonneg z x)]
    exact ⟨fun he ↦ by rw [he,dist_self] at hf; linarith,hdef x hf⟩
  · refine ⟨?_,(hc x hx).2⟩
    unfold potential
    linarith only [ho x hx,(hc x hx).1,g_pos hd z x]

end BRW.Merged.Capacity.Exterior
