module

public import BRW.SimplifiedContacts
import all BRW.SimplifiedContacts
import all BRW.ProofContactsGrowLinearly

@[expose] public section

/-! The cutoff in §8.2 changes a block only if one of its first
2N bushes has a particle above height L. -/

noncomputable section
open Finset MeasureTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Merged.Contact
open Simplified
open BRW.Simplified (truncated)
open private eq_truncated_of_no_tall measurable_truncated from BRW.SimplifiedContacts
open BRW (tallRootSide)
open private tallRootSide_mass_le from BRW.ProofContactsGrowLinearly
variable {d : ℕ}

def below (n L : ℕ) (ω : SpatialSample d) := truncated n L ω

theorem measurable_below (n L : ℕ) : Measurable (below (d := d) n L) :=
  measurable_truncated n L

def changed (d N L : ℕ) : Set (SpatialSample d) :=
  {ω | ∃ j : Fin N, blockContactCount (N+j.val) ω ≠ below (N+j.val) L ω}

theorem changed_subset (N L : ℕ) :
    changed d N L ⊆ tallRootSide (2*N-1) L := by
  rintro ω ⟨j,hj⟩
  by_contra h
  exact hj (eq_truncated_of_no_tall (by have := j.isLt; omega) ω h)

variable [NeZero d]

theorem cutoff (p : CriticalOffspring) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ N L : ℕ, 1 ≤ N → 1 ≤ L →
      spatialLaw p d (changed d N L) ≤ C * N / L := by
  obtain ⟨H,hH,h⟩ := athreyaNeyHeightTail_proved p
  refine ⟨2 * p.variance * H,ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by simp) p.variance_lt_top) hH,fun N L hN hL ↦ ?_⟩
  refine ((measure_mono (changed_subset N L)).trans
    (tallRootSide_mass_le p d (2*N-1) L)).trans ?_
  rw [show 2*N-1+1 = 2*N by omega]
  refine (mul_le_mul_right (mul_le_mul_right (h L hL) _) _).trans_eq ?_
  simp only [Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv]
  ac_rfl

end BRW.Merged.Contact
