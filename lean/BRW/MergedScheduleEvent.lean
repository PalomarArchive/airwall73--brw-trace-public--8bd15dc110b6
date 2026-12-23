module

public import BRW.MergedTypicalSchedules
public import BRW.MergedScheduleParity

@[expose] public section

/-! The cost of correcting all parities is at most a factor d^d. -/

noncomputable section
open LatticeProb Finset
open scoped Classical

namespace BRW.Merged.Heat
variable {d n : ℕ} [NeZero d]

def corrected (x : Site d) (n : ℕ) :=
  (typical d n n).filter fun c ↦ ∀ i, ((x i).natAbs : ZMod 2) = (cnt c i : ZMod 2)

theorem corrected_card (x : Site d) {r : ℕ}
    (hp : (graphNorm x : ZMod 2) = ((r+d : ℕ) : ZMod 2)) :
    (typical d (r+d) r).card ≤ (corrected x (r+d)).card := by
  obtain ⟨e,he⟩ := parity_injection x hp
  have hs : (typical d (r+d) r).map e ⊆ corrected x (r+d) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i ↦ ?_⟩,fun i ↦ (he a i).2⟩
    exact ((mem_filter.mp ha).2 i).trans (Nat.cast_le.mpr (he a i).1)
  simpa only [card_map] using card_le_card hs

theorem corrected_probability :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : Site d, (graphNorm x : ZMod 2) = (n : ZMod 2) →
      1 / (2*(d:ℝ)^d) ≤ ((corrected x n).card : ℝ) / (d:ℝ)^n := by
  obtain ⟨N,hN⟩ := typical_half (d := d)
  refine ⟨N+d,fun n hn x hp ↦ ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ n)
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [le_div_iff₀ (by positivity),pow_add,show 1/(2*(d:ℝ)^d) * ((d:ℝ)^r*d^d) =
    (d:ℝ)^r/2 by field_simp]
  exact (hN r (by omega)).trans (Nat.cast_le.mpr (corrected_card x hp))

end BRW.Merged.Heat
