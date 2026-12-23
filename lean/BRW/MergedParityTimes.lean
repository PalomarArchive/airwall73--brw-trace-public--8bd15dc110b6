module

public import BRW.MergedScheduleHeat

@[expose] public section

/-! Lower bound on the number of times of either parity in [a, 2a]. -/

noncomputable section
open LatticeProb Finset
open scoped Classical

namespace BRW.Merged.Heat

theorem admissible {a : ℝ} (ha : 4 ≤ a) (p : ZMod 2) :
    ∃ I : Finset ℕ, a/4 ≤ I.card ∧
      ∀ n ∈ I, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*a ∧ p = (n : ZMod 2) := by
  let b := (p - (⌈a⌉₊ : ZMod 2)).val
  let f (i : ℕ) := ⌈a⌉₊ + b + 2*i
  have hf : Function.Injective f := by
    intro i j h
    unfold f at h
    omega
  refine ⟨(range ⌈a/4⌉₊).image f,?_,fun n hn ↦ ?_⟩
  · rw [card_image_of_injective _ hf,card_range]
    exact Nat.le_ceil _
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have hb : (b:ℝ) ≤ 1 := by
      exact_mod_cast (show b ≤ 1 from Nat.le_of_lt_succ (ZMod.val_lt _))
    have hi' := Nat.lt_ceil.mp (mem_range.mp hi)
    simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    refine ⟨?_,?_,?_⟩
    · linarith [Nat.le_ceil a,show (0:ℝ) ≤ b by positivity,show (0:ℝ) ≤ i by positivity]
    · linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ a)]
    · rw [show (2 : ZMod 2) = 0 by decide,zero_mul,add_zero]
      simp only [b,ZMod.natCast_zmod_val]
      abel

end BRW.Merged.Heat
