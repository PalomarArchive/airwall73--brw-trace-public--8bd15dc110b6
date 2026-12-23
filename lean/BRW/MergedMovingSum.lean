module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-! A moving error with vanishing total mass is harmless in
dominated convergence for series. -/

noncomputable section
open Filter
open scoped Topology

namespace BRW.Merged.Capacity

theorem moving_sum {X I : Type*} {l : Filter X} {a : X → I → ℝ}
    {b : I → ℝ} {c : X → I → ℝ}
    (ha : ∀ x i, 0 ≤ a x i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ x i, 0 ≤ c x i)
    (hab : ∀ x i, a x i ≤ b i + c x i) (hs : Summable b)
    (ht : ∀ x, Summable (c x)) (h₁ : ∀ i, Tendsto (fun x ↦ a x i) l (𝓝 0))
    (h₂ : Tendsto (fun x ↦ ∑' i, c x i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑' i, a x i) l (𝓝 0) := by
  let f (x : X) (i : I) := min (a x i) (b i)
  have hn (x : X) (i : I) : 0 ≤ f x i := le_min (ha x i) (hb i)
  have hu (x : X) (i : I) : f x i ≤ b i := min_le_right ..
  have hf (x : X) : Summable (f x) := Summable.of_nonneg_of_le (hn x) (hu x) hs
  have hlim : Tendsto (fun x ↦ ∑' i, f x i) l (𝓝 0) := by
    suffices Tendsto (fun x ↦ ∑' i, f x i) l (𝓝 (∑' _i : I, (0:ℝ))) by simpa using this
    refine tendsto_tsum_of_dominated_convergence (g := fun _ ↦ 0) (f := f) hs (fun i ↦ ?_)
      (Eventually.of_forall fun x i ↦ ?_)
    · simpa only [min_eq_left (hb i)] using (h₁ i).min (tendsto_const_nhds (x := b i))
    · rw [Real.norm_eq_abs,abs_of_nonneg (hn x i)]
      exact hu x i
  have hsum (x : X) : Summable (a x) := Summable.of_nonneg_of_le (ha x) (hab x) (hs.add (ht x))
  refine squeeze_zero (fun x ↦ tsum_nonneg (ha x)) (g := fun x ↦ (∑' i, f x i) + ∑' i, c x i)
    (fun x ↦ ?_) (by simpa using hlim.add h₂)
  rw [← (hf x).tsum_add (ht x)]
  refine (hsum x).tsum_le_tsum (fun i ↦ ?_) ((hf x).add (ht x))
  dsimp only [f]
  rcases le_total (a x i) (b i) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (hc x i)
  · rw [min_eq_right h]
    exact hab x i

end BRW.Merged.Capacity
