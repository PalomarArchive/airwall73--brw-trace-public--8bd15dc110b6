module

public import BRW.MergedWalkTime

@[expose] public section

/-! The joined path goes to infinity. Its true signed bond counts
are the sums of the block currents, including blocks of length zero. -/

noncomputable section
open Filter LatticeProb Finset
open scoped Classical
namespace BRW.Merged.Route.Blocks
variable (b : Blocks)

theorem within (k : ℕ) : ∃ n j, j < b.len n ∧ b.time n + j = k := by
  obtain ⟨n,h₁,h₂⟩ := b.cover k
  rw [b.next] at h₂
  exact ⟨n,k-b.time n,by omega,by omega⟩

theorem takes_step (k : ℕ) : ∃ n, Uses (b.field n) (b.path k) (b.path (k+1)) := by
  obtain ⟨n,j,hj,rfl⟩ := b.within k
  rw [b.path_eq hj.le, Nat.add_assoc,b.path_eq hj]
  exact ⟨n,b.uses n j hj⟩

theorem goes_to_infinity (h : ∀ n, b.len n ≤ 6) :
    Tendsto (fun n ↦ dist (0 : Site 5) (b.path n)) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  obtain ⟨N,hN⟩ := eventually_atTop.1 (b.escapes.eventually (eventually_ge_atTop (R+6)))
  filter_upwards [eventually_ge_atTop (b.time N)] with k hk
  obtain ⟨n,j,hj,rfl⟩ := b.within k
  have hn : N ≤ n := by
    by_contra! he
    have hm := b.mono (show n+1 ≤ N from he)
    rw [b.next] at hm
    omega
  rw [b.path_eq hj.le]
  have hb : (j : ℝ) ≤ 6 := by exact_mod_cast hj.le.trans (h n)
  have hv : R+6 ≤ dist (0 : Site 5) (b.vertex n) := hN n hn
  linarith [b.piece_dist n j hj.le,dist_triangle (0 : Site 5) (b.piece n j) (b.vertex n),dist_comm (b.piece n j) (b.vertex n)]

theorem segment_cross (n : ℕ) (z : Site 5) (i : Fin 5) :
    (∑ k ∈ range (b.len n), cross (b.path (b.time n+k)) (b.path (b.time n+k+1)) z i) =
      b.field n z i := by
  rw [← b.counts]
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  rw [b.path_eq h.le,Nat.add_assoc,b.path_eq h]

theorem count_to (n : ℕ) (z : Site 5) (i : Fin 5) :
    (∑ k ∈ range (b.time n), cross (b.path k) (b.path (k+1)) z i) =
      ∑ k ∈ range n, b.field k z i := by
  induction n with
  | zero => simp [time]
  | succ n ih => rw [b.next,sum_range_add,ih,b.segment_cross,sum_range_succ]

theorem summable_cross (h : ∀ n, b.len n ≤ 6) (z : Site 5) (i : Fin 5) :
    Summable (fun k ↦ cross (b.path k) (b.path (k+1)) z i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((b.goes_to_infinity h).eventually (eventually_gt_atTop
      (max (dist (0 : Site 5) z) (dist (0 : Site 5) (z+unit i)))))
  apply summable_of_finite_support
  apply (range N).finite_toSet.subset
  intro k hk
  apply mem_range.mpr
  by_contra! hle
  have ⟨h₁,h₂⟩ := max_lt_iff.mp (hN k hle)
  have hn : b.path k ≠ z := fun he ↦ h₁.ne (congrArg (dist (0 : Site 5)) he.symm)
  have hm : b.path k ≠ z+unit i := fun he ↦ h₂.ne (congrArg (dist (0 : Site 5)) he.symm)
  exact hk (by simp [cross,hn,hm])

theorem total_cross (h : ∀ n, b.len n ≤ 6) (z : Site 5) (i : Fin 5)
    (hs : Summable fun n ↦ b.field n z i) :
    (∑' k, cross (b.path k) (b.path (k+1)) z i) = ∑' n, b.field n z i := by
  have ht := ((b.summable_cross h z i).hasSum.tendsto_sum_nat).comp b.time_tendsto
  simp only [Function.comp_def,b.count_to] at ht
  exact tendsto_nhds_unique ht hs.hasSum.tendsto_sum_nat

end BRW.Merged.Route.Blocks
