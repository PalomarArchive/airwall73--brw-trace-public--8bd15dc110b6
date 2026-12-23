module

public import BRW.MergedSteps
import all BRW.ObservedGeometryFive

@[expose] public section

/-! Concatenate a sequence of blocks using their cumulative lengths.
Empty blocks consume no time. At coincident endpoints the vertex is
independent of the block used to read it. -/

noncomputable section
open Filter LatticeProb Finset
open scoped Classical
namespace BRW.Merged.Route
open private dist_le_one_of_lattice_adj from BRW.ObservedGeometryFive

theorem Uses.dist_le {a b : Site 5} {J : Field} (h : Uses J a b) : dist a b ≤ 1 := by
  obtain ⟨z,i,_,he⟩ := h
  apply dist_le_one_of_lattice_adj
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨i,Or.inl rfl⟩
  · exact ⟨i,Or.inr rfl⟩

structure Blocks where
  vertex : ℕ → Site 5
  len : ℕ → ℕ
  field : ℕ → Field
  piece : ℕ → ℕ → Site 5
  start : ∀ n, piece n 0 = vertex n
  finish : ∀ n, piece n (len n) = vertex (n+1)
  uses : ∀ n k, k < len n → Uses (field n) (piece n k) (piece n (k+1))
  counts : ∀ n z i, (∑ k ∈ range (len n), cross (piece n k) (piece n (k+1)) z i) = field n z i
  origin : vertex 0 = 0
  escapes : Tendsto (fun n ↦ dist (0 : Site 5) (vertex n)) atTop atTop

namespace Blocks
variable (b : Blocks)

def time (n : ℕ) := ∑ k ∈ range n, b.len k

theorem next (n : ℕ) : b.time (n+1) = b.time n + b.len n := sum_range_succ _ n

theorem mono : Monotone b.time :=
  monotone_nat_of_le_succ fun n ↦ by rw [b.next]; omega

theorem piece_dist (n k : ℕ) (hk : k ≤ b.len n) :
    dist (b.vertex n) (b.piece n k) ≤ (k : ℝ) := by
  induction k with
  | zero => simp [b.start]
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (dist_triangle _ (b.piece n k) _).trans
      (add_le_add (ih (by omega)) (b.uses n k hk).dist_le)

theorem radial (n : ℕ) : dist (0 : Site 5) (b.vertex n) ≤ (b.time n : ℝ) := by
  induction n with
  | zero => simp [b.origin]
  | succ n ih =>
    rw [b.next,Nat.cast_add]
    have h := b.piece_dist n (b.len n) le_rfl
    rw [b.finish] at h
    exact (dist_triangle _ (b.vertex n) _).trans (add_le_add ih h)

theorem time_tendsto : Tendsto b.time atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [b.escapes.eventually (eventually_ge_atTop (m : ℝ))] with n hn
  exact_mod_cast le_trans hn (b.radial n)

theorem cover (k : ℕ) : ∃ n, b.time n ≤ k ∧ k < b.time (n+1) := by
  have ht : ∃ n, k < b.time n := (b.time_tendsto.eventually (eventually_gt_atTop k)).exists
  have hm := Nat.find_spec ht
  have hz : Nat.find ht ≠ 0 := by
    intro he
    change k < b.time (Nat.find ht) at hm
    rw [he] at hm
    simp [time] at hm
  refine ⟨Nat.find ht - 1,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min ht (by omega))
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ht)]

theorem same {n m : ℕ} (hnm : n ≤ m) (h : b.time n = b.time m) :
    b.vertex n = b.vertex m := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have he := b.mono hnm
    rw [b.next] at h
    have hz : b.len m = 0 := by omega
    rw [ih (by omega),← b.finish,hz,b.start]

theorem consistent {n m k j : ℕ} (h : b.time n + k = b.time m + j)
    (hk : k ≤ b.len n) (hj : j ≤ b.len m) :
    b.piece n k = b.piece m j := by
  wlog hn : n ≤ m generalizing n m k j
  · exact (this h.symm hj hk (le_of_not_ge hn)).symm
  rcases hn.eq_or_lt with rfl|hl
  · rw [Nat.add_left_cancel h]
  have hp := b.mono (show n+1 ≤ m from hl)
  rw [b.next] at hp
  rw [show k = b.len n by omega,show j = 0 by omega,b.finish,b.start]
  exact b.same hl (by rw [b.next]; omega)

def index (k : ℕ) := (b.cover k).choose

def path (k : ℕ) := b.piece (b.index k) (k - b.time (b.index k))

theorem path_eq {n k : ℕ} (hk : k ≤ b.len n) :
    b.path (b.time n + k) = b.piece n k := by
  have hh : b.time (b.index (b.time n + k)) ≤ b.time n + k ∧
      b.time n + k < b.time (b.index (b.time n + k) + 1) :=
    (b.cover (b.time n + k)).choose_spec
  rw [b.next] at hh
  exact b.consistent (Nat.add_sub_of_le hh.1) (by omega) hk

theorem arrival (n : ℕ) : b.path (b.time n) = b.vertex n := by
  simpa [b.start] using b.path_eq (Nat.zero_le (b.len n))

end Blocks
end BRW.Merged.Route
