module

public import BRW.SimplifiedRealRadius

@[expose] public section

/-! Dec23 §3.2. A translation of the endpoint annulus can change
membership only in two boundary layers of fixed thickness. -/

noncomputable section
open LatticeProb Finset Filter
open scoped Classical Topology

namespace BRW.Merged.Boundary
open Simplified Simplified.Local

variable {d : ℕ}

def layer (d n k : ℕ) :=
  latticeCube (0 : Site d) (↑(n+k) : ℝ) \ latticeCube 0 (↑(n-k) : ℝ)

theorem mem_layer {n k : ℕ} (hk : k ≤ n) (z : Site d) :
    z ∈ layer d n k ↔ (n:ℝ)-k < dist 0 z ∧ dist 0 z ≤ n+k := by
  rw [layer,Finset.mem_sdiff,mem_latticeCube_iff_dist_le _ _ (by positivity),
    mem_latticeCube_iff_dist_le _ _ (by positivity),not_le,Nat.cast_add,Nat.cast_sub hk,and_comm]

theorem layer_card (d : ℕ) {n k R : ℕ} (hk : k ≤ n) (hn : n ≤ 2*R)
    (hkR : k ≤ R) (hr : 1 ≤ R) :
    ((layer d n k).card : ℝ) ≤ (4*k*d)*(7*(R:ℝ))^(d-1) := by
  have hsub : latticeCube (0 : Site d) (↑(n-k) : ℝ) ⊆ latticeCube 0 (↑(n+k) : ℝ) :=
    cube_subset (by positivity) (by exact_mod_cast (show n-k ≤ n+k by omega))
  rw [layer,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),cube_card,cube_card]
  let a := 2*(↑(n+k) : ℝ)+1
  let b := 2*(↑(n-k) : ℝ)+1
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : a-b = 4*(k:ℝ) := by
    unfold a b
    rw [Nat.cast_add,Nat.cast_sub hk]
    ring
  have htop : a ≤ 7*(R:ℝ) := by
    unfold a
    exact_mod_cast (show 2*(n+k)+1 ≤ 7*R by omega)
  have hab : b ≤ a := by linarith [show 0 ≤ (k:ℝ) by positivity]
  have hx := abs_pow_sub_pow_le (a := a) (b := b) (n := d)
  rw [abs_of_nonneg ha,abs_of_nonneg hb,max_eq_left hab,he,abs_of_nonneg (show 0 ≤ 4*(k:ℝ) by positivity)] at hx
  refine (le_abs_self (a^d-b^d)).trans (hx.trans ?_)
  gcongr

def shifted (x : Site d) (R : ℕ) := (spineAnnulus d R).image (· - x)

def changed (x : Site d) (R : ℕ) :=
  (shifted x R \ spineAnnulus d R) ∪ (spineAnnulus d R \ shifted x R)

theorem mem_annulus (R : ℕ) (z : Site d) :
    z ∈ spineAnnulus d R ↔ (R:ℝ) < dist 0 z ∧ dist 0 z ≤ 2*R := by
  rw [spineAnnulus,Finset.mem_sdiff,mem_latticeCube_iff_dist_le _ _ (by positivity),
    mem_latticeCube_iff_dist_le _ _ (by positivity),not_le,and_comm]

theorem mem_shifted (R : ℕ) (x z : Site d) :
    z ∈ shifted x R ↔ z+x ∈ spineAnnulus d R := by
  rw [shifted,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  exact fun h ↦ ⟨z+x,h,add_sub_cancel_right _ _⟩

end BRW.Merged.Boundary
