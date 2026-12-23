module

public import BRW.MainStatement
public import LatticeProb.Network.FirstReturn

@[expose] public section

/-! The finite-test-voltage criterion at the end of Theorem 4.11. On any
connected locally finite unit network, its conclusion is summability of the
diagonal heat kernel. The graph may be finite a priori. In that case the
constant test voltage has zero energy, so the hypothesis cannot hold. -/

noncomputable section

open LatticeProb
open LatticeProb.Network LatticeProb.Graph

namespace BRW

instance traceLocallyFinite {d : ℕ} (y : Site d) (ω : SpatialSample d) :
    (spatialTrace y ω).LocallyFinite := fun x =>
  Fintype.ofFinset (traceNeighbors y ω x) (fun z => mem_traceNeighbors_iff y ω x z)

theorem traceNeighborFinset_eq {d : ℕ} (y : Site d) (ω : SpatialSample d)
    (x : visitedSites y ω) :
    (spatialTrace y ω).neighborFinset x = traceNeighbors y ω x := by
  ext z
  exact ((spatialTrace y ω).mem_neighborFinset x z).trans (mem_traceNeighbors_iff y ω x z).symm

theorem traceConnected {d : ℕ} (y : Site d) (ω : SpatialSample d) :
    (spatialTrace y ω).Connected := by
  let : Nonempty (visitedSites y ω) := ⟨traceRoot y ω⟩
  exact ⟨fun x z => (traceRoot_reachable y ω x).symm.trans (traceRoot_reachable y ω z)⟩

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Half the ordered energy on a support and its neighbours counts each
unoriented edge with nonzero gradient once. -/
def RootEnergyLowerBound (o : V) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (C : Finset V) (f : V → ℝ),
    (∀ x, x ∉ C → f x = 0) → f o = 1 →
    ε ≤ energyOn G (unitCond G) (nbhd G C) f / 2

private def expandSet : ℕ → Finset V → Finset V
  | 0, S => S
  | n + 1, S => expandSet n (nbhd G S)

private theorem subset_expandSet (S : Finset V) (n : ℕ) : S ⊆ expandSet G n S := by
  induction n generalizing S with
  | zero => exact Finset.Subset.rfl
  | succ n ih => exact Finset.Subset.trans (subset_nbhd S) (ih (nbhd G S))

/-- A walk started in `S` cannot leave its `n`-fold neighbourhood during
the first `n` steps. Hence the killed and unrestricted kernels agree there. -/
private theorem killedHeat_eq_heat_on_expandSet (n : ℕ) {S C : Finset V}
    (hSC : expandSet G n S ⊆ C) {x : V} (hx : x ∈ S) (y : V) :
    ∀ k ≤ n, killedHeat G (C : Set V) k x y = heat G k x y := by
  classical
  induction n generalizing S x with
  | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      rw [killedHeat_zero, ite_eq_left (show x ∈ (C : Set V) from hSC hx)]
      rfl
  | succ n ih =>
      have hxC : x ∈ (C : Set V) := hSC (subset_expandSet G S (n + 1) hx)
      intro k hk
      cases k with
      | zero =>
          rw [killedHeat_zero, ite_eq_left hxC]
          rfl
      | succ k =>
          rw [killedHeat_succ, ite_eq_left hxC, heat_succ, Graph.walkOp]
          congr 1
          refine Finset.sum_congr rfl fun z hz => ?_
          exact ih (S := nbhd G S) hSC
            (mem_nbhd_of_adj hx ((G.mem_neighborFinset x z).mp hz)) k (by omega)

variable {G}

/-- The unit-root equilibrium voltage in a finite domain has physical
Dirichlet energy equal to the inverse of its effective resistance. -/
private theorem energy_equilibrium_div_two (hG : G.Connected) (C : Finset V)
    {o q : V} (ho : o ∈ C) (hq : q ∉ C) :
    energyOn G (unitCond G) (nbhd G C) (equilibrium G C o) / 2 = 1 / effRes G C o := by
  classical
  have hvan : ∀ x, x ∉ C → equilibrium G C o x = 0 :=
    fun _ hx => equilibrium_eq_zero hG C ho hq hx
  rw [energyOn_eq_neg_two_mul isCond_unitCond (nbhd G C) C _ hvan (subset_nbhd C)
    (fun x hx _ hxy => mem_nbhd_of_adj hx hxy), Finset.sum_eq_single o]
  · rw [equilibrium_self hG C ho hq, netLaplacian_unitCond, laplacian_equilibrium_source hG C ho hq]
    ring
  · intro x hx hxo
    rw [netLaplacian_unitCond, laplacian_equilibrium hG C ho hq hx hxo, mul_zero]
  · exact fun h => (h ho).elim

/-- The unit-network Dirichlet criterion needed for the transient branch.
Apply the lower bound to each killed equilibrium voltage. The resulting
uniform bound on killed Green functions bounds all finite heat sums. -/
theorem summable_heat_of_rootEnergyLowerBound (hG : G.Connected) {o : V}
    (h : RootEnergyLowerBound G o) : Summable (fun n => heat G n o o) := by
  classical
  obtain ⟨ε, hε, htest⟩ := h
  refine summable_of_sum_range_le (c := (G.degree o : ℝ) * (1 / ε))
    (fun n => heat_nonneg n o o) fun n => ?_
  let S : Finset V := {o}
  let C := expandSet G n S
  have hoS : o ∈ S := Finset.mem_singleton_self _
  have ho : o ∈ C := subset_expandSet G S n hoS
  obtain ⟨q, hq⟩ : ∃ q, q ∉ C := by
    by_contra! hall
    have hbad := htest C (fun _ => 1) (fun x hx => (hx (hall x)).elim) rfl
    simp [energyOn_eq_sum, not_le.mpr hε] at hbad
  have hR := effRes_pos hG C ho hq
  have hcap := htest C (equilibrium G C o) (fun _ hx => equilibrium_eq_zero hG C ho hq hx)
    (equilibrium_self hG C ho hq)
  rw [energy_equilibrium_div_two hG C ho hq] at hcap
  have hRle : effRes G C o ≤ 1 / ε := (le_div_iff₀ hε).mpr
    (by simpa [mul_comm] using (le_div_iff₀ hR).mp hcap)
  calc
    ∑ k ∈ Finset.range n, heat G k o o
        = ∑ k ∈ Finset.range n, killedHeat G (C : Set V) k o o := by
          refine Finset.sum_congr rfl fun k hk => ?_
          exact (killedHeat_eq_heat_on_expandSet G n (S := S) (C := C)
            Finset.Subset.rfl hoS o k (Finset.mem_range.mp hk).le).symm
    _ ≤ visitCount G C o :=
      Summable.sum_le_tsum _ (fun k _ => killedHeat_nonneg (C : Set V) k o o)
        (summable_killedHeat hG C hq o o)
    _ = (G.degree o : ℝ) * effRes G C o := visitCount_eq_degree_mul_effRes hG C ho hq
    _ ≤ _ := mul_le_mul_of_nonneg_left hRle (Nat.cast_nonneg _)

end BRW
