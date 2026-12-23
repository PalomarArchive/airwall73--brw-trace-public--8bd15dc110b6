module

public import LatticeProb.Network.Flow
public import LatticeProb.Network.NashWilliams

public section

/-! Regression check of energy normalization on one edge of unit conductance. -/

open LatticeProb.Network

#check LatticeProb.Network.rayleigh_monotone
#check LatticeProb.Network.effRes_le_flowEnergy
#check LatticeProb.Network.nashWilliams_le_effRes

namespace Test

abbrev edge : SimpleGraph Bool := ⊤
private noncomputable def voltage (x : Bool) : ℝ := if x then 1 else 0

/-- The resistance from true to false across a single unit-conductance edge is at most one. -/
theorem unit_edge_resistance_le_one : effRes edge {true} true ≤ 1 := by
  classical
  have neighbors (x : Bool) : edge.neighborFinset x = {!x} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, edge, SimpleGraph.top_adj]
    cases x <;> cases y <;> decide
  have ctf : unitCond edge true false = 1 := by simp [unitCond, edge, SimpleGraph.top_adj]
  have cft : unitCond edge false true = 1 := by simp [unitCond, edge, SimpleGraph.top_adj]
  let θ := current edge (unitCond edge) voltage
  have h := effRes_le_flowEnergy (G := edge) SimpleGraph.connected_top {true}
    (o := true) (q := false) (by simp) (by simp) θ (isFlow_current isCond_unitCond voltage)
    (by
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      norm_num [divergence, neighbors, θ, current, ctf, voltage])
  have hE : flowEnergyOn edge (unitCond edge) (nbhd edge {true}) θ = 2 := by
    norm_num [flowEnergyOn, nbhd, neighbors, θ, current, voltage, ctf, cft, Finset.sum_insert]
  rw [hE] at h
  linarith

end Test
