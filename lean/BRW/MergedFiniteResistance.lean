module

public import BRW.MergedTreePath

@[expose] public section

/-! Weighted spanning-tree paths and Kirchhoff's separating-forest
formula, obtained by counting marked paths and pairing currents. -/

noncomputable section
open Finset
open scoped Classical ENNReal

namespace BRW.Merged.Network
open Simplified.Segment
variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) (o z : V)

def Between (K : E → ℝ) := ∀ B, G.flux B K = flag B o - flag B z

def finiteResistance : ℝ≥0∞ := ⨅ K, ⨅ _ : G.Between o z K, G.energy K

def meanTreePath (e : E) : ℝ :=
  (∑ T ∈ G.trees, G.mass T * G.pathFlow T o z e) / G.treeTotal

def forestRatio := (∑ F ∈ G.forests o z, G.mass F) / G.treeTotal

theorem mean_between (hc : G.Connected) : G.Between o z (G.meanTreePath o z) := by
  intro B
  rw [G.flux_all]
  simp only [meanTreePath,div_mul_eq_mul_div,sum_mul,mul_assoc,← sum_div]
  rw [sum_comm]
  simp_rw [← mul_sum,← G.flux_all]
  rw [sum_congr rfl (fun T ht ↦ congrArg (G.mass T * ·) ((mem_trees.mp ht).path_flux o z B)),
    ← sum_mul,div_eq_iff (treeTotal_pos hc).ne',mul_comm]
  rfl

theorem mean_forest (e : E) :
    G.meanTreePath o z e =
      (∑ F ∈ G.forests o z, G.c e * G.mass F * cutSign G.ends (G.side F o) e) /
        G.treeTotal := by
  unfold meanTreePath
  simp_rw [pathFlow,mul_ite,mul_zero]
  rw [G.rejoin_sum o z e (fun F ↦ cutSign G.ends (G.side F o) e)]
  congr 1
  apply sum_congr rfl
  intro F _
  split
  · rfl
  · rename_i he
    rw [not_not.mp (mt (G.side_sign F o e).mp he),mul_zero]

/-- Pairing with any current from o to z gives the same forest ratio. -/
theorem tree_pairing (K : E → ℝ) (hK : G.Between o z K) :
    (∑ e, G.meanTreePath o z e * K e / G.c e) = G.forestRatio o z := by
  have he (e : E) : G.meanTreePath o z e * K e / G.c e =
      (∑ F ∈ G.forests o z, G.mass F * (K e * cutSign G.ends (G.side F o) e)) /
        G.treeTotal := by
    rw [G.mean_forest]
    simp only [div_mul_eq_mul_div,sum_mul,sum_div]
    refine sum_congr rfl fun F _ ↦ ?_
    rw [div_right_comm]
    congr 1
    have hp := (G.pos e).ne'
    field_simp
  rw [sum_congr rfl (fun e _ ↦ he e),← sum_div,sum_comm]
  unfold forestRatio
  congr 1
  apply sum_congr rfl
  intro F hf
  have hn := (mem_forests.mp hf).2.1
  rw [← mul_sum,← G.flux_all,hK]
  simp [flag,Same.refl,hn]

theorem mean_energy (hc : G.Connected) :
    G.energy (G.meanTreePath o z) = ENNReal.ofReal (G.forestRatio o z) := by
  rw [G.energy_eq _ univ (by simp),← G.tree_pairing o z _ (G.mean_between o z hc)]
  simp only [sq]

/-- For unit conductances the products disappear, giving the ratio
of the two unweighted counts from §1.3. -/
theorem kirchhoff (hc : G.Connected) :
    G.finiteResistance o z = ENNReal.ofReal (G.forestRatio o z) := by
  have hJ := G.mean_between o z hc
  apply le_antisymm
  · exact iInf_le_of_le (G.meanTreePath o z)
      (iInf_le_of_le hJ (G.mean_energy o z hc).le)
  apply le_iInf
  intro K
  apply le_iInf
  intro hK
  rw [G.energy_eq K univ (by simp)]
  apply ENNReal.ofReal_le_ofReal
  let J := G.meanTreePath o z
  have h₁ := G.tree_pairing o z J hJ
  have h₂ := G.tree_pairing o z K hK
  have h : (∑ e, (2 * (J e * K e / G.c e) - J e * J e / G.c e)) ≤
      ∑ e, K e ^ 2 / G.c e := by
    refine sum_le_sum fun e _ ↦ ?_
    rw [← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (J e - K e)]) (G.pos e).le
  rw [sum_sub_distrib,← mul_sum,h₁,h₂] at h
  linarith

theorem kirchhoff_count (hc : G.Connected) (hu : ∀ e, G.c e = 1) :
    G.finiteResistance o z = ENNReal.ofReal (((G.forests o z).card : ℝ) / G.trees.card) := by
  rw [G.kirchhoff o z hc]
  simp [forestRatio,treeTotal,mass,hu]

end BRW.Merged.Network
