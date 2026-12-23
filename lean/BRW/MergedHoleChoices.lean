module

public import BRW.SimplifiedMain

@[expose] public section

/-! The exact count before replacing the displacement scale by 2R,
and the simultaneous bound for every smaller integer scale in §6.4. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Merged
open Simplified Five

/-- Directed choices count every undirected bond twice. -/
def choices (R : ℝ) (m : ℕ) : ℕ :=
  ∑ z ∈ shellSites R, ∑ j ∈ Ico 1 m, ∑ x ∈ latticeCube z (5*(j:ℝ)),
    ((lattice 5).neighborFinset x ∩ latticeCube z (5*(j:ℝ))).card

theorem choice_bound {R : ℝ} (hR : 1 ≤ R) (m : ℕ) :
    (choices R m : ℝ) ≤ 5^5 * 11^5 * 10 * R^5 * (m:ℝ)^6 := by
  have hp : 0 ≤ R := by linarith
  have hcent : ((shellSites R).card : ℝ) ≤ (5*R)^5 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      ((card_latticeCube_le (0 : Site 5) (r := 2*R) (by positivity)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) 5))
  have hj : ((Ico 1 m).card : ℝ) ≤ m := by
    exact_mod_cast (show (Ico 1 m).card ≤ m by rw [Nat.card_Ico]; omega)
  have hball (z : Site 5) (j : ℕ) (hk : j ∈ Ico 1 m) :
      ((latticeCube z (5*(j:ℝ))).card : ℝ) ≤ (11*m)^5 := by
    have he : (j:ℝ)+1 ≤ m := by exact_mod_cast (mem_Ico.mp hk).2
    exact (card_latticeCube_le z (by positivity)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 5)
  unfold choices
  push_cast
  calc
    _ ≤ ∑ _z ∈ shellSites R, ((m : ℝ) * ((11*m)^5 * 10)) := by
      refine sum_le_sum fun z _ ↦ ?_
      refine (sum_le_sum (g := fun _ ↦ (11*(m:ℝ))^5*10) (fun j hj' ↦ ?_)).trans ?_
      · refine (sum_le_sum (g := fun _ ↦ (10:ℝ)) (fun x _ ↦ ?_)).trans ?_
        · have hh := card_le_card (inter_subset_left (s₁ := (lattice 5).neighborFinset x)
            (s₂ := latticeCube z (5*(j:ℝ))))
          rw [SimpleGraph.card_neighborFinset_eq_degree,Graph.Zd.degree_eq] at hh
          exact_mod_cast hh
        · rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hball z j hj') (by norm_num)
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hj (by positivity)
    _ ≤ (5*R)^5 * ((m : ℝ) * ((11*m)^5 * 10)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcent (by positivity)
    _ = _ := by ring

theorem every_scale [shiftPower : ShiftExponent] (p : CriticalOffspring) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      ∃ E : Set (SpatialSample 5), MeasurableSet E ∧
        spatialLaw p 5 E ≤ ENNReal.ofReal (C * (R^30)⁻¹) ∧
        ∀ ω ∉ E, ∀ z ∈ shellSites R, ∀ j : ℕ, 1 ≤ j → (j:ℝ) < shellShiftScale R →
          ∀ x ∈ latticeCube z (5*(j:ℝ)), ∀ y ∈ latticeCube z (5*(j:ℝ)), (lattice 5).Adj x y →
            ¬ presentBond 0 ω x y →
              (∑ w ∈ latticeCube z (5*(j:ℝ)), particleLocalTime 0 ω w ^ 2) ≤
                ENNReal.ofReal ((125*A)^2 * (j:ℝ)^6 * (Real.log R)^2) := by
  obtain ⟨A,C,hA,hC,h⟩ := shellHole_probability p (missingBondTail p)
  refine ⟨A,C,hA,hC,fun R hr ↦ ⟨_,measurableSet_shellHoleEvent _ _,h R hr,?_⟩⟩
  intro ω he z hz j hj hs x hx y hy ha hm
  have hj' : j ∈ Icc 1 ⌊2*R⌋₊ :=
    mem_Icc.mpr ⟨hj,Nat.le_floor (hs.le.trans (shellShiftScale_bounds (by linarith : 1 ≤ R)).2.1)⟩
  have ht : ω ∉ holeEvent z x y (5*(j:ℝ)) (A*Real.log R) := fun hv ↦ he
    (Set.mem_iUnion₂.mpr ⟨z,hz,Set.mem_iUnion₂.mpr ⟨j,hj',Set.mem_iUnion₂.mpr
      ⟨x,hx,Set.mem_iUnion₂.mpr
        ⟨y,mem_inter.mpr ⟨((lattice 5).mem_neighborFinset x y).mpr ha,hy⟩,hv⟩⟩⟩⟩)
  exact (le_of_not_gt fun hn ↦ ht ⟨hm,hn⟩).trans_eq (congrArg ENNReal.ofReal (by ring))

end BRW.Merged
