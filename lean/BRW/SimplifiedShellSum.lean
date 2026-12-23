module

public import BRW.SimplifiedResistance
public import BRW.SimplifiedSpineMoments

@[expose] public section

/-! The last implication of §5. Given the stated dyadic shell estimate for
the actual displaced conditional flow, sum it, include the central bonds,
and apply the simple-trace resistance comparison. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Simplified

/-- Initial endpoints of positive-coordinate bonds in the half-open shell of §5.3. -/
def shellSites (R : ℝ) : Finset (Site 5) :=
  (latticeCube 0 (2*R)).filter (fun x ↦ R ≤ dist x 0 ∧ dist x 0 < 2*R)

/-- Positive-bond energy over a specified finite set of initial endpoints. -/
def energyAt (Q : Finset (Site 5)) (K : Site 5 → Fin 5 → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ x ∈ Q, ENNReal.ofReal ((K x i)^2)

/-- The central cube and the dyadic shells starting at radius two cover the lattice. -/
theorem core_or_shell (x : Site 5) :
    x ∈ latticeCube 0 2 ∨ ∃ k : ℕ, x ∈ shellSites ((2:ℝ)^(k+1)) := by
  by_cases h : dist x 0 ≤ 2
  · exact Or.inl ((mem_latticeCube_iff_dist_le _ _ (by norm_num)).mpr (by rwa [dist_comm]))
  · obtain ⟨n,hl,hu⟩ := exists_nat_pow_near (by linarith : 1 ≤ dist x 0) (by norm_num : 1 < (2:ℝ))
    cases n with
    | zero => simp only [Nat.zero_add, pow_one] at hu; exact (h hu.le).elim
    | succ k =>
      rw [pow_succ _ (k+1),mul_comm] at hu
      refine Or.inr ⟨k, mem_filter.mpr ⟨(mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr ?_,hl,hu⟩⟩
      exact (dist_comm 0 x) ▸ hu.le

/-- A deterministic cover comparison for any nonnegative mass on lattice sites. -/
theorem sum_le_core_add_shells (f : Site 5 → ℝ≥0∞) :
    (∑' x, f x) ≤ (∑ x ∈ latticeCube 0 2, f x) + ∑' k : ℕ, ∑ x ∈ shellSites ((2:ℝ)^(k+1)), f x := by
  let Q := latticeCube (0 : Site 5) 2
  let S (k : ℕ) := shellSites ((2:ℝ)^(k+1))
  have hsite (x : Site 5) : f x ≤ (Q : Set (Site 5)).indicator f x +
      ∑' k, (S k : Set (Site 5)).indicator f x := by
    obtain h | ⟨k,hk⟩ := core_or_shell x
    · rw [Set.indicator_of_mem (show x ∈ (Q : Set (Site 5)) from h)]
      exact le_add_of_nonneg_right zero_le
    · apply le_add_of_nonneg_of_le zero_le
      exact (Set.indicator_of_mem (show x ∈ (S k : Set (Site 5)) from hk) f).symm.le.trans
        (ENNReal.le_tsum (f := fun j ↦ (S j : Set (Site 5)).indicator f x) k)
  refine (ENNReal.tsum_le_tsum hsite).trans_eq ?_
  rw [ENNReal.tsum_add,ENNReal.tsum_comm (f := fun (x : Site 5) k ↦ (S k : Set (Site 5)).indicator f x)]
  simp only [← sum_eq_tsum_indicator, Q,S]

/-- The weights R^(-1/4) log(R)^2 are summable over dyadic radii. -/
theorem dyadic_shell_summable (C : ℝ) :
    Summable (fun n : ℕ ↦ C * (((2:ℝ)^n)^(-(1:ℝ)/4)) * (Real.log ((2:ℝ)^n))^2) := by
  let a := (2:ℝ)^(-(1:ℝ)/4)
  have ha : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < a by dsimp [a]; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  apply ((summable_pow_mul_geometric_of_norm_lt_one 2 ha).mul_left (C*(Real.log 2)^2)).congr
  intro n
  have he : ((2:ℝ)^n)^(-(1:ℝ)/4) = a^n := by
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num)]
  rw [he, Real.log_pow]
  ring

/-- Summing the claimed shell estimate for the conditional flow gives its
finite mean energy. The finite-core second moments are unconditional. -/
theorem mean_energy_of_shell (p : CriticalOffspring) (C : ℝ)
    (hs : ∀ {k : ℕ}, 1 ≤ k → let R := (2:ℝ)^k
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C * R^(-(1:ℝ)/4) * (Real.log R)^2)) :
    (∫⁻ t, latticeFlowEnergy (conditionalSpineFlow p t) ∂shiftExperiment p) < ⊤ := by
  let μ := shiftExperiment p
  let K := conditionalSpineFlow p
  let Q := latticeCube (0 : Site 5) 2
  let S (n : ℕ) := shellSites ((2:ℝ)^(n+1))
  have hm (T : Finset (Site 5)) : Measurable (fun t ↦ energyAt T (K t)) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun x _ ↦
      ENNReal.measurable_ofReal.comp (((stronglyMeasurable_condExp.mono measurable_shiftObservation.comap_le).measurable).pow_const 2)
  have hdom (t) : latticeFlowEnergy (K t) ≤ energyAt Q (K t) + ∑' n, energyAt (S n) (K t) := by
    calc
      _ ≤ ∑ i : Fin 5, ((∑ x ∈ Q, ENNReal.ofReal ((K t x i)^2)) +
          ∑' n : ℕ, ∑ x ∈ S n, ENNReal.ofReal ((K t x i)^2)) :=
        sum_le_sum fun i _ ↦ sum_le_core_add_shells _
      _ = _ := by rw [sum_add_distrib]; simp only [energyAt,Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  refine (lintegral_mono hdom).trans_lt ?_
  rw [lintegral_add_left (hm Q), lintegral_tsum (f := fun n t ↦ energyAt (S n) (K t)) (fun n ↦ (hm (S n)).aemeasurable)]
  apply ENNReal.add_lt_top.mpr
  refine ⟨conditionalSpineFlow_core_energy p Q, (ENNReal.tsum_le_tsum (fun k ↦ hs (Nat.le_add_left 1 k))).trans_lt ?_⟩
  exact ((summable_nat_add_iff 1).mpr (dyadic_shell_summable C)).tsum_ofReal_lt_top

/-- The exact shell estimate in Proposition 5.3 implies both five-dimensional
conclusions for the original Kesten tree. -/
theorem resistance_and_transience_of_shell (p : CriticalOffspring) (C : ℝ)
    (hs : ∀ {k : ℕ}, 1 ≤ k → let R := (2:ℝ)^k
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C * R^(-(1:ℝ)/4) * (Real.log R)^2)) :
    (∫⁻ ω, traceResistance ω ∂spatialLaw p 5) < ⊤ ∧
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 :=
  resistance_and_transience_of_mean_energy p (mean_energy_of_shell p C hs)

end BRW.Simplified
