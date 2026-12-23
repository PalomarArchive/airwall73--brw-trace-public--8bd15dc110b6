module

public import BRW.SimplifiedDimerMarkKernel

@[expose] public section

/-! Dec23 §8.3. An empty marked set has a uniform positive mass at any
table with at most k+1 ports. The bound does not depend on the location
or on which of the ports use the same physical bond. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal NNReal

namespace BRW.Merged
open Simplified.Dimer
variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d)

theorem weight_factorial {a : Site d} (P : ℕ → Port a) (I : Finset ℕ) :
    weight p P I ≤ ((I.card-1).factorial : ℝ≥0∞) := by
  rw [weight]
  split
  · exact rootedWeight_le_factorial p P (min'_mem _ _)
  · exact_mod_cast Nat.factorial_pos (I.card-1)

theorem empty_coefficient {a : Site d} (P : ℕ → Port a) :
    (portCoefficient p P ∅ : ℝ≥0∞) = 1 := by
  have h := (portCoefficient_spec p P ∅).2
  simpa [weight,markMass] using h.symm

theorem empty_term_le {a : Site d} (P : ℕ → Port a) (I : Finset ℕ) :
    (epsilon p d : ℝ≥0∞)^I.card ≤ weight p P I := by
  rw [(portCoefficient_spec p P I).2]
  have h : (∅ : Finset ℕ) ∈ I.powerset := mem_powerset.mpr (empty_subset _)
  simpa only [markMass,empty_coefficient,one_mul,card_empty,Nat.sub_zero] using
    (single_le_sum (f := markMass (epsilon p d) (portCoefficient p P) I)
      (fun _ _ ↦ zero_le) h)

theorem eps_pos : 0 < (epsilon p d : ℝ≥0∞) :=
  ENNReal.coe_pos.mpr (coefficients (d := d) p).choose_spec.1

include hd in
theorem eps_le_one : (epsilon p d : ℝ≥0∞) ≤ 1 := by
  let P := fun _ : ℕ ↦ defaultPort hd (0 : Site d)
  simpa using (empty_term_le p P {0}).trans (weight_factorial p P {0})

def emptyMass (T : Table d) := tableMarkMeasure p hd T {∅}

theorem emptyMass_exact (T : Table d) : emptyMass p hd T =
    (epsilon p d : ℝ≥0∞)^T.2.1.card / weight p (tablePort hd T) T.2.1 := by
  rw [emptyMass,tableMarkMeasure_atom,dite_eq_left (empty_subset _)]
  simp only [tableMarkLaw,PMF.ofFintype_apply,markMass,empty_coefficient,
    card_empty,Nat.sub_zero,one_mul]

def successBound (p : CriticalOffspring) (d : ℕ) [NeZero d] (k : ℕ) :=
  (epsilon p d : ℝ≥0∞)^(k+1) / (k.factorial : ℝ≥0∞)

theorem successBound_pos (k : ℕ) : 0 < successBound p d k :=
  ENNReal.div_pos (ENNReal.pow_pos (eps_pos p) _).ne' (ENNReal.natCast_ne_top _)

include hd in
theorem successBound_le (k : ℕ) : successBound p d k ≤ 1 := by
  have hk : (1 : ℝ≥0∞) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [successBound,div_eq_mul_inv]
  exact mul_le_one₀ (pow_le_one₀ zero_le (eps_le_one p hd)) zero_le
    (ENNReal.inv_le_one.mpr hk)

theorem emptyMass_lower (T : Table d) (k : ℕ) (h : T.2.1.card ≤ k+1) :
    successBound p d k ≤ emptyMass p hd T := by
  rw [emptyMass_exact,successBound]
  exact ENNReal.div_le_div (pow_le_pow_of_le_one zero_le (eps_le_one p hd) h)
    ((weight_factorial p _ _).trans (by
      exact_mod_cast Nat.factorial_le (show T.2.1.card-1 ≤ k by omega)))

/-- A threshold in the same uniform-name space as the independent trials. -/
def successLevel (k : ℕ) : Name :=
  ⟨(successBound p d k).toReal,ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact successBound_le p hd k)⟩

theorem level_mass (k : ℕ) :
    ENNReal.ofReal (successLevel p hd k : ℝ) = successBound p d k :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (successBound_le p hd k))

theorem level_pos (k : ℕ) : 0 < (successLevel p hd k : ℝ) :=
  ENNReal.ofReal_pos.mp (by rw [level_mass]; exact successBound_pos p k)

end BRW.Merged
