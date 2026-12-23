module

public import BRW.RecurrenceWiredConstruction
public import Mathlib.Topology.Sequences

@[expose] public section

/-! Infinite-volume Thomson principle for the edge-labelled unit multigraph
of §5. Parallel edges are distinct summands. A loop label contributes no flow. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace BRW.RecurrenceRayData

variable {Ω : Type*} (D : RecurrenceRayData Ω)

/-- The value at edge label `e` is oriented from its tail to its head. -/
def currentDivergence (ω : Ω) (I : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ e ∈ D.boundary ω {x}, if D.tail ω e = x then I e else -I e

def IsUnitFlow (ω : Ω) (I : ℕ → ℝ) : Prop :=
  (∀ e, D.tail ω e = D.head ω e → I e = 0) ∧
    ∀ x, D.currentDivergence ω I x = if x = D.root ω then 1 else 0

def flowEnergy (I : ℕ → ℝ) : ℝ≥0∞ := ∑' e, ENNReal.ofReal (I e ^ 2)

/-- The manuscript's definition by an infimum over currents of unit divergence. -/
def thomsonResistance (ω : Ω) : ℝ≥0∞ :=
  ⨅ I : {I : ℕ → ℝ // D.IsUnitFlow ω I}, flowEnergy I.1

private def vertexContribution (ω : Ω) (I : ℕ → ℝ) (x e : ℕ) : ℝ :=
  (if D.tail ω e = x then I e else 0) - (if D.head ω e = x then I e else 0)

private theorem divergence_eq_sum (ω : Ω) (I : ℕ → ℝ) (x : ℕ) (E : Finset ℕ)
    (hE : D.boundary ω {x} ⊆ E) :
    D.currentDivergence ω I x = ∑ e ∈ E, D.vertexContribution ω I x e := by
  calc
    _ = ∑ e ∈ D.boundary ω {x}, D.vertexContribution ω I x e := by
      apply Finset.sum_congr rfl
      intro e he
      rcases (D.mem_boundary ..).mp he with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
        simp only [Finset.mem_singleton] at ht hh <;> simp [vertexContribution, ht, hh]
    _ = _ := Finset.sum_subset hE fun e _ he => by
      rw [D.mem_boundary] at he
      by_cases ht : D.tail ω e = x <;> by_cases hh : D.head ω e = x <;>
        simp_all [vertexContribution]

private theorem sum_gradient_current (ω : Ω) (B : Finset ℕ) (f I : ℕ → ℝ)
    (hf : ∀ x ∉ B, f x = 0) :
    (∑ e ∈ D.incidentEdges ω B, D.gradient ω f e * I e) =
      ∑ x ∈ B, f x * D.currentDivergence ω I x := by
  symm
  calc
    _ = ∑ x ∈ B, ∑ e ∈ D.incidentEdges ω B, f x * D.vertexContribution ω I x e := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [D.divergence_eq_sum ω I x (D.incidentEdges ω B) (fun e he =>
        Finset.mem_biUnion.mpr ⟨x, hx, he⟩), Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ht : D.tail ω e ∈ B <;> by_cases hh : D.head ω e ∈ B <;>
        simp [vertexContribution, gradient, mul_sub, mul_ite, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, ht, hh, hf, sub_mul]

private theorem divergence_gradient (ω : Ω) (f : ℕ → ℝ) (x : ℕ) :
    D.currentDivergence ω (D.gradient ω f) x = D.outwardFlux ω f {x} := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : D.tail ω e = x <;> simp [gradient, outwardDrop, h]

private def wiredPotential (ω : Ω) (m : ℕ) : ℕ → ℝ := (D.exists_wired_voltage ω m).choose

private theorem weighted_source (ω : Ω) (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ x ∉ Finset.range m, f x = 0) :
    (∑ x ∈ Finset.range m, f x * (if x = D.root ω then 1 else 0)) = f (D.root ω) := by
  by_cases hr : D.root ω ∈ Finset.range m <;> simp [mul_ite, hr, hf]

private theorem potential_energy (ω : Ω) (m : ℕ) :
    (∑ e ∈ D.incidentEdges ω (Finset.range m), (D.gradient ω (D.wiredPotential ω m) e)^2) =
      D.wiredPotential ω m (D.root ω) := by
  let v := D.wiredPotential ω m
  obtain ⟨_, _, hz, hp⟩ := (D.exists_wired_voltage ω m).choose_spec
  change (∑ e ∈ D.incidentEdges ω (Finset.range m), (D.gradient ω v e)^2) = v (D.root ω)
  simp only [pow_two]
  rw [D.sum_gradient_mul ω (Finset.range m) v v hz, ← D.weighted_source ω m v hz]
  exact Finset.sum_congr rfl fun x hx => congrArg (v x * ·) (hp x hx)

private theorem potential_at_root (ω : Ω) (m : ℕ) :
    ENNReal.ofReal (D.wiredPotential ω m (D.root ω)) = D.wiredResistance ω m := by
  obtain ⟨hn, _, hz, hp⟩ := (D.exists_wired_voltage ω m).choose_spec
  exact D.rootVoltage_eq_wiredResistance ω m _ hz (hn _) hp

private theorem wired_current_energy (ω : Ω) (m : ℕ) :
    flowEnergy (D.gradient ω (D.wiredPotential ω m)) = D.wiredResistance ω m := by
  change D.energy ω (D.wiredPotential ω m) = _
  rw [D.energy_on ω (Finset.range m) (D.wiredPotential ω m) (D.exists_wired_voltage ω m).choose_spec.2.2.1,
    D.potential_energy, D.potential_at_root]

/-- Every current with unit divergence has at least the finite wired energy
in each domain, hence bounds the resistance to infinity. -/
theorem resistance_le_flowEnergy (ω : Ω) (I : ℕ → ℝ) (hI : D.IsUnitFlow ω I) :
    D.resistance ω ≤ flowEnergy I := by
  rw [D.resistance_eq_iSup_wiredResistance]
  refine iSup_le fun m => ?_
  let v := D.wiredPotential ω m
  let E := D.incidentEdges ω (Finset.range m)
  have hz := (D.exists_wired_voltage ω m).choose_spec.2.2.1
  have hv : (∑ e ∈ E, D.gradient ω v e * I e) = v (D.root ω) := by
    rw [D.sum_gradient_current ω (Finset.range m) v I hz]
    simpa only [hI.2] using D.weighted_source ω m v hz
  have hpos : 0 ≤ v (D.root ω) := (D.exists_wired_voltage ω m).choose_spec.1 _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (D.gradient ω v) I
  rw [hv, show (∑ e ∈ E, D.gradient ω v e ^ 2) = v (D.root ω) from D.potential_energy ω m] at hcs
  have hle : v (D.root ω) ≤ ∑ e ∈ E, (I e)^2 := by
    rcases hpos.eq_or_lt with h | h
    · rw [← h]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rw [sq] at hcs
      exact (mul_le_mul_iff_right₀ h).mp hcs
  calc
    D.wiredResistance ω m = ENNReal.ofReal (v (D.root ω)) := (D.potential_at_root ω m).symm
    _ ≤ ENNReal.ofReal (∑ e ∈ E, (I e)^2) := ENNReal.ofReal_le_ofReal hle
    _ = _ := ENNReal.ofReal_sum_of_nonneg fun e _ => sq_nonneg (I e)
    _ ≤ _ := ENNReal.sum_le_tsum E

private theorem real_partial_energy_le {I : ℕ → ℝ} {r : ℝ≥0∞} (hr : r ≠ ∞)
    (h : flowEnergy I ≤ r) (E : Finset ℕ) : (∑ e ∈ E, I e ^ 2) ≤ r.toReal := by
  have h' : ENNReal.ofReal (∑ e ∈ E, I e ^ 2) ≤ r := by
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => sq_nonneg (I e)]
    exact (ENNReal.sum_le_tsum E).trans h
  simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using
    ENNReal.toReal_mono hr h'

theorem thomsonResistance_eq_resistance (ω : Ω) : D.thomsonResistance ω = D.resistance ω := by
  classical
  apply le_antisymm
  swap
  · exact le_iInf fun I => D.resistance_le_flowEnergy ω I.1 I.2
  by_cases hR : D.resistance ω = ∞
  · simp [hR]
  let r := (D.resistance ω).toReal
  let J (m : ℕ) := D.gradient ω (D.wiredPotential ω m)
  have hJ (m : ℕ) : flowEnergy (J m) ≤ D.resistance ω := by
    rw [D.resistance_eq_iSup_wiredResistance, show flowEnergy (J m) = _ from D.wired_current_energy ω m]
    exact le_iSup _ m
  have hbound (m e : ℕ) : J m e ∈ Set.Icc (-(r+1)) (r+1) := by
    have h : J m e ^ 2 ≤ r := by simpa using real_partial_energy_le hR (hJ m) {e}
    constructor <;> nlinarith [sq_nonneg (J m e - 1/2), sq_nonneg (J m e + 1/2)]
  let seq (m e : ℕ) : Set.Icc (-(r+1)) (r+1) := ⟨J m e, hbound m e⟩
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq seq
  let I (e : ℕ) := (L e : ℝ)
  have hcoord (e : ℕ) : Tendsto (fun n => J (φ n) e) atTop (𝓝 (I e)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hL e)
  have hflow : D.IsUnitFlow ω I := by
    constructor
    · intro e he
      exact tendsto_nhds_unique_of_eventuallyEq (hcoord e) tendsto_const_nhds
        (.of_forall fun _ => by simp [J, gradient, he])
    · intro x
      have hdiv : Tendsto (fun n => D.currentDivergence ω (J (φ n)) x) atTop
          (𝓝 (D.currentDivergence ω I x)) := by
        apply tendsto_finsetSum
        intro e _
        by_cases ht : D.tail ω e = x
        · simpa [ht] using hcoord e
        · simpa [ht] using (hcoord e).neg
      apply tendsto_nhds_unique_of_eventuallyEq hdiv tendsto_const_nhds
      filter_upwards [hφ.tendsto_atTop (eventually_gt_atTop x)] with n hn
      exact (D.divergence_gradient ω _ x).trans
        ((D.exists_wired_voltage ω (φ n)).choose_spec.2.2.2 _ (Finset.mem_range.mpr hn))
  refine (iInf_le (fun F : {F : ℕ → ℝ // D.IsUnitFlow ω F} => flowEnergy F.1) ⟨I, hflow⟩).trans ?_
  rw [flowEnergy, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  have hlim : Tendsto (fun n => ∑ e ∈ E, J (φ n) e ^ 2) atTop (𝓝 (∑ e ∈ E, I e ^ 2)) :=
    tendsto_finsetSum _ fun e _ => (hcoord e).pow 2
  have hle := le_of_tendsto hlim (.of_forall fun n => real_partial_energy_le hR (hJ (φ n)) E)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => sq_nonneg (I e))]
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hR)

/-- Lemma 5.7 with exactly the infinite unit-flow infimum convention of the
manuscript and the extended conditional expectation, allowing both sides to be
infinite. -/
theorem thomson_resistance_formula_of_observable {mΩ mD : MeasurableSpace Ω}
    (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] (hm : mD ≤ mΩ)
    (H : D.Observable mΩ mD) (hExchange : D.UniformExchange μ mD) :
    D.thomsonResistance =ᵐ[μ] condLExp mD μ D.reciprocalSum := by
  rw [show D.thomsonResistance = D.resistance from funext D.thomsonResistance_eq_resistance]
  exact D.resistance_formula_of_observable μ hm H hExchange

end BRW.RecurrenceRayData
