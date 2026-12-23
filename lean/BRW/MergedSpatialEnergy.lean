module

public import BRW.MergedExhaustion

@[expose] public section

/-! The normalized finite currents and their limit in Lemma 2.1.
Testing every finite set of edge labels implements the Fatou step
without a separate enumeration of the edges. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Classical Topology

namespace BRW.Merged.Network
open Markov
variable {V E : Type*} (G : Network V E)
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
variable (h : G.Active) {o : V}

theorem normalized_energy {S : Finset V} (ho : o ∈ S) (hp : 0 < G.finiteCapacity h S o) :
    G.energy (G.normalized h S o) = ENNReal.ofReal (G.finiteCapacity h S o)⁻¹ := by
  let v := G.killed h S o
  let c := G.finiteCapacity h S o
  have hz : ∀ e ∉ G.edgesAt S, G.normalized h S o e = 0 := by
    intro e he
    rw [normalized,current,G.grad_zero v (G.killed_zero h ho) he,mul_zero,zero_div]
  have he (e : E) : (G.normalized h S o e)^2 / G.c e = G.c e * G.grad v e ^ 2 / c^2 := by
    have he' := G.pos e
    unfold normalized current v c
    field_simp
  rw [G.energy_eq _ _ hz,sum_congr rfl (fun e _ ↦ he e),← sum_div]
  unfold v c
  rw [G.killed_dirichlet h ho]
  congr 1
  field_simp

theorem energy_limit {J : ℕ → E → ℝ} {K : E → ℝ} {b : ℝ≥0∞}
    (hJ : ∀ e, Tendsto (fun n ↦ J n e) atTop (𝓝 (K e)))
    (hb : ∀ n, G.energy (J n) ≤ b) : G.energy K ≤ b := by
  refine ENNReal.summable.tsum_le_of_sum_le fun T ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (G.pos e).le]
  have he := tendsto_finsetSum T fun e _ ↦ ((hJ e).pow 2).div_const (G.c e)
  exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp he)
    fun n ↦ (G.local_le_energy (J n) T).trans (hb n)

theorem spatialFlow_energy {S : ℕ → Finset V} (hS : Exhausts S o)
    (hp : 0 < G.escapeCapacity h o) :
    G.energy (G.spatialFlow h o) ≤ ENNReal.ofReal (G.escapeCapacity h o)⁻¹ := by
  refine G.energy_limit (G.normalized_limit h hS hp) fun n ↦ ?_
  have he := G.capacity_le_finite h hS n
  rw [G.normalized_energy h (hS.root n) (hp.trans_le he)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [one_div] using one_div_le_one_div_of_le hp he)

theorem spatial_flow_criterion {S : ℕ → Finset V} (hS : Exhausts S o) :
    G.returnProb h o < 1 ↔ ∃ K, G.UnitFlow o K ∧ G.energy K < ⊤ := by
  constructor
  · intro ht
    have hp := G.capacity_positive h ht
    exact ⟨_,G.spatialFlow_unit h hS hp,(G.spatialFlow_energy h hS hp).trans_lt
      ENNReal.ofReal_lt_top⟩
  · rintro ⟨K,hu,hf⟩
    have he : 1 ≤ G.escapeCapacity h o * (G.energy K).toReal :=
      ge_of_tendsto' ((G.spatial_limit h hS).mul_const _)
        (fun n ↦ G.finite_capacity_bound h (hS.root n) hu hf)
    have hp : 0 < G.escapeCapacity h o :=
      pos_of_mul_pos_left (zero_lt_one.trans_le he) ENNReal.toReal_nonneg
    apply lt_of_le_of_ne prob_le_one
    intro hr
    change law (G.step h) o (returns o) = 1 at hr
    rw [escapeCapacity,Measure.real,prob_compl_eq_one_sub (measurable_returns o),
      hr,tsub_self,ENNReal.toReal_zero,mul_zero] at hp
    exact lt_irrefl _ hp

theorem exists_exhaustion (o : V) : ∃ S : ℕ → Finset V, Exhausts S o := by
  letI : Nonempty V := ⟨o⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat V
  refine ⟨fun n ↦ insert o ((range n).image f), fun _ ↦ mem_insert_self ..,?_,?_⟩
  · intro a b hab
    exact insert_subset_insert o (image_subset_image (range_mono hab))
  · intro x
    obtain ⟨n,rfl⟩ := hf x
    exact ⟨n+1,mem_insert_of_mem (mem_image_of_mem f (mem_range.mpr (Nat.lt_succ_self n)))⟩

end BRW.Merged.Network
