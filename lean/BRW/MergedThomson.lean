module

public import BRW.MergedCurrent

@[expose] public section

/-! The flow criterion and the point capacity. Passing to the monotone
limit of the finite-time potentials avoids an additional compactness argument. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology Classical
namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

def capacity (o : V) : ℝ := G.volume o * (1 - G.average (G.potential o) o)

theorem capacity_nonneg (h : G.Active) (o : V) : 0 ≤ G.capacity o := by
  simpa [capacity] using G.limiting_dirichlet_le h o ∅

theorem lower_bound (h : G.Active) {o : V} {K : E → ℝ} (hu : G.UnitFlow o K)
    (hf : G.energy K < ⊤) : 1 ≤ G.capacity o * (G.energy K).toReal := by
  apply ge_of_tendsto' ((G.source_limit h o).mul_const (G.energy K).toReal)
  intro n
  obtain ⟨A,ho,hA⟩ := G.finite_voltage o n
  let S := G.edgesAt A
  have hp := G.sum_by_parts (G.voltage o n) A hA K
  unfold UnitFlow at hu
  simp [hu, mul_ite, ho] at hp
  have hcs := G.weighted_cs S (G.grad (G.voltage o n)) K
  have hs : 0 ≤ ∑ e ∈ S, K e ^ 2 / G.c e :=
    sum_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (G.pos e).le
  have hle := ENNReal.toReal_mono hf.ne (G.local_le_energy K S)
  rw [ENNReal.toReal_ofReal hs] at hle
  rw [show (∑ e ∈ S, G.grad (G.voltage o n) e * K e) = 1 from hp, one_pow] at hcs
  have hnn : 0 ≤ G.source o n := by simpa using G.local_dirichlet_le h o n ∅
  exact hcs.trans (mul_le_mul (G.local_dirichlet_le h o n S) hle hs hnn)

def optimal (o : V) (e : E) := G.current (G.potential o) e / G.capacity o

theorem optimal_unit (h : G.Active) {o : V} (hc : 0 < G.capacity o) :
    G.UnitFlow o (G.optimal o) := by
  intro x
  have he : G.div (G.optimal o) x = G.div (G.current (G.potential o)) x / G.capacity o := by
    simp only [div, Simplified.Segment.vertexDivergence, optimal, div_mul_eq_mul_div, sum_div]
  rw [he, G.div_current h]
  by_cases hx : x = o
  · rw [hx, ite_eq_left rfl, G.potential_source]
    exact div_self hc.ne'
  · rw [ite_eq_right hx, G.potential_harmonic h hx, sub_self, mul_zero, zero_div]

theorem optimal_energy (h : G.Active) {o : V} (hc : 0 < G.capacity o) :
    G.energy (G.optimal o) ≤ ENNReal.ofReal ((G.capacity o)⁻¹) := by
  refine ENNReal.summable.tsum_le_of_sum_le fun S ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (G.pos e).le]
  apply ENNReal.ofReal_le_ofReal
  have eq (e : E) : (G.optimal o e)^2 / G.c e =
      G.c e * (G.grad (G.potential o) e)^2 / G.capacity o ^ 2 := by
    have hp := G.pos e
    unfold optimal current
    field_simp
  simp_rw [eq]
  rw [← sum_div]
  apply (div_le_div_of_nonneg_right (G.limiting_dirichlet_le h o S) (sq_nonneg _)).trans_eq
  change G.capacity o / G.capacity o ^ 2 = (G.capacity o)⁻¹
  field_simp

/-- Thomson's infimum over all currents equals the reciprocal of the
point capacity. This also deals with zero capacity and the empty infimum. -/
theorem resistance_eq (h : G.Active) (o : V) :
    G.resistance o = (ENNReal.ofReal (G.capacity o))⁻¹ := by
  apply le_antisymm
  · by_cases hc : 0 < G.capacity o
    · refine iInf_le_of_le (G.optimal o) (iInf_le_of_le (G.optimal_unit h hc) ?_)
      simpa only [ENNReal.ofReal_inv_of_pos hc] using G.optimal_energy h hc
    · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hc)]
  · refine le_iInf fun K ↦ le_iInf fun hu ↦ ?_
    rcases eq_or_lt_of_le (le_top : G.energy K ≤ ⊤) with he | hf
    · rw [he]; exact le_top
    have hl := G.lower_bound h hu hf
    have hc : 0 < G.capacity o := pos_of_mul_pos_left (zero_lt_one.trans_le hl)
      ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_toReal hf.ne]
    exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ hc).mpr (by rwa [mul_comm]))

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

/-- Lemma 2.1 on countable locally finite networks. Only nonempty incident
lists are needed, so this includes every infinite connected network. -/
theorem flow_criterion (h : G.Active) (o : V) :
    G.returnProb h o < 1 ↔ ∃ K, G.UnitFlow o K ∧ G.energy K < ⊤ := by
  have he : G.returnProb h o < 1 ↔ 0 < G.capacity o := by
    rw [← tsub_pos_iff_lt, G.escape_probability h, ENNReal.ofReal_pos, capacity,
      mul_pos_iff_of_pos_left (G.volume_pos h o)]
  rw [he]
  constructor
  · intro hc
    exact ⟨G.optimal o, G.optimal_unit h hc, (G.optimal_energy h hc).trans_lt ENNReal.ofReal_lt_top⟩
  · rintro ⟨K,hu,hf⟩
    exact pos_of_mul_pos_left (zero_lt_one.trans_le (G.lower_bound h hu hf)) ENNReal.toReal_nonneg

end BRW.Merged.Network
