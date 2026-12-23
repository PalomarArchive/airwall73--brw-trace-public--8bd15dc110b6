module

public import BRW.MergedCapacityDecay

@[expose] public section

/-! Dec23, the finite-set limit recalled in §5.2. We construct the
branching capacity as a convergent sum and prove its characterization by
the far field of the ordinary branching random walk. -/

noncomputable section
open LatticeProb Filter MeasureTheory
open scoped Topology ENNReal

namespace BRW.Merged.Capacity
variable {d : ℕ} [NeZero d] (Q : Finset (Site d)) (p : CriticalOffspring)

def branchingCapacity := ∑' x, charge Q p x

theorem has_sum (hd : 5 ≤ d) : HasSum (charge Q p) (branchingCapacity Q p) :=
  (summable_charge hd (charge_decay Q p hd)).hasSum

theorem capacity_limit (hd : 5 ≤ d) :
    Tendsto (fun z ↦ hit Q p z / g z 0) (far d) (𝓝 (branchingCapacity Q p)) := by
  simpa only [representation Q p hd,branchingCapacity] using
    potential_limit hd (charge_decay Q p hd)

theorem center (hd : 5 ≤ d) (y : Site d) :
    Tendsto (fun z ↦ hit Q p z / g z y) (far d) (𝓝 (branchingCapacity Q p)) := by
  have he (z : Site d) : hit Q p z / g z 0 / (g z y / g z 0) = hit Q p z / g z y :=
    div_div_div_cancel_right₀ (g_pos hd z 0).ne' _ _
  simpa only [Pi.div_def,he,div_one] using (capacity_limit Q p hd).div (ratio hd y) one_ne_zero

theorem capacity_nonneg (hd : 5 ≤ d) : 0 ≤ branchingCapacity Q p :=
  ge_of_tendsto' (capacity_limit Q p hd) fun z ↦ div_nonneg (hit_nonneg Q p z) (g_nonneg z 0)

theorem capacity_mono (hd : 5 ≤ d) {R : Finset (Site d)} (h : Q ⊆ R) :
    branchingCapacity Q p ≤ branchingCapacity R p := by
  refine le_of_tendsto_of_tendsto' (capacity_limit Q p hd) (capacity_limit R p hd) fun z ↦
    div_le_div_of_nonneg_right (ENNReal.toReal_mono (hit_finite R p z)
      (measure_mono ?_)) (g_nonneg ..)
  rintro t ⟨w,hw,hy⟩
  exact ⟨w,hw,h hy⟩

theorem capacity_pos (hd : 5 ≤ d) (hQ : Q.Nonempty) : 0 < branchingCapacity Q p := by
  obtain ⟨y,hy⟩ := hQ
  obtain ⟨c,hc,h⟩ := Ord.point_hit p (d := d) (by omega)
  refine hc.trans_le (ge_of_tendsto' (center Q p hd y) fun z ↦
    (le_div_iff₀ (g_pos hd z y)).mpr ?_)
  have hh : ENNReal.ofReal c * srwGreen z y ≤ hitE Q p z := by
    rw [hitE,union_visits]
    exact (h z y).1.trans (measure_mono fun _ ht ↦
      Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hy,ht⟩⟩)
  have ht := ENNReal.toReal_mono (hit_finite Q p z) hh
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] at ht

theorem distant_set (hd : 5 ≤ d) (hQ : Q.Nonempty) :
    ∀ᶠ z in far d,
      branchingCapacity Q p / 2 * g z 0 ≤ hit Q p z ∧
      hit Q p z ≤ 2 * branchingCapacity Q p * g z 0 := by
  have hp := capacity_pos Q p hd hQ
  have h := capacity_limit Q p hd
  filter_upwards [h.eventually (Ioi_mem_nhds (show branchingCapacity Q p / 2 <
    branchingCapacity Q p by linarith)),h.eventually (Iio_mem_nhds (show branchingCapacity Q p <
    2 * branchingCapacity Q p by linarith))] with z hl hu
  exact ⟨(le_div_iff₀ (g_pos hd z 0)).mp (le_of_lt hl),
    (div_le_iff₀ (g_pos hd z 0)).mp (le_of_lt hu)⟩

end BRW.Merged.Capacity
