module

public import BRW.MergedTraceEnergy
public import BRW.OrdinaryStopping
import all BRW.OrdinaryStopping

@[expose] public section

/-! A finite-energy unit flow forces superquadratic volume growth.
Test it against a radial ramp on the annulus between n and 2n.
Only the vanishing tail of the flow energy is charged. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal Topology

namespace BRW.Merged.Thin
open private step_dist from BRW.OrdinaryStopping

variable (ω : SpatialSample 5)

def sites (n : ℕ) : Finset (Site 5) :=
  (latticeCube 0 (2*(n : ℝ) + 1)).filter (· ∈ visitedSites 0 ω)

def inside (n : ℕ) : Finset (Vertex ω) :=
  (latticeCube 0 (2*(n : ℝ))).subtype (· ∈ visitedSites 0 ω)

theorem mem_inside (n : ℕ) (v : Vertex ω) :
    v ∈ inside ω n ↔ dist 0 v.val ≤ 2*(n : ℝ) := by
  rw [inside,mem_subtype,mem_latticeCube_iff_dist_le _ _ (by positivity)]

theorem edge_length (e : TraceEdge ω) : dist e.val.1.val e.val.2.val ≤ 1 := by
  rw [fieldIndex_spec ω e]
  simpa only [dirVec_eq_unit] using! step_dist e.val.1.val ((fieldIndex ω e).1,true)

def band (n : ℕ) := (traceNet ω).edgesAt (inside ω n)

theorem band_card (n : ℕ) : (band ω n).card ≤ 5*(sites ω n).card := by
  have h : (band ω n).image (fieldIndex ω) ⊆ univ ×ˢ sites ω n := by
    intro q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨?_,e.val.1.property⟩⟩
    apply (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
    change dist 0 e.val.1.val ≤ _
    rcases ((traceNet ω).mem_edgesAt _ _).mp he with ha|ha
    · exact ((mem_inside ω n e.val.1).mp ha).trans (le_add_of_nonneg_right zero_le_one)
    · have hb := (mem_inside ω n e.val.2).mp ha
      have hc := edge_length ω e
      rw [dist_comm] at hc
      exact (dist_triangle _ e.val.2.val _).trans (add_le_add hb hc)
  simpa [card_image_of_injective _ (fieldIndex_inj ω)] using card_le_card h

def ramp (n : ℕ) (v : Vertex ω) :=
  min (n : ℝ) (max 0 (2*(n : ℝ) - dist 0 v.val))

theorem off_ramp (n : ℕ) (v : Vertex ω) (hv : v ∉ inside ω n) : ramp ω n v = 0 := by
  rw [mem_inside,not_le] at hv
  rw [ramp,max_eq_left (by linarith),min_eq_right (by positivity)]

theorem on_ramp (n : ℕ) (v : Vertex ω) (hv : dist 0 v.val ≤ n) : ramp ω n v = n :=
  min_eq_left ((show (n : ℝ) ≤ 2*(n : ℝ) - dist 0 v.val by linarith).trans (le_max_right _ _))

theorem ramp_grad (n : ℕ) (e : TraceEdge ω) :
    (traceNet ω).grad (ramp ω n) e ^ 2 ≤ 1 := by
  have he := edge_length ω e
  have h₁ := dist_triangle (0 : Site 5) e.val.1.val e.val.2.val
  have h₂ := dist_triangle (0 : Site 5) e.val.2.val e.val.1.val
  rw [dist_comm e.val.2.val] at h₂
  change (ramp ω n e.val.1 - ramp ω n e.val.2)^2 ≤ 1
  suffices |ramp ω n e.val.1 - ramp ω n e.val.2| ≤ 1 by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
  unfold ramp
  rw [abs_le]
  constructor <;> simp only [min_def,max_def] <;> split_ifs <;> linarith

def active (K : TraceEdge ω → ℝ) (n : ℕ) (e : TraceEdge ω) :=
  if (traceNet ω).grad (ramp ω n) e = 0 then 0 else K e

theorem vanishing (K : TraceEdge ω → ℝ) (hf : (traceNet ω).energy K < ⊤) :
    Tendsto (fun n ↦ ∑' e, active ω K n e ^ 2) atTop (𝓝 0) := by
  have hs : Summable (fun e ↦ K e ^ 2) := by
    apply (ENNReal.summable_toReal hf.ne).congr
    intro e
    change (ENNReal.ofReal (K e ^ 2 / 1)).toReal = _
    rw [div_one, ENNReal.toReal_ofReal (sq_nonneg _)]
  have ht (e : TraceEdge ω) : Tendsto (fun n ↦ active ω K n e ^ 2) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (max (dist 0 e.val.1.val) (dist 0 e.val.2.val)))] with n hn
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
    have he : (traceNet ω).grad (ramp ω n) e = 0 := sub_eq_zero.mpr
      ((on_ramp ω n e.val.1 h₁).trans (on_ramp ω n e.val.2 h₂).symm)
    simp [active,he]
  have hb (n : ℕ) (e : TraceEdge ω) : ‖active ω K n e ^ 2‖ ≤ K e ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold active
    split <;> simp [sq_nonneg]
  simpa using tendsto_tsum_of_dominated_convergence hs ht (Eventually.of_forall hb)

end BRW.Merged.Thin
