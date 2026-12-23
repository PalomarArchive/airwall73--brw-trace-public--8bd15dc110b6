module

public import BRW.SimplifiedConditionalFlow
public import BRW.RecurrenceEnergy
public import LatticeProb.Network.Flow
import all BRW.ProofTelescopeEstimate
import all BRW.RecurrenceEnergy

@[expose] public section

/-! Thomson's inequality on the actual simple trace for the conditional
displaced current. Each positive-coordinate bond is counted once in its energy. -/

noncomputable section
open LatticeProb LatticeProb.Network LatticeProb.Graph MeasureTheory Finset
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified
open Five
open private visited_of_ambient_adj from BRW.ProofTelescopeEstimate
open private inverse_resistance_le_test from BRW.RecurrenceEnergy

/-- Positive-coordinate entries of the oriented flow, with zero value on other pairs. -/
def forwardValue (K : Site 5 → Fin 5 → ℝ) (x y : Site 5) : ℝ :=
  ∑ i, if y = x+unit i then K x i else 0

/-- Antisymmetric current on the vertices of the original simple trace. -/
def traceFlow (ω : SpatialSample 5) (K : Site 5 → Fin 5 → ℝ) (x y : visitedSites 0 ω) : ℝ :=
  forwardValue K x.val y.val - forwardValue K y.val x.val

/-- A positive step has only its own coordinate label, and its reverse has none. -/
theorem forwardValue_step (K : Site 5 → Fin 5 → ℝ) (x : Site 5) (i : Fin 5) :
    forwardValue K x (x+unit i) = K x i ∧ forwardValue K (x+unit i) x = 0 := by
  have hi (j : Fin 5) (h : x+unit i = x+unit j) : i = j := by
    by_contra hn
    have he := congrFun h i
    simp [unit, Pi.single_eq_of_ne hn] at he
  have hn (j : Fin 5) : x ≠ x+unit i+unit j := by
    intro h
    have he := congrFun h i
    by_cases hji : i=j
    · simp [unit,hji] at he; omega
    · simp [unit, Pi.single_eq_of_ne hji] at he
  constructor
  · unfold forwardValue
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right (fun h ↦ hji (hi j h).symm)
    · simp
  · exact sum_eq_zero fun j _ ↦ ite_eq_right (hn j)

/-- Realization of a supported lattice current as a flow on the simple graph H. -/
theorem traceFlow_isFlow (ω : SpatialSample 5) (K : Site 5 → Fin 5 → ℝ)
    (hK : ∀ x i, ¬presentBond 0 ω x (x+unit i) → K x i = 0) :
    IsFlow (spatialTrace 0 ω) (traceFlow ω K) := by
  have hz (x y : visitedSites 0 ω) (h : ¬(spatialTrace 0 ω).Adj x y) :
      forwardValue K x.val y.val = 0 := by
    apply sum_eq_zero
    intro i _
    split_ifs with he
    · change ¬ presentBond 0 ω x.val y.val at h
      rw [he] at h
      exact hK _ _ h
    · rfl
  exact ⟨fun x y ↦ neg_sub .. |>.symm, fun {x y} h ↦ sub_eq_zero.mpr ((hz _ _ h).trans
    (hz _ _ (fun hh ↦ h hh.symm)).symm)⟩

/-- Summing a single possible neighbour over the true graph recovers its
value whenever the coefficient vanishes on missing trace bonds. -/
theorem traceDelta (ω : SpatialSample 5) (x : visitedSites 0 ω) (z : Site 5) (c : ℝ)
    (hz : ¬presentBond 0 ω x.val z → c = 0) :
    (∑ y ∈ (spatialTrace 0 ω).neighborFinset x, if y.val=z then c else 0) = c := by
  by_cases ha : presentBond 0 ω x.val z
  · let y : visitedSites 0 ω := ⟨z, visited_of_ambient_adj ha⟩
    have hy : y ∈ (spatialTrace 0 ω).neighborFinset x := ((spatialTrace 0 ω).mem_neighborFinset ..).mpr ha
    have he (v : visitedSites 0 ω) : v.val=z ↔ v=y := by
      change v.val = y.val ↔ v = y
      exact Subtype.ext_iff.symm
    simp only [he, sum_ite_eq', hy, ite_true]
  · simp [hz ha]

/-- Outgoing and incoming positive-bond labels exhaust the true neighbour sums. -/
theorem trace_neighbor_sums (ω : SpatialSample 5) (K : Site 5 → Fin 5 → ℝ)
    (hK : ∀ x i, ¬presentBond 0 ω x (x+unit i) → K x i = 0) (x : visitedSites 0 ω) :
    (∑ y ∈ (spatialTrace 0 ω).neighborFinset x, forwardValue K x.val y.val) = ∑ i, K x.val i ∧
    (∑ y ∈ (spatialTrace 0 ω).neighborFinset x, forwardValue K y.val x.val) = ∑ i, K (x.val-unit i) i := by
  unfold forwardValue
  constructor <;> rw [sum_comm] <;> apply sum_congr rfl <;> intro i _
  · exact traceDelta ω x _ _ (hK x.val i)
  · have he (y : visitedSites 0 ω) : (if x.val = y.val+unit i then K y.val i else 0) =
          if y.val = x.val-unit i then K (x.val-unit i) i else 0 := by
      by_cases hh : y.val = x.val-unit i
      · simp [hh]
      · simp [hh, show x.val ≠ y.val+unit i from fun h ↦ hh (by simp [h])]
    simp_rw [he]
    exact traceDelta ω x _ _ (fun hm ↦ hK _ _ (fun ha ↦ hm (by simpa [presentBond] using ha.symm)))

/-- Lattice divergence equals network divergence at every visited site. -/
theorem traceFlow_divergence (ω : SpatialSample 5) (K : Site 5 → Fin 5 → ℝ)
    (hK : ∀ x i, ¬presentBond 0 ω x (x+unit i) → K x i = 0) (x : visitedSites 0 ω) :
    divergence (spatialTrace 0 ω) (traceFlow ω K) x = latticeDivergence K x.val := by
  obtain ⟨hl,hr⟩ := trace_neighbor_sums ω K hK x
  simp only [divergence, traceFlow, latticeDivergence, sum_sub_distrib, hl, hr]

/-- Physical energy over positive lattice bonds; parallel genealogical edges have been projected. -/
def latticeFlowEnergy (K : Site 5 → Fin 5 → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑' x, ENNReal.ofReal ((K x i)^2)

/-- Energy on a finite vertex set, using ordered pairs in the network library,
is bounded by twice the positive-bond energy. -/
theorem traceFlow_energyOn_le (ω : SpatialSample 5) (K : Site 5 → Fin 5 → ℝ)
    (hK : ∀ x i, ¬presentBond 0 ω x (x+unit i) → K x i = 0) (S : Finset (visitedSites 0 ω)) :
    ENNReal.ofReal (flowEnergyOn (spatialTrace 0 ω) (unitCond (spatialTrace 0 ω)) S (traceFlow ω K)) ≤
      2*latticeFlowEnergy K := by
  let G := spatialTrace 0 ω
  let q (x : Site 5) (i : Fin 5) := (K x i)^2
  have hq (x i) (h : ¬presentBond 0 ω x (x+unit i)) : q x i = 0 := by simp [q,hK x i h]
  have hs (x y : visitedSites 0 ω) (hy : y ∈ G.neighborFinset x) :
      (traceFlow ω K x y)^2 / unitCond G x y = forwardValue q x.val y.val + forwardValue q y.val x.val := by
    have ha := (G.mem_neighborFinset ..).mp hy
    have hadj : (lattice 5).Adj x.val y.val := ha.1
    simp only [unitCond, ite_eq_left ha, div_one, traceFlow]
    obtain ⟨i, he | he⟩ := hadj
    · rw [he, (forwardValue_step K _ _).1, (forwardValue_step K _ _).2,
        (forwardValue_step q _ _).1, (forwardValue_step q _ _).2]; simp [q]
    · rw [he, (forwardValue_step K _ _).2, (forwardValue_step K _ _).1,
        (forwardValue_step q _ _).2, (forwardValue_step q _ _).1]; simp [q]
  have hrow (x : visitedSites 0 ω) :
      (∑ y ∈ G.neighborFinset x, (traceFlow ω K x y)^2 / unitCond G x y) =
        (∑ i, q x.val i) + ∑ i, q (x.val-unit i) i := by
    obtain ⟨hl,hr⟩ := trace_neighbor_sums ω q hq x
    rw [sum_congr rfl (hs x), sum_add_distrib, hl,hr]
  have hnon (x i) : 0 ≤ q x i := sq_nonneg _
  have hbound (g : Fin 5 → visitedSites 0 ω → Site 5) (hg : ∀ i, Function.Injective (g i)) :
      (∑ x ∈ S, ∑ i, ENNReal.ofReal (q (g i x) i)) ≤ latticeFlowEnergy K := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← sum_image (s := S) (f := fun x ↦ ENNReal.ofReal (q x i)) (hg i).injOn]
    exact ENNReal.sum_le_tsum _
  change ENNReal.ofReal (∑ x ∈ S, ∑ y ∈ G.neighborFinset x, (traceFlow ω K x y)^2 / unitCond G x y) ≤ _
  rw [sum_congr rfl (fun x _ ↦ hrow x), ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ add_nonneg
    (sum_nonneg (fun i _ ↦ hnon x.val i)) (sum_nonneg (fun i _ ↦ hnon (x.val-unit i) i)))]
  have he (x : visitedSites 0 ω) : ENNReal.ofReal ((∑ i, q x.val i) + ∑ i, q (x.val-unit i) i) =
      (∑ i, ENNReal.ofReal (q x.val i)) + ∑ i, ENNReal.ofReal (q (x.val-unit i) i) := by
    rw [ENNReal.ofReal_add (sum_nonneg (fun i _ ↦ hnon x.val i)) (sum_nonneg (fun i _ ↦ hnon (x.val-unit i) i)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnon x.val i),
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnon (x.val-unit i) i)]
  rw [sum_congr rfl (fun x _ ↦ he x)]
  rw [sum_add_distrib, two_mul]
  exact add_le_add (hbound _ fun _ ↦ Subtype.val_injective)
    (hbound _ fun _ _ _ h ↦ Subtype.ext (sub_left_inj.mp h))

/-- Effective resistance of the simple trace from its root to infinity,
as the supremum of the finite wired effective resistances. A finite connected
trace has no path to infinity. -/
def traceResistance (ω : SpatialSample 5) : ℝ≥0∞ :=
  if Infinite (visitedSites 0 ω) then
    ⨆ C : Finset (visitedSites 0 ω), ⨆ (_ : traceRoot 0 ω ∈ C),
      ENNReal.ofReal (effRes (spatialTrace 0 ω) C (traceRoot 0 ω))
  else ⊤

/-- Pointwise Thomson comparison on H with the actual conditional displaced current. -/
theorem traceResistance_le_conditionalEnergy (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p,
    traceResistance t.1.1 ≤ latticeFlowEnergy (conditionalSpineFlow p t) := by
  have hi := (shiftExperiment_tree p).quasiMeasurePreserving.ae (Recurrence.infinite_sites_ae p (by decide : 4 < 5) 0)
  filter_upwards [hi, conditionalSpineFlow_unit p, conditionalSpineFlow_zero_of_missing p] with t ht hdiv hK
  let ω := t.1.1
  let K := conditionalSpineFlow p t
  let G := spatialTrace 0 ω
  rw [traceResistance, ite_eq_left ht]
  apply iSup_le fun C ↦ iSup_le fun ho ↦ ?_
  let _ : Infinite (visitedSites 0 ω) := ht
  obtain ⟨v,hv⟩ := Infinite.exists_notMem_finset C
  have hunit (x : visitedSites 0 ω) : divergence G (traceFlow ω K) x = if x=traceRoot 0 ω then 1 else 0 := by
    rw [traceFlow_divergence ω K hK, hdiv]
    have he : x.val=0 ↔ x=traceRoot 0 ω := by
      change x.val = (traceRoot 0 ω).val ↔ x = traceRoot 0 ω
      exact Subtype.ext_iff.symm
    simp only [he]
  have hR := effRes_le_flowEnergy (traceConnected 0 ω) C ho hv (traceFlow ω K)
    (traceFlow_isFlow ω K hK) (fun x _ ↦ by
      have h := hunit x
      by_cases he : x = traceRoot 0 ω <;> simpa only [ω, he, ite_true, ite_false] using h)
  have hb := (ENNReal.ofReal_le_ofReal hR).trans (traceFlow_energyOn_le ω K hK _)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hb
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp hb

/-- Averaging the simple-trace Thomson bound over the original Kesten law. -/
theorem mean_traceResistance_le (p : CriticalOffspring) :
    (∫⁻ ω, traceResistance ω ∂spatialLaw p 5) ≤
      ∫⁻ t, latticeFlowEnergy (conditionalSpineFlow p t) ∂shiftExperiment p := by
  calc
    _ ≤ ∫⁻ t, traceResistance t.1.1 ∂shiftExperiment p := by
      nth_rw 1 [← (shiftExperiment_tree p).map_eq]
      exact lintegral_map_le _ (shiftExperiment_tree p).measurable.aemeasurable
    _ ≤ _ := lintegral_mono_ae (traceResistance_le_conditionalEnergy p)

/-- Finite wired resistance on the simple trace implies transience for the
very walk and return event in the main theorem. -/
theorem traceReturnProb_zero_of_resistance {ω : SpatialSample 5} (hR : traceResistance ω < ⊤) :
    traceReturnProb 0 ω = 0 := by
  have hi : Infinite (visitedSites 0 ω) := by
    by_contra hn
    simp [traceResistance,hn] at hR
  let _ : Infinite (visitedSites 0 ω) := hi
  let r := (traceResistance ω).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  apply traceReturnProb_zero_of_energy
  refine ⟨1/(r+1), by positivity, fun C f hf hfo ↦ ?_⟩
  have ho : traceRoot 0 ω ∈ C := by
    by_contra hn
    linarith [hf _ hn]
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset C
  have hp := effRes_pos (traceConnected 0 ω) C ho hq
  have hle : ENNReal.ofReal (effRes (spatialTrace 0 ω) C (traceRoot 0 ω)) ≤ traceResistance ω := by
    rw [traceResistance,ite_eq_left hi]
    exact le_iSup_of_le C (le_iSup_of_le ho le_rfl)
  have hb := ENNReal.toReal_mono hR.ne hle
  rw [ENNReal.toReal_ofReal hp.le] at hb
  exact (one_div_le_one_div_of_le hp (hb.trans (by dsimp [r]; linarith))).trans
    (inverse_resistance_le_test (spatialTrace 0 ω) (traceConnected 0 ω) C ho hq f hf hfo)

open BRW.Cut (seedKernel)

/-- Mean finite energy of the actual conditional flow suffices for both five-dimensional
conclusions, by Thomson's inequality and the finite-domain walk criterion. -/
theorem resistance_and_transience_of_mean_energy (p : CriticalOffspring)
    (hE : (∫⁻ t, latticeFlowEnergy (conditionalSpineFlow p t) ∂shiftExperiment p) < ⊤) :
    (∫⁻ ω, traceResistance ω ∂spatialLaw p 5) < ⊤ ∧
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  refine ⟨(mean_traceResistance_le p).trans_lt hE, ?_⟩
  have hcoord (x i) : Measurable (fun t ↦ conditionalSpineFlow p t x i) :=
    (stronglyMeasurable_condExp.mono measurable_shiftObservation.comap_le).measurable
  have hm : Measurable (fun t ↦ latticeFlowEnergy (conditionalSpineFlow p t)) :=
    Finset.measurable_sum _ fun i _ ↦ Measurable.tsum fun x ↦ ENNReal.measurable_ofReal.comp ((hcoord x i).pow_const 2)
  have hj : ∀ᵐ t ∂shiftExperiment p, traceReturnProb 0 t.1.1 = 0 := by
    filter_upwards [ae_lt_top hm hE.ne, traceResistance_le_conditionalEnergy p] with t ht h
    exact traceReturnProb_zero_of_resistance (h.trans_lt ht)
  have h₁ := Measure.ae_ae_of_ae_prod (μ := (spatialLaw p 5) ⊗ₘ seedKernel)
    (ν := shiftLaw) (p := fun t ↦ traceReturnProb 0 t.1.1 = 0) hj
  have h₂ := Measure.ae_ae_of_ae_compProd (μ := spatialLaw p 5) (κ := seedKernel) h₁
  filter_upwards [h₂] with ω hω
  obtain ⟨_,h⟩ := hω.exists
  exact h.exists.choose_spec

end BRW.Simplified
