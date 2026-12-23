module

public import BRW.SimplifiedResistance
import all BRW.ProofTelescopeEstimate

@[expose] public section

/-! Measurability of the resistance to infinity in the five-dimensional
simple trace. Its vertex type varies with the sample. A fixed finite set
of lattice sites represents a wired domain by intersection with the trace. -/

noncomputable section
open LatticeProb LatticeProb.Network LatticeProb.Graph MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Simplified
open Five
open private visited_of_ambient_adj lattice_neighbor from BRW.ProofTelescopeEstimate

/-- Presence of a specified simple bond is a countable union of measurable traversals. -/
theorem measurableSet_presentBond (x y : Site 5) :
    MeasurableSet {ω : SpatialSample 5 | presentBond 0 ω x y} := by
  simp only [presentBond, ambientTrace_adj_iff, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro w
  have pos (u : List ℕ) (z : Site 5) : MeasurableSet {ω : SpatialSample 5 | position 0 ω.2 u = z} :=
    measurableSet_eq_fun ((measurable_position _ _).comp measurable_snd) measurable_const
  exact (MeasurableSet.const _).inter ((measurable_fst (measurableSet_mem_kestenTree w)).inter
    ((measurable_fst (measurableSet_mem_kestenTree w.dropLast)).inter
     (((pos w.dropLast x).inter (pos w y)).union ((pos w.dropLast y).inter (pos w x)))))

/-- Simple trace neighbours as a finite set of fixed lattice coordinates. -/
def traceNeighbours (ω : SpatialSample 5) (x : Site 5) : Finset (Site 5) :=
  (nbrFinset x).filter (presentBond 0 ω x)

/-- Forgetting the proof of occupation maps the graph neighbour list to the physical one. -/
theorem traceNeighbours_eq (ω : SpatialSample 5) (x : visitedSites 0 ω) :
    traceNeighbours ω x.val = ((spatialTrace 0 ω).neighborFinset x).map ⟨Subtype.val,Subtype.val_injective⟩ := by
  ext y
  simp only [traceNeighbours,mem_filter,mem_map,Function.Embedding.coeFn_mk,SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨⟨y,visited_of_ambient_adj h⟩,h,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨lattice_neighbor h.1,h⟩

/-- The degree of the sampled simple trace at a fixed site is measurable. -/
theorem measurable_traceDegree (x : Site 5) : Measurable (fun ω ↦ (traceNeighbours ω x).card) := by
  simp_rw [traceNeighbours, card_eq_sum_ones, sum_filter]
  exact Finset.measurable_sum _ fun y _ ↦ (Measurable.ite (measurableSet_presentBond x y) measurable_const measurable_const)

/-- Transition mass at the root after k steps, killed on leaving a fixed set of sites. -/
def wiredHeat (ω : SpatialSample 5) (Q : Finset (Site 5)) : ℕ → Site 5 → ℝ
  | 0, x => if x ∈ Q ∧ x = 0 then 1 else 0
  | k+1, x => if x ∈ Q then (∑ y ∈ traceNeighbours ω x, wiredHeat ω Q k y) / (traceNeighbours ω x).card else 0

/-- The finite-time killed kernels are measurable on the original Kesten sample space. -/
theorem measurable_wiredHeat (Q : Finset (Site 5)) (k : ℕ) (x : Site 5) :
    Measurable (fun ω ↦ wiredHeat ω Q k x) := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    by_cases hx : x ∈ Q
    · simp only [wiredHeat,ite_eq_left hx]
      apply Measurable.div _ ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp (measurable_traceDegree x))
      simp only [traceNeighbours,sum_filter]
      exact Finset.measurable_sum _ fun y _ ↦ Measurable.ite (measurableSet_presentBond x y) (ih y) measurable_const
    · simpa only [wiredHeat,ite_eq_right hx] using (measurable_const : Measurable (fun _ : SpatialSample 5 ↦ (0:ℝ)))

/-- On visited sites the ambient computation equals the library's killed heat kernel on H. -/
theorem wiredHeat_eq (ω : SpatialSample 5) (Q : Finset (Site 5)) (k : ℕ) (x : visitedSites 0 ω) :
    wiredHeat ω Q k x.val = killedHeat (spatialTrace 0 ω) (Q.subtype (· ∈ visitedSites 0 ω) : Finset _) k x (traceRoot 0 ω) := by
  have hroot (v : visitedSites 0 ω) : v.val = 0 ↔ v = traceRoot 0 ω := by
    change v.val = (traceRoot 0 ω).val ↔ v = traceRoot 0 ω
    exact Subtype.ext_iff.symm
  induction k generalizing x with
  | zero =>
    simp only [wiredHeat,killedHeat_zero,mem_coe,mem_subtype,hroot]
    split_ifs <;> simp_all
  | succ k ih =>
    simp only [wiredHeat,killedHeat_succ,mem_coe,mem_subtype,traceNeighbours_eq,
      sum_map,Function.Embedding.coeFn_mk,card_map,SimpleGraph.card_neighborFinset_eq_degree,ih]

/-- Finite-domain resistance written on a fixed sample space, with the same real Green convention as effRes. -/
def wiredResistance (ω : SpatialSample 5) (Q : Finset (Site 5)) : ℝ≥0∞ :=
  ENNReal.ofReal (((∑' k : ℕ, ENNReal.ofReal (wiredHeat ω Q k 0)) / (traceNeighbours ω 0).card).toReal)

/-- Every fixed ambient finite-domain resistance is a measurable random variable. -/
theorem measurable_wiredResistance (Q : Finset (Site 5)) : Measurable (fun ω ↦ wiredResistance ω Q) :=
  ENNReal.measurable_ofReal.comp (Measurable.ennreal_toReal ((Measurable.tsum
    (fun k ↦ ENNReal.measurable_ofReal.comp (measurable_wiredHeat Q k 0))).div
      ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ≥0∞))).comp (measurable_traceDegree 0))))

/-- The same finite wired resistance in the library's finite-domain definition on H. -/
theorem wiredResistance_eq (ω : SpatialSample 5) (Q : Finset (Site 5)) :
    wiredResistance ω Q = ENNReal.ofReal (effRes (spatialTrace 0 ω) (Q.subtype (· ∈ visitedSites 0 ω)) (traceRoot 0 ω)) := by
  have hh k := wiredHeat_eq ω Q k (traceRoot 0 ω)
  have hd := congrArg Finset.card (traceNeighbours_eq ω (traceRoot 0 ω))
  simp only [card_map,SimpleGraph.card_neighborFinset_eq_degree] at hd
  change (traceNeighbours ω 0).card = _ at hd
  change ∀ k, wiredHeat ω Q k 0 = _ at hh
  simp only [wiredResistance,effRes,killedGreenReal,killedGreen,hh,hd]

/-- Infinitude of the visited set is detectable by countably many finite subsets of the lattice. -/
theorem measurableSet_infinite_trace : MeasurableSet {ω : SpatialSample 5 | Infinite (visitedSites 0 ω)} := by
  have he (ω : SpatialSample 5) : Infinite (visitedSites 0 ω) ↔
      ∀ Q : Finset (Site 5), ∃ x, x ∈ visitedSites 0 ω ∧ x ∉ Q := by
    constructor
    · exact fun h ↦ (Set.infinite_coe_iff.mp h).exists_notMem_finset
    · intro h
      by_contra hn
      have hf := Set.not_infinite.mp (mt Set.infinite_coe_iff.mpr hn)
      obtain ⟨x,hx,hQ⟩ := h hf.toFinset
      exact hQ (hf.mem_toFinset.mpr hx)
  simp_rw [he,Set.ofPred_forall,Set.ofPred_exists]
  exact .iInter fun Q ↦ .iUnion fun x ↦
    (show MeasurableSet {ω : SpatialSample 5 | x ∈ visitedSites 0 ω} by
      simp only [mem_visitedSites_iff]
      exact measurableSet_lt measurable_const (measurable_particleLocalTime 0 x)).inter (MeasurableSet.const _)

/-- The wired resistance to infinity is measurable on the original Kesten space, including finite traces. -/
theorem measurable_traceResistance : Measurable traceResistance := by
  have he (ω : SpatialSample 5) : traceResistance ω =
      if Infinite (visitedSites 0 ω) then ⨆ Q : Finset (Site 5), ⨆ (_ : 0 ∈ Q), wiredResistance ω Q else ⊤ := by
    rw [traceResistance]
    split
    · apply le_antisymm
      · refine iSup_le fun C ↦ iSup_le fun ho ↦ ?_
        let Q := C.map ⟨Subtype.val,Subtype.val_injective⟩
        have hQ : (0:Site 5) ∈ Q := mem_map.mpr ⟨traceRoot 0 ω,ho,rfl⟩
        have hC : Q.subtype (· ∈ visitedSites 0 ω) = C := by
          ext x
          simp [Q]
        exact le_iSup_of_le Q (le_iSup_of_le hQ (by rw [wiredResistance_eq,hC]))
      · refine iSup_le fun Q ↦ iSup_le fun hQ ↦ ?_
        rw [wiredResistance_eq]
        exact le_iSup_of_le _ (le_iSup_of_le (Finset.mem_subtype.mpr hQ : traceRoot 0 ω ∈ _) le_rfl)
    · rfl
  change Measurable (fun ω ↦ traceResistance ω)
  simp_rw [he]
  exact Measurable.ite measurableSet_infinite_trace
    (.iSup fun Q ↦ .iSup fun _ ↦ measurable_wiredResistance Q) measurable_const

/-- Adding the independent shift, names and matchings gives exactly the same mean resistance. -/
theorem mean_traceResistance_shift (p : CriticalOffspring) :
    (∫⁻ t, traceResistance t.1.1 ∂shiftExperiment p) = ∫⁻ ω, traceResistance ω ∂spatialLaw p 5 :=
  (shiftExperiment_tree p).lintegral_comp measurable_traceResistance

end BRW.Simplified
