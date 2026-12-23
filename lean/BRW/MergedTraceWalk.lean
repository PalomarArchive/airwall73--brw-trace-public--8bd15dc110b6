module

public import BRW.MergedTrace

@[expose] public section

/-! Identification with simple random walk on the trace, and measurability
of the *flow infimum* definition of resistance. Finite approximations are
computed on the fixed ambient lattice. -/

noncomputable section
open LatticeProb Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace BRW.Merged
variable {d : ℕ} (ω : SpatialSample d)

/-- Quenched probability of at least one return at a positive time. -/
def firstReturn : ℝ≥0∞ :=
  walkLaw (traceNeighbors 0 ω) (traceRoot 0 ω) (Markov.returns (traceRoot 0 ω))

theorem firstReturn_one_iff : firstReturn ω = 1 ↔ traceReturnProb 0 ω = 1 :=
  Markov.simple_return_one_iff (traceRoot 0 ω) (traceNeighbors 0 ω)

theorem traceNet_step :
    (traceNet ω).step (traceNet_active ω) = neighborKernel (traceNeighbors 0 ω) := by
  apply Kernel.ext
  intro x
  have h :
      (∑ e ∈ (traceNet ω).inc x,
        ENNReal.ofReal ((traceNet ω).c e / (traceNet ω).volume x) •
          Measure.dirac ((traceNet ω).other x e)) =
        (neighborStep (traceNeighbors 0 ω) x).toMeasure := by
    rw [inc_sum ω x (fun e ↦ ENNReal.ofReal ((traceNet ω).c e / (traceNet ω).volume x) •
          Measure.dirac ((traceNet ω).other x e)) (fun y ↦ ENNReal.ofReal (1 / (traceNet ω).volume x) • Measure.dirac y)
        (fun _ _ ↦ rfl)]
    apply Measure.ext_of_singleton
    intro y
    have hp := (traceNet ω).volume_pos (traceNet_active ω) x
    rw [Measure.finsetSum_apply,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      neighborStep,dite_eq_left (traceNeighbors_nonempty 0 ω x),PMF.uniformOfFinset_apply,
      one_div,ENNReal.ofReal_inv_of_pos hp,traceNet_volume,ENNReal.ofReal_natCast]
    simp [Measure.smul_apply,Set.indicator_apply]
  exact h

theorem firstReturn_eq :
    firstReturn ω = (traceNet ω).returnProb (traceNet_active ω) (traceRoot 0 ω) := by
  simp only [Network.returnProb,traceNet_step]
  rfl

theorem firstReturn_lt_iff :
    firstReturn ω < 1 ↔ ∃ K, (traceNet ω).UnitFlow (traceRoot 0 ω) K ∧
      (traceNet ω).energy K < ⊤ := by
  rw [firstReturn_eq]
  exact (traceNet ω).flow_criterion (traceNet_active ω) _

/-- The infimum may be infinite even though each edge has unit conductance. -/
def traceInfResistance := (traceNet ω).resistance (traceRoot 0 ω)

def present (x y : Site d) :=
  (ambientTrace (kestenTree ω.1) (position 0 ω.2)).Adj x y

theorem measurable_present (x y : Site d) : MeasurableSet {w : SpatialSample d | present w x y} := by
  simp only [present,ambientTrace_adj_iff,Traverses,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro u
  have pos (v : List ℕ) (z : Site d) : MeasurableSet {w : SpatialSample d | position 0 w.2 v = z} :=
    measurableSet_eq_fun ((measurable_position _ _).comp measurable_snd) measurable_const
  exact (MeasurableSet.const _).inter ((measurable_fst (measurableSet_mem_kestenTree u)).inter
    ((measurable_fst (measurableSet_mem_kestenTree u.dropLast)).inter
     (((pos u.dropLast x).inter (pos u y)).union ((pos u.dropLast y).inter (pos u x)))))

def adjacent (x : Site d) : Finset (Site d) := (nbrFinset x).filter (present ω x)

theorem adjacent_eq (x : Vertex ω) :
    adjacent ω x.val = (traceNeighbors 0 ω x).map ⟨Subtype.val,Subtype.val_injective⟩ := by
  ext y
  simp only [adjacent,mem_filter,mem_map,Function.Embedding.coeFn_mk,mem_traceNeighbors_iff]
  constructor
  · rintro ⟨_,h⟩
    have hy : y ∈ visitedSites 0 ω := by
      obtain ⟨v,_,hv,hp,h'|h'⟩ := h.2
      · exact ⟨v,hv,h'.2⟩
      · exact ⟨v.dropLast,hp,h'.1⟩
    exact ⟨⟨y,hy⟩,h,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have h := (mem_traceNeighbors_iff ..).mpr hz
    rw [traceNeighbors,mem_filter,mem_subtype] at h
    exact ⟨h.1,hz⟩

theorem measurable_degree (x : Site d) :
    Measurable (fun w : SpatialSample d ↦ ((adjacent w x).card : ℝ)) := by
  suffices h : Measurable (fun w : SpatialSample d ↦ (adjacent w x).card) from
    (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp h
  simp_rw [adjacent,card_eq_sum_ones,sum_filter]
  exact Finset.measurable_sum _ fun y _ ↦
    Measurable.ite (measurable_present x y) measurable_const measurable_const

def ambientAverage (f : Site d → ℝ) (x : Site d) :=
  (∑ y ∈ adjacent ω x, f y) / (adjacent ω x).card

theorem ambientAverage_eq (f : Site d → ℝ) (x : Vertex ω) :
    ambientAverage ω f x.val = (traceNet ω).average (fun y ↦ f y.val) x := by
  rw [ambientAverage,adjacent_eq, sum_map, card_map,traceNet_average]
  rfl

theorem measurable_ambientAverage (f : SpatialSample d → Site d → ℝ)
    (hf : ∀ y, Measurable (fun w ↦ f w y)) (x : Site d) :
    Measurable (fun w ↦ ambientAverage w (f w) x) := by
  apply Measurable.div _ (measurable_degree x)
  simp only [adjacent,sum_filter]
  exact Finset.measurable_sum _ fun y _ ↦
    Measurable.ite (measurable_present x y) (hf y) measurable_const

def ambientHit : ℕ → Site d → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n+1, x => if x = 0 then 1 else ambientAverage ω (ambientHit n) x

theorem measurable_ambientHit (n : ℕ) (x : Site d) :
    Measurable (fun w : SpatialSample d ↦ ambientHit w n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [ambientHit]
    exact Measurable.ite (MeasurableSet.const _) measurable_const
      (measurable_ambientAverage (fun w ↦ ambientHit w n) ih x)

theorem ambientHit_eq (n : ℕ) :
    (fun x : Vertex ω ↦ ambientHit ω n x.val) = (traceNet ω).voltage (traceRoot 0 ω) n := by
  have hz (x : Vertex ω) : x.val = 0 ↔ x = traceRoot 0 ω := by
    change x.val = (traceRoot 0 ω).val ↔ x = traceRoot 0 ω
    exact Subtype.ext_iff.symm
  induction n with
  | zero => funext x; by_cases h : x = traceRoot 0 ω <;> simp only [ambientHit,Network.voltage,hz,h,↓reduceIte]
  | succ n ih =>
    funext x
    rw [ambientHit,ambientAverage_eq,ih,Network.voltage]
    by_cases h : x = traceRoot 0 ω <;> simp only [hz,h,↓reduceIte]

def escapeAtRoot : ℝ :=
  1 - ambientAverage ω (fun y ↦ ⨆ n, ambientHit ω n y) 0

theorem escapeAtRoot_eq : escapeAtRoot ω =
    1 - (traceNet ω).average ((traceNet ω).potential (traceRoot 0 ω)) (traceRoot 0 ω) := by
  change 1 - ambientAverage ω (fun y ↦ ⨆ n, ambientHit ω n y) (traceRoot 0 ω).val = _
  rw [ambientAverage_eq ω _ (traceRoot 0 ω)]
  congr 2
  funext y
  exact iSup_congr fun n ↦ congrFun (ambientHit_eq ω n) y

theorem measurable_escapeAtRoot : Measurable (@escapeAtRoot d) :=
  measurable_const.sub (measurable_ambientAverage
    (fun w y ↦ ⨆ n, ambientHit w n y) (fun y ↦ .iSup fun n ↦ measurable_ambientHit n y) 0)

theorem measurable_traceInfResistance : Measurable (@traceInfResistance d) := by
  have he (w : SpatialSample d) : traceInfResistance w =
      (ENNReal.ofReal ((adjacent w 0).card * escapeAtRoot w))⁻¹ := by
    rw [traceInfResistance, Network.resistance_eq _ (traceNet_active w), Network.capacity,
      traceNet_volume, escapeAtRoot_eq]
    have h := congrArg Finset.card (adjacent_eq w (traceRoot 0 w))
    rw [card_map] at h
    change (adjacent w 0).card = _ at h
    rw [h]
  rw [funext he]
  exact (ENNReal.measurable_ofReal.comp ((measurable_degree 0).mul measurable_escapeAtRoot)).inv

theorem measurable_firstReturn : Measurable (@firstReturn d) := by
  have he (w : SpatialSample d) : firstReturn w = 1 - ENNReal.ofReal (escapeAtRoot w) := by
    rw [escapeAtRoot_eq,← Network.escape_probability _ (traceNet_active w),← firstReturn_eq,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (show firstReturn w ≤ 1 from prob_le_one)]
  rw [funext he]
  exact measurable_const.sub (ENNReal.measurable_ofReal.comp measurable_escapeAtRoot)

end BRW.Merged
