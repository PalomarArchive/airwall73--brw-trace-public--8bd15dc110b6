module

public import BRW.Walk
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

/-! First returns for an arbitrary Markov kernel on a countable state space.
The finite-window argument generalizes the one for uniform steps in
RecurrenceWalk. It uses the trajectory law, not a formal power series. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Preorder
open scoped ENNReal Topology Classical

namespace BRW.Merged.Markov
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
variable (P : Kernel V V) [IsMarkovKernel P] (o : V)

def transition (n : ℕ) : Kernel (↥(Iic n) → V) V :=
  P.comap (fun h ↦ h ⟨n, mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (X := fun _ : ↥(Iic n) => V) _)

instance (n : ℕ) : IsMarkovKernel (transition P n) := by
  unfold transition
  infer_instance

def law : Measure (ℕ → V) :=
  Kernel.trajMeasure (X := fun _ ↦ V) (Measure.dirac o) (transition P)

instance : IsProbabilityMeasure (law P o) := by
  unfold law
  infer_instance

def returns (o : V) : Set (ℕ → V) := {w | ∃ i : ℕ, w (i+1) = o}

omit [Countable V] in
theorem measurable_returns : MeasurableSet (returns o) := by
  simp only [returns, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurable_pi_apply (X := fun _ : ℕ ↦ V)
    (i+1) (measurableSet_singleton _)

omit [Countable V] in
theorem start_map :
    (law P o).map (fun w ↦ w 0) = Measure.dirac o := by
  let ev (h : ↥(Iic (0 : ℕ)) → V) := h ⟨0, mem_Iic.mpr le_rfl⟩
  have hev : Measurable ev := measurable_pi_apply _
  change (law P o).map (ev ∘ frestrictLe 0) = _
  rw [← Measure.map_map hev (measurable_frestrictLe 0), law, Kernel.trajMeasure,
    Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self]
  simp [Measure.map_dirac, hev, ev]

private theorem integrate_step (t : ℕ) (g : (↥(Iic t) → V) → ℝ≥0∞) (f : V → ℝ≥0∞) :
    (∫⁻ w, g (frestrictLe t w) * f (w (t+1)) ∂law P o) =
      ∫⁻ w, g (frestrictLe t w) * (∫⁻ y, f y ∂P (w t)) ∂law P o := by
  let F (z : (↥(Iic t) → V) × V) := g z.1 * f z.2
  have hg : Measurable g := measurable_of_countable _
  have hf : Measurable f := measurable_of_countable _
  have hF : Measurable F := (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  let μ := law P o
  have hm := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => V) (μ₀ := Measure.dirac o) (κ := transition P) (a := t)
  change (μ.map (frestrictLe t)) ⊗ₘ transition P t =
    μ.map (fun w => (frestrictLe t w, w (t+1))) at hm
  have he := congrArg (fun ν => ∫⁻ z, F z ∂ν) hm
  rw [Measure.lintegral_compProd hF,
    lintegral_map hF (by fun_prop)] at he
  simp only [F, lintegral_const_mul _ hf] at he
  rw [lintegral_map (measurable_of_countable _) (measurable_frestrictLe t)] at he
  exact he.symm

/-- A visit at time n with no return during the next k steps. -/
def window (n k : ℕ) : Set (ℕ → V) :=
  {w | w n = o ∧ ∀ i < k, w (n+i+1) ≠ o}

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
private theorem window_history (n k : ℕ) :
    ∃ s : Set (↥(Iic (n+k)) → V), window o n k = frestrictLe (n+k) ⁻¹' s := by
  refine ⟨{h | h ⟨n, mem_Iic.mpr (by omega)⟩ = o ∧
    ∀ (i : ℕ) (hi : i < k), h ⟨n+i+1, mem_Iic.mpr (by omega)⟩ ≠ o}, ?_⟩
  rfl

private theorem window_meas (n k : ℕ) : MeasurableSet (window o n k) := by
  obtain ⟨s, hs⟩ := window_history o n k
  rw [hs]
  exact measurable_frestrictLe _ s.to_countable.measurableSet

def avoidStep (f : V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  ∫⁻ y, (if y = o then 0 else f y) ∂P x

private theorem window_succ (n k : ℕ) (f : V → ℝ≥0∞) :
    (∫⁻ w in window o n (k+1), f (w (n+(k+1))) ∂law P o) =
      ∫⁻ w in window o n k, avoidStep P o f (w (n+k)) ∂law P o := by
  obtain ⟨s, hs⟩ := window_history o n k
  let g := s.indicator (fun _ => (1 : ℝ≥0∞))
  let f' (x : V) : ℝ≥0∞ := if x = o then 0 else f x
  have hg (w : ℕ → V) : frestrictLe (n+k) w ∈ s ↔ w ∈ window o n k := by rw [hs]; rfl
  have hwin (w : ℕ → V) : w ∈ window o n (k+1) ↔ w ∈ window o n k ∧ w (n+k+1) ≠ o := by
    constructor
    · exact fun ⟨h, hs'⟩ => ⟨⟨h, fun i hi => hs' i (by omega)⟩, hs' k (by omega)⟩
    · rintro ⟨⟨h, hs'⟩, hk⟩
      refine ⟨h, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact hs' i hlt
      · exact hk
  rw [← lintegral_indicator (window_meas o n (k+1)), ← lintegral_indicator (window_meas o n k)]
  convert integrate_step P o (n+k) g f' using 1
  · apply lintegral_congr
    intro w
    by_cases h : w ∈ window o n k <;> by_cases h' : w (n+k+1) = o <;>
      simp [g, f', hg, hwin, h, h', ← Nat.add_assoc]
  · apply lintegral_congr
    intro w
    by_cases h : w ∈ window o n k <;>
      simp [g, f', hg, h, avoidStep]

def visit (n : ℕ) : Set (ℕ → V) := {w | w n = o}

omit [Countable V] in
private theorem visit_meas (n : ℕ) : MeasurableSet (visit o n) :=
  measurable_pi_apply (X := fun _ : ℕ => V) n (measurableSet_singleton o)

private theorem window_integral (n k : ℕ) (f : V → ℝ≥0∞) :
    (∫⁻ w in window o n k, f (w (n+k)) ∂law P o) =
      law P o (visit o n) * ((avoidStep P o)^[k] f) o := by
  induction k generalizing f with
  | zero =>
    have hs := visit_meas o n
    have hw : window o n 0 = visit o n := by ext w; simp [window, visit]
    rw [hw, Nat.add_zero, Function.iterate_zero, id_eq]
    calc
      _ = ∫⁻ _ in visit o n, f o ∂law P o := by
        apply setLIntegral_congr_fun hs
        exact fun w hw => congrArg f hw
      _ = _ := by simp [mul_comm]
  | succ k ih =>
    rw [window_succ, ih, Function.iterate_succ_apply]

def lastVisit (n : ℕ) : Set (ℕ → V) := ⋂ k, window o n k

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem mem_lastVisit {w : ℕ → V} {n : ℕ} :
    w ∈ lastVisit o n ↔ w n = o ∧ ∀ i, w (n+i+1) ≠ o := by
  constructor
  · intro hw
    have h := Set.mem_iInter.mp hw
    exact ⟨(h 0).1, fun i => (h (i+1)).2 i (by omega)⟩
  · rintro ⟨h, h'⟩
    exact Set.mem_iInter.mpr fun _ => ⟨h, fun i _ => h' i⟩

theorem window_limit (n : ℕ) :
    Tendsto (fun k => law P o (window o n k)) atTop (𝓝 (law P o (lastVisit o n))) :=
  tendsto_measure_iInter_atTop (fun k => (window_meas o n k).nullMeasurableSet)
    (fun _ _ h _ hw => ⟨hw.1, fun i hi => hw.2 i (hi.trans_le h)⟩)
    ⟨0, measure_ne_top _ _⟩


omit [Countable V] in
theorem start : law P o {w | w 0 = o} = 1 := by
  have h := congrArg (fun ν : Measure V ↦ ν {o}) (start_map P o)
  simpa [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    Set.preimage, Measure.dirac_apply'] using h

omit [Countable V] in
theorem lastVisit_zero : law P o (lastVisit o 0) = law P o (returns o)ᶜ := by
  apply measure_congr
  have h := (mem_ae_iff_prob_eq_one (visit_meas o 0)).mpr (start P o)
  filter_upwards [h] with w hw
  change w 0 = o at hw
  simp [mem_lastVisit, returns, hw]

theorem window_prob (n k : ℕ) :
    law P o (window o n k) = law P o (visit o n) * ((avoidStep P o)^[k] 1) o := by
  simpa only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ] using
    window_integral P o n k (1 : V → ℝ≥0∞)

/-- The probability of avoiding the starting vertex for k subsequent
steps tends to the probability of never returning. -/
theorem escape_limit :
    Tendsto (fun k ↦ ((avoidStep P o)^[k] 1) o) atTop (𝓝 (law P o (returns o)ᶜ)) := by
  rw [← lastVisit_zero]
  apply (window_limit P o 0).congr
  intro k
  rw [window_prob, show law P o (visit o 0) = 1 from start P o, one_mul]

theorem lastVisit_mass (n : ℕ) :
    law P o (lastVisit o n) = law P o (visit o n) * law P o (returns o)ᶜ :=
  tendsto_nhds_unique (window_limit P o n)
    ((ENNReal.Tendsto.const_mul (a := law P o (visit o n)) (escape_limit P o)
      (Or.inr (measure_ne_top _ _))).congr fun k ↦ (window_prob P o n k).symm)

/-- The recurrence convention using the first positive return agrees with
the probability-one convention using arbitrarily late returns. -/
theorem return_one_iff :
    law P o (returns o) = 1 ↔ law P o (returnsInfinitelyOften o) = 1 := by
  constructor
  · intro h
    have hz : law P o (returns o)ᶜ = 0 := by rw [prob_compl_eq_one_sub (measurable_returns o), h, tsub_self]
    have hnull : law P o (⋃ n, lastVisit o n) = 0 := by
      rw [measure_iUnion_null_iff]
      exact fun n ↦ by rw [lastVisit_mass, hz, mul_zero]
    have hv := (mem_ae_iff_prob_eq_one (visit_meas o 0)).mpr (start P o)
    apply (mem_ae_iff_prob_eq_one (measurableSet_returnsInfinitelyOften o)).mp
    have hno : (⋃ n, lastVisit o n)ᶜ ∈ ae (law P o) := mem_ae_iff.mpr (by simpa using hnull)
    filter_upwards [hv, hno] with w hstart hlast
    intro n
    by_contra! h
    let I := (range (n+1)).filter (fun i => w i = o)
    have hI : I.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), hstart⟩⟩
    let j := I.max' hI
    have hj := mem_filter.mp (I.max'_mem hI)
    apply hlast (Set.mem_iUnion.mpr ⟨j, (mem_lastVisit o).mpr ⟨hj.2, ?_⟩⟩)
    intro i he
    by_cases hn : n ≤ j+i+1
    · exact h _ hn he
    · have hi : j+i+1 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩
      have hle : j+i+1 ≤ j := I.le_max' _ hi
      omega
  · intro h
    refine le_antisymm prob_le_one (h.ge.trans (measure_mono ?_))
    intro w hw
    obtain ⟨m,hm,he⟩ := hw 1
    exact ⟨m-1, by rwa [Nat.sub_add_cancel hm]⟩

/-- Specialization to the walk on a simple graph, with each neighbor
listed only once. -/
theorem simple_return_one_iff (N : V → Finset V) :
    walkLaw N o (returns o) = 1 ↔ walkLaw N o (returnsInfinitelyOften o) = 1 :=
  return_one_iff (neighborKernel N) o

end BRW.Merged.Markov
