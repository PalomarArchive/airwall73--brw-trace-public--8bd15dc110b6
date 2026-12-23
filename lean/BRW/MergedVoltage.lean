module

public import BRW.MergedNetwork
public import BRW.MergedMarkov

@[expose] public section

/-! Conductance walk on a labelled network. We approximate the equilibrium
potential by the probability of hitting the source within n steps. Each
approximant has finite support and nonpositive divergence off the source. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology Classical

namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

/-- A connected infinite network has a nonempty incident list at each site.
The flow test will work under just this condition. -/
def Active := ∀ x, (G.inc x).Nonempty

def other (x : V) (e : E) : V := if (G.ends e).1 = x then (G.ends e).2 else (G.ends e).1

def volume (x : V) : ℝ := ∑ e ∈ G.inc x, G.c e

theorem volume_pos (h : G.Active) (x : V) : 0 < G.volume x :=
  sum_pos (fun e _ ↦ G.pos e) (h x)

def average (f : V → ℝ) (x : V) : ℝ :=
  (∑ e ∈ G.inc x, G.c e * f (G.other x e)) / G.volume x

theorem average_mono (h : G.Active) {f g : V → ℝ} (hfg : f ≤ g) (x : V) :
    G.average f x ≤ G.average g x :=
  div_le_div_of_nonneg_right (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
    (hfg _) (G.pos e).le) (G.volume_pos h x).le

theorem average_const (h : G.Active) (t : ℝ) (x : V) :
    G.average (fun _ ↦ t) x = t := by
  rw [average, ← sum_mul]
  exact mul_div_cancel_left₀ _ (G.volume_pos h x).ne'

theorem average_limit {u : ℕ → V → ℝ} {v : V → ℝ}
    (hu : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) (x : V) :
    Tendsto (fun n ↦ G.average (u n) x) atTop (𝓝 (G.average v x)) :=
  (tendsto_finsetSum _ fun e _ ↦ (hu (G.other x e)).const_mul (G.c e)).div_const _

/-- Truncated hitting probabilities, with a time-zero hit at the source. -/
def voltage (o : V) : ℕ → V → ℝ
  | 0, x => if x = o then 1 else 0
  | n+1, x => if x = o then 1 else G.average (voltage o n) x

@[simp] theorem voltage_source (o : V) (n : ℕ) : G.voltage o n o = 1 := by
  cases n <;> simp [voltage]

theorem voltage_bounds (h : G.Active) (o : V) (n : ℕ) (x : V) :
    0 ≤ G.voltage o n x ∧ G.voltage o n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [voltage]; split <;> norm_num
  | succ n ih =>
    rw [voltage]
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(G.average_const h 0 x).symm.le.trans
        (G.average_mono h (fun z ↦ (ih z).1) x),
        (G.average_mono h (fun z ↦ (ih z).2) x).trans (G.average_const h 1 x).le⟩

theorem voltage_mono (h : G.Active) (o : V) : Monotone (G.voltage o) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro x
    by_cases hx : x = o
    · simp [hx]
    · rw [voltage, ite_eq_right hx]
      exact (G.voltage_bounds h o 1 x).1
  | succ n ih =>
    intro x
    simp only [voltage]
    split
    · exact le_rfl
    · exact G.average_mono h ih x

theorem finite_voltage (o : V) (n : ℕ) :
    ∃ A : Finset V, o ∈ A ∧ ∀ x ∉ A, G.voltage o n x = 0 := by
  induction n with
  | zero => exact ⟨{o}, by simp, fun x hx ↦ by simp_all [voltage]⟩
  | succ n ih =>
    obtain ⟨A,ho,hA⟩ := ih
    let B := insert o (((G.edgesAt A).image fun e ↦ (G.ends e).1) ∪
      (G.edgesAt A).image fun e ↦ (G.ends e).2)
    refine ⟨B, mem_insert_self .., fun x hx ↦ ?_⟩
    have hxo : x ≠ o := fun he ↦ hx (he.symm ▸ mem_insert_self ..)
    rw [voltage, ite_eq_right hxo, average]
    suffices (∑ e ∈ G.inc x, G.c e * G.voltage o n (G.other x e)) = 0 by rw [this, zero_div]
    apply sum_eq_zero
    intro e he
    rw [hA, mul_zero]
    intro hn
    apply hx
    apply mem_insert_of_mem
    by_cases ht : (G.ends e).1 = x
    · rw [other, ite_eq_left ht] at hn
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨e, (G.mem_edgesAt A e).mpr (.inr hn), ht⟩))
    · rw [other, ite_eq_right ht] at hn
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨e, (G.mem_edgesAt A e).mpr (.inl hn), ((G.mem_inc x e).mp he).resolve_left ht⟩))

def potential (o x : V) : ℝ := ⨆ n, G.voltage o n x

theorem voltage_limit (h : G.Active) (o x : V) :
    Tendsto (fun n ↦ G.voltage o n x) atTop (𝓝 (G.potential o x)) :=
  tendsto_atTop_ciSup (fun _ _ hij ↦ G.voltage_mono h o hij x)
    ⟨1, by rintro _ ⟨n,rfl⟩; exact (G.voltage_bounds h o n x).2⟩

@[simp] theorem potential_source (o : V) : G.potential o o = 1 := by simp [potential]

theorem potential_harmonic (h : G.Active) {o x : V} (hx : x ≠ o) :
    G.potential o x = G.average (G.potential o) x := by
  apply tendsto_nhds_unique ((G.voltage_limit h o x).comp (tendsto_add_atTop_nat 1))
  exact (G.average_limit (G.voltage_limit h o) x).congr fun n ↦ by simp [voltage, hx]

section Walk
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

/-- Each incident edge is chosen with probability c(e) divided by the
sum at x. Distinct edges with the same destination contribute additively. -/
def step (_h : G.Active) : Kernel V V :=
  Kernel.ofFunOfCountable fun x ↦
    ∑ e ∈ G.inc x, ENNReal.ofReal (G.c e / G.volume x) • Measure.dirac (G.other x e)

theorem step_integral (h : G.Active) (x : V) (f : V → ℝ≥0∞) :
    (∫⁻ y, f y ∂G.step h x) =
      ∑ e ∈ G.inc x, ENNReal.ofReal (G.c e / G.volume x) * f (G.other x e) := by
  change (∫⁻ y, f y ∂(∑ e ∈ G.inc x, ENNReal.ofReal (G.c e / G.volume x) •
    Measure.dirac (G.other x e))) = _
  rw [lintegral_finsetSum_measure]
  simp [lintegral_smul_measure, smul_eq_mul]

instance (h : G.Active) : IsMarkovKernel (G.step h) := by
  constructor
  intro x
  constructor
  have hp := G.volume_pos h x
  have he := G.step_integral h x (fun _ ↦ 1)
  simp only [lintegral_one, mul_one] at he
  rw [he, ← ENNReal.ofReal_sum_of_nonneg
    (fun e _ ↦ div_nonneg (G.pos e).le hp.le), ← sum_div]
  change ENNReal.ofReal (G.volume x / G.volume x) = 1
  rw [div_self hp.ne', ENNReal.ofReal_one]

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
private theorem average_compl (h : G.Active) (o x : V) (n : ℕ) :
    (∑ e ∈ G.inc x, ENNReal.ofReal (G.c e / G.volume x) *
      ENNReal.ofReal (1 - G.voltage o n (G.other x e))) =
      ENNReal.ofReal (1 - G.average (G.voltage o n) x) := by
  have hp := G.volume_pos h x
  simp_rw [← ENNReal.ofReal_mul (div_nonneg (G.pos _).le hp.le)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦
    mul_nonneg (div_nonneg (G.pos e).le hp.le)
      (sub_nonneg.mpr (G.voltage_bounds h o _ _).2))]
  congr 1
  simp_rw [div_mul_eq_mul_div, mul_sub, mul_one]
  rw [← sum_div, sum_sub_distrib, sub_div, average, show (∑ e ∈ G.inc x, G.c e) = G.volume x
    from rfl, div_self hp.ne']

theorem avoid_voltage (h : G.Active) (o x : V) (n : ℕ) :
    ((Markov.avoidStep (G.step h) o)^[n+1] 1) x =
      ENNReal.ofReal (1 - G.average (G.voltage o n) x) := by
  have point (y : V) : (if y = o then 0 else
      ((Markov.avoidStep (G.step h) o)^[n] 1) y) =
      ENNReal.ofReal (1 - G.voltage o n y) := by
    induction n generalizing y with
    | zero => by_cases hy : y = o <;> simp [voltage, hy]
    | succ n ih =>
      by_cases hy : y = o
      · simp [hy]
      rw [ite_eq_right hy, voltage, ite_eq_right hy, Function.iterate_succ_apply', Markov.avoidStep, G.step_integral]
      simp_rw [ih]
      exact G.average_compl h o y n
  rw [Function.iterate_succ_apply', Markov.avoidStep, G.step_integral]
  simp_rw [point]
  exact G.average_compl h o x n

/-- Probability of a return at some strictly positive time. -/
def returnProb (h : G.Active) (o : V) : ℝ≥0∞ :=
  Markov.law (G.step h) o (Markov.returns o)

theorem escape_probability (h : G.Active) (o : V) :
    1 - G.returnProb h o = ENNReal.ofReal (1 - G.average (G.potential o) o) := by
  have lim := (Markov.escape_limit (G.step h) o).comp (tendsto_add_atTop_nat 1)
  rw [prob_compl_eq_one_sub (Markov.measurable_returns o)] at lim
  exact tendsto_nhds_unique lim
    ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (G.average_limit (G.voltage_limit h o) o))).congr
      fun n ↦ (G.avoid_voltage h o o n).symm)

end Walk
end BRW.Merged.Network
