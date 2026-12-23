module

public import BRW.WalkHeatReturn

@[expose] public section

/-! The last-exit decomposition for the actual path measure in the main statement.
If the sum of its one-time return probabilities is infinite, the probability of
escaping the root forever after any particular visit vanishes. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Preorder LatticeProb
open scoped ENNReal Topology Classical

namespace BRW.Recurrence

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
variable (N : V → Finset V) (o : V)

private theorem integrate_step (t : ℕ) (g : (↥(Iic t) → V) → ℝ≥0∞) (f : V → ℝ≥0∞) :
    (∫⁻ w, g (frestrictLe t w) * f (w (t+1)) ∂walkLaw N o) =
      ∫⁻ w, g (frestrictLe t w) * (∫⁻ y, f y ∂neighborKernel N (w t)) ∂walkLaw N o := by
  let F (z : (↥(Iic t) → V) × V) := g z.1 * f z.2
  have hg : Measurable g := measurable_of_countable _
  have hf : Measurable f := measurable_of_countable _
  have hF : Measurable F := (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  let μ := walkLaw N o
  have hm := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => V) (μ₀ := Measure.dirac o) (κ := walkTransition N) (a := t)
  change (μ.map (frestrictLe t)) ⊗ₘ walkTransition N t =
    μ.map (fun w => (frestrictLe t w, w (t+1))) at hm
  have he := congrArg (fun ν => ∫⁻ z, F z ∂ν) hm
  rw [Measure.lintegral_compProd hF,
    lintegral_map hF (by fun_prop)] at he
  simp only [F, lintegral_const_mul _ hf] at he
  rw [lintegral_map (measurable_of_countable _) (measurable_frestrictLe t)] at he
  exact he.symm

/-- A visit at time n with no return during the next k steps. -/
private def window (n k : ℕ) : Set (ℕ → V) :=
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

private def avoidStep (f : V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  ∫⁻ y, (if y = o then 0 else f y) ∂neighborKernel N x

private theorem window_succ (n k : ℕ) (f : V → ℝ≥0∞) :
    (∫⁻ w in window o n (k+1), f (w (n+(k+1))) ∂walkLaw N o) =
      ∫⁻ w in window o n k, avoidStep N o f (w (n+k)) ∂walkLaw N o := by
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
  convert integrate_step N o (n+k) g f' using 1
  · apply lintegral_congr
    intro w
    by_cases h : w ∈ window o n k <;> by_cases h' : w (n+k+1) = o <;>
      simp [g, f', hg, hwin, h, h', ← Nat.add_assoc]
  · apply lintegral_congr
    intro w
    by_cases h : w ∈ window o n k <;>
      simp [g, f', hg, h, avoidStep]

private def visit (n : ℕ) : Set (ℕ → V) := {w | w n = o}

omit [Countable V] in
private theorem visit_meas (n : ℕ) : MeasurableSet (visit o n) :=
  measurable_pi_apply (X := fun _ : ℕ => V) n (measurableSet_singleton o)

private theorem window_integral (n k : ℕ) (f : V → ℝ≥0∞) :
    (∫⁻ w in window o n k, f (w (n+k)) ∂walkLaw N o) =
      walkLaw N o (visit o n) * ((avoidStep N o)^[k] f) o := by
  induction k generalizing f with
  | zero =>
    have hs := visit_meas o n
    have hw : window o n 0 = visit o n := by ext w; simp [window, visit]
    rw [hw, Nat.add_zero, Function.iterate_zero, id_eq]
    calc
      _ = ∫⁻ _ in visit o n, f o ∂walkLaw N o := by
        apply setLIntegral_congr_fun hs
        exact fun w hw => congrArg f hw
      _ = _ := by simp [mul_comm]
  | succ k ih =>
    rw [window_succ, ih, Function.iterate_succ_apply]

private def lastVisit (n : ℕ) : Set (ℕ → V) := ⋂ k, window o n k

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
private theorem mem_lastVisit {w : ℕ → V} {n : ℕ} :
    w ∈ lastVisit o n ↔ w n = o ∧ ∀ i, w (n+i+1) ≠ o := by
  constructor
  · intro hw
    have h := Set.mem_iInter.mp hw
    exact ⟨(h 0).1, fun i => (h (i+1)).2 i (by omega)⟩
  · rintro ⟨h, h'⟩
    exact Set.mem_iInter.mpr fun _ => ⟨h, fun i _ => h' i⟩

private theorem window_limit (n : ℕ) :
    Tendsto (fun k => walkLaw N o (window o n k)) atTop (𝓝 (walkLaw N o (lastVisit o n))) :=
  tendsto_measure_iInter_atTop (fun k => (window_meas o n k).nullMeasurableSet)
    (fun _ _ h _ hw => ⟨hw.1, fun i hi => hw.2 i (hi.trans_le h)⟩)
    ⟨0, measure_ne_top _ _⟩

private theorem lastVisit_mass (hz : walkLaw N o (visit o 0) = 1) (n : ℕ) :
    walkLaw N o (lastVisit o n) = walkLaw N o (visit o n) * walkLaw N o (lastVisit o 0) := by
  have h (k : ℕ) : walkLaw N o (window o n k) =
      walkLaw N o (visit o n) * walkLaw N o (window o 0 k) := by
    have hn := window_integral N o n k (fun _ => 1)
    have h0 := window_integral N o 0 k (fun _ => 1)
    simpa [hz] using hn.trans (congrArg (walkLaw N o (visit o n) * ·) (by simpa [hz] using h0.symm))
  exact tendsto_nhds_unique (window_limit N o n)
    ((ENNReal.Tendsto.const_mul (a := walkLaw N o (visit o n)) (window_limit N o 0)
      (Or.inr (measure_ne_top _ _))).congr fun k => (h k).symm)

theorem returnsInfinitelyOften_one_of_visitSum (hz : walkLaw N o {w | w 0 = o} = 1)
    (hdiv : (∑' n, walkLaw N o {w | w n = o}) = ∞) :
    walkLaw N o (returnsInfinitelyOften o) = 1 := by
  let μ := walkLaw N o
  have hpair : Pairwise (Function.onFun Disjoint (lastVisit o)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    obtain ⟨hi, hni⟩ := (mem_lastVisit o).mp hi
    obtain ⟨hj, hnj⟩ := (mem_lastVisit o).mp hj
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hni (j-i-1) (by rwa [show i+(j-i-1)+1=j by omega])
    · exact hnj (i-j-1) (by rwa [show j+(i-j-1)+1=i by omega])
  have hsum := measure_iUnion (μ := μ) hpair (fun n => MeasurableSet.iInter (window_meas o n))
  have hzero : μ (lastVisit o 0) = 0 := by
    by_contra hn
    change μ (⋃ n, lastVisit o n) = ∑' n, walkLaw N o (lastVisit o n) at hsum
    rw [tsum_congr (lastVisit_mass N o hz)] at hsum
    rw [ENNReal.tsum_mul_right, show (∑' n, walkLaw N o (visit o n)) = ∞ from hdiv,
      ENNReal.top_mul hn] at hsum
    exact measure_ne_top _ _ hsum
  have hnull : μ (⋃ n, lastVisit o n) = 0 := by
    rw [measure_iUnion_null_iff]
    exact fun n => by change walkLaw N o _ = 0; rw [lastVisit_mass N o hz n, hzero, mul_zero]
  have hv : ∀ᵐ w ∂μ, w ∈ visit o 0 := (mem_ae_iff_prob_eq_one (visit_meas o 0)).mpr hz
  apply (mem_ae_iff_prob_eq_one (measurableSet_returnsInfinitelyOften o)).mp
  have hno : (⋃ n, lastVisit o n)ᶜ ∈ ae μ := mem_ae_iff.mpr (by simpa using hnull)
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

end BRW.Recurrence
