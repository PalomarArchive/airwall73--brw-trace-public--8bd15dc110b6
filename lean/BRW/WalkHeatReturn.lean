module

public import BRW.Walk
public import LatticeProb.Graph.Reach
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

/-! The time marginals of the Ionescu–Tulcea walk used in `MainStatement`.
The forward equation identifies these marginals with the library heat kernel.
The first Borel–Cantelli lemma then applies on the fixed graph. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb Finset Preorder
open scoped ENNReal Classical

namespace BRW

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

private theorem walkLaw_map_zero (N : V → Finset V) (o : V) :
    (walkLaw N o).map (fun w ↦ w 0) = Measure.dirac o := by
  let ev (h : ↥(Iic (0 : ℕ)) → V) := h ⟨0, mem_Iic.mpr le_rfl⟩
  have hev : Measurable ev := measurable_pi_apply _
  change (walkLaw N o).map (ev ∘ frestrictLe 0) = _
  rw [← Measure.map_map hev (measurable_frestrictLe 0), walkLaw, Kernel.trajMeasure,
    Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self]
  simp [Measure.map_dirac, hev, ev]

private theorem walkLaw_map_succ (N : V → Finset V) (o : V) (n : ℕ) (y : V) :
    ((walkLaw N o).map (fun w ↦ w (n + 1))) {y} =
      ∫⁻ x, neighborKernel N x {y} ∂((walkLaw N o).map (fun w ↦ w n)) := by
  let μ := walkLaw N o
  have hm := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ V) (μ₀ := Measure.dirac o) (κ := walkTransition N) (a := n)
  have hs := congrArg Measure.snd hm
  change ((μ.map (frestrictLe n)) ⊗ₘ walkTransition N n).snd =
    (μ.map (fun w ↦ (frestrictLe n w, w (n + 1)))).snd at hs
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at hs
  change (walkTransition N n) ∘ₘ (μ.map (frestrictLe n)) = μ.map (fun w ↦ w (n + 1)) at hs
  rw [← hs, Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
    lintegral_map ((walkTransition N n).measurable_coe (measurableSet_singleton _))
      (measurable_frestrictLe n),
    lintegral_map ((neighborKernel N).measurable_coe (measurableSet_singleton _))
      (measurable_pi_apply _)]
  rfl

/-- For the graph SRW without isolated vertices, the mass at time `n` is `p_n(o,y)`. -/
theorem walkLaw_map_singleton_heat (G : SimpleGraph V) [G.LocallyFinite]
    (hN : ∀ x, (G.neighborFinset x).Nonempty) (o : V) (n : ℕ) (y : V) :
    ((walkLaw (fun x ↦ G.neighborFinset x) o).map (fun w ↦ w n)) {y} =
      ENNReal.ofReal (Graph.heat G n o y) := by
  classical
  induction n generalizing y with
  | zero =>
    rw [walkLaw_map_zero]
    by_cases h : o = y <;> simp [Graph.heat, h, Measure.dirac_apply']
  | succ n ih =>
    rw [walkLaw_map_succ, lintegral_countable', Graph.heat_forward,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (Graph.heat_nonneg ..) (by positivity))]
    rw [tsum_eq_sum (s := G.neighborFinset y)]
    · apply Finset.sum_congr rfl
      intro x hx
      have hy := (G.mem_neighborFinset x y).2 ((G.mem_neighborFinset y x).1 hx).symm
      change ((neighborStep (fun x ↦ G.neighborFinset x) x).toMeasure {y}) * _ = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        neighborStep_apply_of_mem _ hy, ih, ENNReal.ofReal_div_of_pos (by
          exact_mod_cast (Finset.card_pos.mpr (hN x))), ENNReal.ofReal_natCast]
      simp only [SimpleGraph.card_neighborFinset_eq_degree, div_eq_mul_inv, mul_comm]
    · intro x hx
      have hy : y ∉ G.neighborFinset x := fun h ↦ hx
        ((G.mem_neighborFinset y x).2 ((G.mem_neighborFinset x y).1 h).symm)
      change ((neighborStep (fun x ↦ G.neighborFinset x) x).toMeasure {y}) * _ = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        neighborStep, dite_eq_left (hN x), PMF.uniformOfFinset_apply_of_notMem _ hy, zero_mul]

/-- Summability of the diagonal heat kernel rules out infinitely many visits
on the actual trajectory measure used to define `traceReturnProb`. -/
theorem returnsInfinitelyOften_null_of_summable (G : SimpleGraph V) [G.LocallyFinite]
    (hN : ∀ x, (G.neighborFinset x).Nonempty) (o : V)
    (h : Summable (fun n ↦ Graph.heat G n o o)) :
    walkLaw (fun x ↦ G.neighborFinset x) o (returnsInfinitelyOften o) = 0 := by
  have hm (n : ℕ) : walkLaw (fun x ↦ G.neighborFinset x) o {w | w n = o} =
      ENNReal.ofReal (Graph.heat G n o o) := by
    simpa [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
      Set.preimage, Set.mem_singleton_iff] using
      walkLaw_map_singleton_heat G hN o n o
  simpa only [returnsInfinitelyOften, Filter.frequently_atTop] using
    (measure_setOfPred_frequently_eq_zero (μ := walkLaw (fun x ↦ G.neighborFinset x) o)
      (p := fun n w ↦ w n = o) (by simp_rw [hm]; exact h.tsum_ofReal_ne_top))

end BRW
