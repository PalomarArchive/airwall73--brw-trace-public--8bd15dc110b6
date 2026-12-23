module

public import BRW.RecurrenceEnergy
public import BRW.RecurrenceWalk
public import BRW.RecurrenceColonyGeometry
public import BRW.RecurrenceExchange

@[expose] public section

/-! Pull back finite root-one test voltages through the contraction, the choice
of representatives, and the reattachment of the pendant leaves. -/

noncomputable section
open MeasureTheory LatticeProb LatticeProb.Network LatticeProb.Graph
open scoped ENNReal Classical

namespace BRW.Recurrence

variable {d : ℕ} [NeZero d] {Ω : Type*} (D : RecurrenceRayData Ω)
    (z : Ω) (y : Site d) (ω : SpatialSample d)
    (P : Colonies.TraceProjection y ω (D.tail z) (D.head z) (D.root z))

omit [NeZero d] in
/-- The library's ordered energy counts each labelled multigraph edge at most
twice after pullback. Collapsed arcs have zero voltage drop. -/
theorem pullback_energy_le (f : ℕ → ℝ) (S : Finset (visitedSites y ω)) :
    ENNReal.ofReal (energyOn (spatialTrace y ω) (unitCond (spatialTrace y ω)) S (f ∘ P.vertex)) ≤
      2 * D.energy z f := by
  let V := visitedSites y ω
  let G := spatialTrace y ω
  let T : Set (V × V) := {a | G.Adj a.1 a.2 ∧ P.vertex a.1 ≠ P.vertex a.2}
  let q (a : V × V) := ENNReal.ofReal ((f (P.vertex a.1) - f (P.vertex a.2)) ^ 2)
  let c (e : ℕ × Bool) := ENNReal.ofReal ((f (D.tail z e.1) - f (D.head z e.1)) ^ 2)
  have hedge (a : T) : q a.val = c (P.edge a) := by
    have he := P.ends a
    split at he
    all_goals
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      simp only [q, c, he₁, he₂]
    congr 1
    ring
  have hsum : (∑' a : V × V, T.indicator q a) ≤ 2 * D.energy z f := calc
    _ = ∑' a : T, q a.val := (_root_.tsum_subtype T q).symm
    _ = ∑' a : T, c (P.edge a) := tsum_congr hedge
    _ ≤ ∑' e, c e := ENNReal.tsum_comp_le_tsum_of_injective P.edge.injective c
    _ = 2 * D.energy z f := by
      rw [ENNReal.tsum_prod']
      simp [c, RecurrenceRayData.energy, tsum_fintype, two_mul, ENNReal.tsum_add]
  refine le_trans ?_ hsum
  rw [ENNReal.tsum_prod', energyOn_eq_sum,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg (fun v _ =>
      mul_nonneg (isCond_unitCond.nonneg x v) (sq_nonneg _)))]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (ENNReal.sum_le_tsum S)
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => mul_nonneg (isCond_unitCond.nonneg x v) (sq_nonneg _))]
  refine le_trans (Finset.sum_le_sum fun v hv => ?_) (ENNReal.sum_le_tsum (G.neighborFinset x))
  have ha : (spatialTrace y ω).Adj x v := (G.mem_neighborFinset x v).mp hv
  by_cases he : P.vertex x = P.vertex v
  · simp [he]
  · have hm : (x,v) ∈ T := ⟨ha, he⟩
    simp only [Set.indicator_of_mem hm, q, Function.comp_apply, unitCond, ite_eq_left ha, one_mul, le_refl]

include P

omit [NeZero d] in
theorem trace_no_energyLowerBound_of_resistance_top (hR : D.resistance z = ∞) :
    ¬ RootEnergyLowerBound (spatialTrace y ω) (traceRoot y ω) := by
  rintro ⟨ε, hε, htest⟩
  have hcap : D.capacity z = 0 := ENNReal.inv_eq_top.mp hR
  have hlow : ENNReal.ofReal ε ≤ D.capacity z := by
    apply le_iInf
    intro f
    let φ := f.val ∘ P.vertex
    have hf : (Function.support φ).Finite := by
      refine (f.property.1.biUnion (fun v _ => P.finite_fiber v)).subset ?_
      intro x hx
      exact Set.mem_iUnion.mpr ⟨P.vertex x, Set.mem_iUnion.mpr ⟨hx, rfl⟩⟩
    let C := hf.toFinset
    have h := htest C φ (fun x hx => Function.notMem_support.mp (fun hs => hx (hf.mem_toFinset.mpr hs)))
      (by simp [φ, Function.comp_def, P.root_eq, f.property.2])
    have he := pullback_energy_le D z y ω P f.1 (nbhd (spatialTrace y ω) C)
    have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal ε ≤ 2 * D.energy z f.1 := by
      refine le_trans ?_ he
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp htwo
  rw [hcap] at hlow
  exact (ENNReal.ofReal_pos.mpr hε).not_ge hlow

omit [NeZero d] in
/-- Recurrence for the original BRW trajectory event, on a fixed infinite trace. -/
theorem traceReturnProb_one_of_resistance_top [Infinite (visitedSites y ω)]
    (hR : D.resistance z = ∞) : traceReturnProb y ω = 1 := by
  let G := spatialTrace y ω
  let o := traceRoot y ω
  let N := fun x => G.neighborFinset x
  have hN (x) : (G.neighborFinset x).Nonempty := by
    rw [traceNeighborFinset_eq]; exact traceNeighbors_nonempty y ω x
  have hm (n : ℕ) : walkLaw N o {w | w n = o} = ENNReal.ofReal (heat G n o o) := by
    simpa only [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
      Set.preimage, Set.mem_singleton_iff] using walkLaw_map_singleton_heat G hN o n o
  have hn := trace_no_energyLowerBound_of_resistance_top D z y ω P hR
  have hdiv : (∑' n, walkLaw N o {w | w n = o}) = ∞ := by
    rw [tsum_congr hm]
    by_contra hfin
    apply hn (rootEnergyLowerBound_of_summable G (traceConnected y ω) o ?_)
    simpa only [ENNReal.toReal_ofReal (heat_nonneg ..)] using ENNReal.summable_toReal hfin
  have hz : walkLaw N o {w | w 0 = o} = 1 := by simp [hm, heat]
  simpa only [traceReturnProb, N, G, o, traceNeighborFinset_eq] using
    returnsInfinitelyOften_one_of_visitSum N o hz hdiv

end BRW.Recurrence
