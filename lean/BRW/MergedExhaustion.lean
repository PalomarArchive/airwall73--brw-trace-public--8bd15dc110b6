module

public import BRW.MergedFiniteCapacity

@[expose] public section

/-! Spatial exhaustion in Lemma 2.1. Applies to any increasing exhaustion
by finite vertex sets. We obtain convergence of the entire sequence. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Classical Topology

namespace BRW.Merged.Network
open Markov

variable {V E : Type*}
structure Exhausts (S : ℕ → Finset V) (o : V) : Prop where
  root : ∀ n, o ∈ S n
  mono : Monotone S
  cover : ∀ x, ∃ n, x ∈ S n

variable {o : V} {S : ℕ → Finset V}

theorem Exhausts.eventually (hS : Exhausts S o) (x : V) :
    ∀ᶠ n in atTop, x ∈ S n := by
  obtain ⟨m,hm⟩ := hS.cover x
  exact (eventually_ge_atTop m).mono fun n hn ↦ hS.mono hn hm

theorem Exhausts.bef_mono (hS : Exhausts S o) (j : ℕ) :
    Monotone (fun n ↦ before (interiorOf (S n) o) {o} j) := by
  intro a b hab w hw
  obtain ⟨k,hk,hk'⟩ := mem_before.mp hw
  exact mem_before.mpr ⟨k,fun i hi ↦ ⟨hS.mono hab (hk i hi).1,(hk i hi).2⟩,hk'⟩

theorem Exhausts.bef_union (hS : Exhausts S o) (j : ℕ) :
    (⋃ n, before (interiorOf (S n) o) {o} j) = {w | ∃ k, w (j+k) = o} := by
  ext w
  constructor
  · intro hw
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hw
    obtain ⟨k,_,hk⟩ := mem_before.mp hn
    exact ⟨k,hk⟩
  · intro hw
    change ∃ k, w (j+k) = o at hw
    have he : ∀ᶠ n in atTop, ∀ i ∈ range (Nat.find hw), w (j+i) ∈ S n :=
      (eventually_all_finset _).mpr fun i _ ↦ hS.eventually _
    obtain ⟨n,hn⟩ := he.exists
    exact Set.mem_iUnion.mpr ⟨n,mem_before.mpr ⟨Nat.find hw,
      fun i hi ↦ ⟨hn i (mem_range.mpr hi),Nat.find_min hw hi⟩,Nat.find_spec hw⟩⟩

variable (G : Network V E) [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
variable (h : G.Active)

def escapeCapacity (o : V) :=
  G.volume o * (law (G.step h) o).real (returns o)ᶜ

def hitRoot (o x : V) :=
  (law (G.step h) x).real {w | ∃ k, w k = o}

theorem killed_limit (hS : Exhausts S o) (x : V) :
    Tendsto (fun n ↦ G.killed h (S n) o x) atTop (𝓝 (G.hitRoot h o x)) := by
  have he := tendsto_measure_iUnion_atTop (μ := law (G.step h) x) (hS.bef_mono 0)
  rw [hS.bef_union] at he
  simp only [Nat.zero_add] at he
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp he

theorem escape_decreases (hS : Exhausts S o) :
    Antitone (fun n ↦ G.finiteCapacity h (S n) o) := by
  intro a b hab
  dsimp only
  rw [G.finiteCapacity_eq h,G.finiteCapacity_eq h]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun _ hw ha ↦ hw (hS.bef_mono 1 hab ha)))) (G.volume_pos h o).le

theorem spatial_limit (hS : Exhausts S o) :
    Tendsto (fun n ↦ G.finiteCapacity h (S n) o) atTop (𝓝 (G.escapeCapacity h o)) := by
  have he := tendsto_measure_iUnion_atTop (μ := law (G.step h) o) (hS.bef_mono 1)
  rw [hS.bef_union] at he
  have hr : {w : ℕ → V | ∃ k, w (1+k) = o} = returns o := by
    simp only [returns,Nat.add_comm 1]
  rw [hr] at he
  simp only [G.finiteCapacity_eq h,escapeCapacity,probReal_compl_eq_one_sub (measurable_before ..),
    probReal_compl_eq_one_sub (measurable_returns o)]
  exact (tendsto_const_nhds.sub ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp he)).const_mul _

theorem capacity_positive (ht : G.returnProb h o < 1) : 0 < G.escapeCapacity h o := by
  unfold escapeCapacity
  rw [probReal_compl_eq_one_sub (measurable_returns o),Measure.real]
  have ht' := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr ht
  rw [ENNReal.toReal_one] at ht'
  exact mul_pos (G.volume_pos h o) (sub_pos.mpr ht')

theorem capacity_le_finite (hS : Exhausts S o) (n : ℕ) :
    G.escapeCapacity h o ≤ G.finiteCapacity h (S n) o :=
  le_of_tendsto (G.spatial_limit h hS)
    ((eventually_ge_atTop n).mono fun _ hn ↦ G.escape_decreases h hS hn)

def normalized (S : Finset V) (o : V) (e : E) :=
  G.current (G.killed h S o) e / G.finiteCapacity h S o

def spatialFlow (o : V) (e : E) :=
  G.current (G.hitRoot h o) e / G.escapeCapacity h o

theorem normalized_limit (hS : Exhausts S o) (hp : 0 < G.escapeCapacity h o) (e : E) :
    Tendsto (fun n ↦ G.normalized h (S n) o e) atTop (𝓝 (G.spatialFlow h o e)) :=
  (((G.killed_limit h hS (G.ends e).1).sub (G.killed_limit h hS (G.ends e).2)).const_mul
    (G.c e)).div (G.spatial_limit h hS) hp.ne'

theorem normalized_div {A : Finset V} (hp : 0 < G.finiteCapacity h A o) {x : V} (hx : x ∈ A) :
    G.div (G.normalized h A o) x = if x = o then 1 else 0 := by
  have he : G.div (G.normalized h A o) x =
      G.div (G.current (G.killed h A o)) x / G.finiteCapacity h A o := by
    simp only [div,Simplified.Segment.vertexDivergence,normalized,div_mul_eq_mul_div,sum_div]
  rw [he]
  by_cases hn : x = o
  · rw [if_pos hn,hn]; exact div_self hp.ne'
  · rw [if_neg hn,G.killed_harmonic h hx hn,zero_div]

theorem spatialFlow_unit (hS : Exhausts S o) (hp : 0 < G.escapeCapacity h o) :
    G.UnitFlow o (G.spatialFlow h o) := by
  intro x
  have he : Tendsto (fun n ↦ G.div (G.normalized h (S n) o) x) atTop
      (𝓝 (G.div (G.spatialFlow h o) x)) :=
    tendsto_finsetSum _ fun e _ ↦ (G.normalized_limit h hS hp e).mul_const _
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr' ((hS.eventually x).mono fun n hn ↦
    (G.normalized_div h (hp.trans_le (G.capacity_le_finite h hS n)) hn).symm))

end BRW.Merged.Network
