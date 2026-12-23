module

public import BRW.MergedWalkTraceRecurrence
public import BRW.MergedFiniteExit
public import BRW.MergedReturnDichotomy

@[expose] public section

/-! Dec23 §1.4, network version. It suffices to assume transience at
the starting vertex. Connectivity gives strict positivity of the
probability of ever reaching that vertex from every other vertex. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace BRW.Merged.WalkTrace
open Markov
variable {V E : Type*} (G : Network V E) [MeasurableSpace V] [MeasurableSingletonClass V]

theorem hit_positive [Countable V] (hc : G.Connected) (h : G.Active) (o x : V) :
    0 < hit (G.step h) o x := by
  let v := G.hitProb h {o}ᶜ {o}
  have ho : v o = 1 := by simp [v,G.hitProb_out h (show o ∉ ({o} : Set V)ᶜ by simp)]
  have hstep (a b : V) (ha : v a = 0) (he : G.Adj a b) : v b = 0 := by
    have hne : a ≠ o := fun h ↦ one_ne_zero (ho.symm.trans (h ▸ ha))
    have hm : ∀ z, v a ≤ v z := by
      rw [ha]
      exact fun z ↦ (G.hitProb_bounds h _ _ z).1
    exact (G.average_minimum h
      (G.hitProb_harmonic h disjoint_compl_left (by simpa using hne)) hm he).symm.trans ha
  by_contra! he
  have hx : v x = 0 := by
    change (hit (G.step h) o x).toReal = 0
    rw [nonpos_iff_eq_zero.mp he,ENNReal.toReal_zero]
  have hz (a) (ha : Relation.ReflTransGen G.Adj x a) : v a = 0 := by
    induction ha with
    | refl => exact hx
    | tail _ hab ih => exact hstep _ _ ih hab
  exact one_ne_zero (ho.symm.trans (hz o (hc x o)))

theorem network_trace [Nontrivial V] (hc : G.Connected) (o : V) :
    letI := G.countable_of_connected hc o
    let h := G.active_of_connected hc
    G.returnProb h o < 1 → ∀ᵐ w ∂law (G.step h) o, Recurrent w := by
  let := G.countable_of_connected hc o
  intro h ht
  have he : Fades (G.step h) o (hit (G.step h) o) :=
    ⟨hit_positive G hc h o,fun _ ↦ prob_le_one,hit_average _ o,
      hit_mean_limit _ _ _ (transient_visits _ _ ht)⟩
  exact he.tests.mono fun _ hw ↦ recurrence hw.1 hw.2

end BRW.Merged.WalkTrace
