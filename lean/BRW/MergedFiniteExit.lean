module

public import BRW.MergedConnected
public import BRW.MergedFirstStep

@[expose] public section

/-! Escape from every finite set on a connected infinite network.
At a minimum of a harmonic function the values on every incident
edge agree, including in the presence of parallel edges. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Network
open Markov

variable {V E : Type*} (G : Network V E) (h : G.Active)

include h in
theorem average_minimum {v : V → ℝ} {x y : V}
    (hx : v x = G.average v x) (hm : ∀ z, v x ≤ v z) (he : G.Adj x y) :
    v x = v y := by
  obtain ⟨e,he,rfl⟩ := he
  by_contra hne
  have hlt : v x < v (G.other x e) := (hm _).lt_of_ne hne
  have hp := G.volume_pos h x
  have hs : ∑ a ∈ G.inc x, G.c a * v x < ∑ a ∈ G.inc x, G.c a * v (G.other x a) :=
    sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hm _) (G.pos a).le)
      ⟨e,he,mul_lt_mul_of_pos_left hlt (G.pos e)⟩
  rw [← sum_mul] at hs
  have hu : v x < G.average v x := (lt_div_iff₀ hp).mpr ((mul_comm ..).trans_lt hs)
  exact hu.ne hx

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

def hitProb (U A : Set V) (x : V) : ℝ := (law (G.step h) x (before U A 0)).toReal

theorem hitProb_bounds (U A : Set V) (x : V) :
    0 ≤ G.hitProb h U A x ∧ G.hitProb h U A x ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq
    ENNReal.toReal_one⟩

theorem hitProb_out {U A : Set V} {x : V} (hx : x ∉ U) :
    G.hitProb h U A x = if x ∈ A then 1 else 0 := by
  rw [hitProb,before_out _ x hx]
  split <;> simp

theorem hitProb_step {U A : Set V} (ha : Disjoint U A) (x : V) :
    (law (G.step h) x (before U A 1)).toReal = G.average (G.hitProb h U A) x := by
  rw [first_step _ _ ha,G.step_integral,ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (measure_ne_top _ _)),average,sum_div]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (G.pos e).le
    (G.volume_pos h x).le),div_mul_eq_mul_div]
  rfl

theorem hitProb_harmonic {U A : Set V} (ha : Disjoint U A) {x : V} (hx : x ∈ U) :
    G.hitProb h U A x = G.average (G.hitProb h U A) x := by
  rw [← G.hitProb_step h ha x,hitProb,before_zero _ x hx (Set.disjoint_left.mp ha hx)]

theorem leave_finite [Infinite V] (hc : G.Connected) (S : Finset V) (x : V) :
    law (G.step h) x {w | ∃ n, w n ∉ S} = 1 := by
  let U := (S : Set V)
  let f := G.hitProb h U Uᶜ
  have ho (z : V) (hz : z ∉ S) : f z = 1 :=
    (G.hitProb_out h (U := U) (A := Uᶜ) hz).trans (if_pos hz)
  have he (z : V) : f z = 1 := by
    by_contra hz
    have hne : S.Nonempty := ⟨z,of_not_not fun hn ↦ hz (ho z hn)⟩
    obtain ⟨a,ha,hm⟩ := exists_min_image S f hne
    have hlt : f a < 1 := (hm z (of_not_not fun hn ↦ hz (ho z hn))).trans_lt
      ((G.hitProb_bounds h U Uᶜ z).2.lt_of_ne hz)
    have hm' (b : V) : f a ≤ f b := by
      by_cases hb : b ∈ S
      · exact hm b hb
      · exact hlt.le.trans_eq (ho b hb).symm
    have heq (y : V) (hr : Relation.ReflTransGen G.Adj a y) : f a = f y := by
      induction hr with
      | refl => rfl
      | @tail b c _ hbc ih =>
        have hb : b ∈ U := of_not_not fun hn ↦ hlt.ne (ih.trans (ho b hn))
        exact ih.trans (G.average_minimum h
          (G.hitProb_harmonic h disjoint_compl_right hb)
          (fun r ↦ ih.symm.le.trans (hm' r)) hbc)
    obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset S
    exact hlt.ne ((heq b (hc a b)).trans (ho b hb))
  have hs : before U Uᶜ 0 = {w | ∃ n, w n ∉ S} := by
    ext w
    rw [mem_before]
    simp only [Nat.zero_add,Set.mem_ofPred_eq]
    constructor
    · exact fun ⟨i,_,hi⟩ ↦ ⟨i,hi⟩
    · intro hw
      exact ⟨Nat.find hw,fun i hi ↦ of_not_not (Nat.find_min hw hi),Nat.find_spec hw⟩
  rw [← hs,← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (congrArg ENNReal.ofReal (he x)).trans ENNReal.ofReal_one

end BRW.Merged.Network
