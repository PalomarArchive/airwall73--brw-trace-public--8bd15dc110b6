module

public import BRW.MergedLowTrial
public import BRW.MergedLowTight
public import BRW.MergedLowOrdinary
public import BRW.MergedLowDivergence

@[expose] public section

/-! For almost every spine trajectory, the sum of the conditional
probabilities of successful trials is infinite. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal

namespace BRW.Merged.Low

theorem scale_weight {b : ℝ} (hb : 0 < b) (K i : ℕ) (hK : 1 ≤ K) :
    b / (K * (2*K+1:ℝ)) * weight i ≤ b / (↑(K*(i+1)) * H (2*(K*(i+1))+1)) := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hh := H_pos (Nat.succ_pos (2*(K*(i+1))))
  have hh' := H_pos (Nat.succ_pos i)
  have hs : H (2*(K*(i+1))+1) ≤ (2*K+1:ℝ) * H (i+1) := by
    have hl : 2*(K*(i+1))+1 ≤ (2*K+1)*(i+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      omega
    exact (H_mono hl).trans (by simpa using H_scale (2*K+1) (i+1) (by omega))
  rw [weight,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith only [hs]

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

theorem trial_divergence (hd : d ≤ 4) :
    ∀ᵐ r ∂rayLaw d, (∑' i, trialLaw p d (trial (path r i))) = ∞ := by
  let f (i : ℕ) (r : Rays d) := trialLaw p d (trial (path r i))
  have hf (i) : Measurable (f i) :=
    (measurable_of_countable (f := fun z ↦ trialLaw p d (trial z))).comp (measurable_path i)
  apply divergence _ hf
  intro ε hε
  obtain ⟨b,L,hb,hL,h⟩ := diffusive_hit (d := d) p hd
  obtain ⟨K,hK,he⟩ := tight_path (d := d) p L hε
  have hk : 1 ≤ K := hL.trans hK
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  let A := (p.markedLaw.toMeasure available).toReal
  have hA : 0 < A := ENNReal.toReal_pos (available_pos p).ne' (measure_ne_top _ _)
  refine ⟨A * (b / (K * (2*K+1:ℝ))),by positivity,fun i ↦ (measure_mono ?_).trans (he i)⟩
  intro r hr
  by_contra hn
  have hx : dist (path r i) 0 ≤ Real.sqrt (↑(K*(i+1)) : ℝ) := le_of_not_gt hn
  have ht := h (K*(i+1)) (hK.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos i))) (path r i) 0 hx
  simp only [Set.mem_ofPred_eq] at hr
  apply (not_le.mpr hr)
  have hA' : ENNReal.ofReal A = p.markedLaw.toMeasure available :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [mul_assoc,ENNReal.ofReal_mul hA.le,hA']
  exact (mul_le_mul_right ((ENNReal.ofReal_le_ofReal (scale_weight hb K i hk)).trans ht) _).trans
    (trial_le p _)

end BRW.Merged.Low
