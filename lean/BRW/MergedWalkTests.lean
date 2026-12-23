module

public import BRW.MergedWalkClip

@[expose] public section

/-! Finite portions of a typical trajectory admit tests of uniformly
bounded energy that equal one on any prescribed finite set. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Classical Topology
namespace BRW.Merged.WalkTrace
open Markov
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  {P : Kernel V V} [IsMarkovKernel P] {o : V} {g : V → ℝ≥0∞}

theorem Fades.estimate (h : Fades P o g) (k : ℕ) :
    (∫⁻ w, variation (clip g k) w ∂law P o) ≤ 4 := by
  have hm : Measurable (variation (capped g k)) := Measurable.tsum (measurable_jump _)
  refine le_trans (lintegral_mono (g := fun w ↦ 4 * variation (capped g k) w) ?_) ?_
  · intro w
    simp only [variation,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun _ ↦ clip_jump ..
  · rw [lintegral_const_mul _ hm]
    exact mul_le_of_le_one_right zero_le ((h.capped_excessive k).mean o)

def Escapes (w : ℕ → V) := ∀ y, ∀ᶠ n in atTop, w n ≠ y

def Tests (w : ℕ → V) := ∃ C : ℝ, 0 < C ∧ ∀ S : Finset V, ∃ f : V → ℝ,
  (∀ x ∈ S, f x = 1) ∧ (∀ᶠ n in atTop, f (w n) = 0) ∧ variation f w ≤ ENNReal.ofReal C

theorem Fades.tests (h : Fades P o g) :
    ∀ᵐ w ∂law P o, Escapes w ∧ Tests w := by
  let D (k : ℕ) := variation (clip g k)
  have hm (k : ℕ) : Measurable (D k) := Measurable.tsum (measurable_jump _)
  have hb : (∫⁻ w, liminf (fun k ↦ D k w) atTop ∂law P o) ≤ 4 :=
    (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le'
      (Eventually.of_forall h.estimate).frequently)
  filter_upwards [ae_lt_top (Measurable.liminf hm) (hb.trans_lt (by norm_num)).ne,
    ae_all_iff.mpr h.small] with w hw hs
  constructor
  · intro x
    obtain ⟨k,hk⟩ := (h.large x).exists
    filter_upwards [hs k] with n hn he
    exact zero_ne_one (hn.symm.trans ((congrArg (clip g k) he).trans hk))
  · obtain ⟨b,hl,hf⟩ := exists_between hw
    refine ⟨b.toReal,ENNReal.toReal_pos ((zero_le.trans_lt hl).ne') hf.ne,fun S ↦ ?_⟩
    have he : ∀ᶠ k in atTop, ∀ x ∈ S, clip g k x = 1 :=
      (eventually_all_finset S).mpr fun x _ ↦ h.large x
    obtain ⟨k,hk,hk'⟩ := ((frequently_lt_of_liminf_lt (h := hl)).and_eventually he).exists
    exact ⟨clip g k,hk',hs k,by rw [ENNReal.ofReal_toReal hf.ne]; exact hk.le⟩

end BRW.Merged.WalkTrace
