module

public import BRW.MergedIntensity

@[expose] public section

/-! Section 8.1. The conditional current is the difference of conditional
directed counts. For every positive cutoff it is exactly the combination
of uniform unit currents, even on unused physical bonds. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer Simplified.Segment
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {Z : MarkedInput d}
  {p : CriticalOffspring} (r : Regular p hd Z)

def meanSegment (p : CriticalOffspring) (hd : 2 ≤ d) (Z : MarkedInput d) (t : ℕ)
    (e : GammaEdge Z.1) : ℝ :=
  (intensity p hd Z t {positiveBond Z e}).toReal - (intensity p hd Z t {negativeBond Z e}).toReal

theorem Regular.mean_eq (t : ℕ) :
    meanSegment p hd Z t = (gammaNet Z.1 r.localFinite).combination (r.candidates t)
      (alpha hd Z (posterior p hd Z)) := by
  funext e
  rw [meanSegment,(r.intensity_formula t _).2.2,(r.intensity_formula t _).2.2,
    ← sum_sub_distrib,Network.combination]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← mul_sub,cutCurrent_eq hd Z r.localFinite r.names]

theorem Network.flux_combination {V E : Type*} (G : Network V E)
    (S : Finset (Finset V)) (a : Finset V → ℝ) (B : Finset V) :
    G.flux B (G.combination S a) = ∑ A ∈ S, a A * G.flux B (G.cutCurrent A) := by
  simp only [flux,combination,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem Regular.flux_eq (t : ℕ) (B : Finset (Colon Z.1)) :
    (gammaNet Z.1 r.localFinite).flux B (meanSegment p hd Z t) =
      (intensity p hd Z t (tailIn (namedSide Z B))).toReal -
      (intensity p hd Z t (headIn (namedSide Z B))).toReal := by
  rw [r.mean_eq,Network.flux_combination,(r.intensity_formula t _).2.2,
    (r.intensity_formula t _).2.2,← sum_sub_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← mul_sub,flux_cut_eq hd Z r.localFinite r.names]

theorem count_ne_top (g : Good hd Z) (t : ℕ) (U : Set (Directed d)) :
    directedCount hd t U Z ≠ ⊤ := by
  rw [directedCount_eq g]
  exact ENNReal.sum_ne_top.mpr fun n _ ↦ by unfold weightOf; split <;> simp

theorem count_real (g : Good hd Z) (t : ℕ) (U : Set (Directed d)) :
    (directedCount hd t U Z).toReal = ∑ n ∈ (g.cuts t).toFinset, realWeight U (namedRayBond Z n) := by
  rw [directedCount_eq g, ENNReal.toReal_sum (fun n _ ↦ by unfold weightOf; split <;> simp)]
  exact sum_congr rfl fun n _ ↦ by simp [weightOf,realWeight,apply_ite ENNReal.toReal]

theorem count_le (g : Good hd Z) (t : ℕ) {B : Set Name}
    (hB : Uncrossed (sampledObservation hd Z) B) :
    directedCount hd t (tailIn B) Z ≤ 1 + directedCount hd t (headIn B) Z := by
  rw [← ENNReal.toReal_le_toReal (count_ne_top g t _)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,count_ne_top g t _⟩),
    ENNReal.toReal_add ENNReal.one_ne_top (count_ne_top g t _), ENNReal.toReal_one,
    ← sub_le_iff_le_add, count_real g,count_real g,← sum_sub_distrib]
  exact selected_flux_le hd Z t (g.cuts t) g.sides hB

theorem Regular.flux_le (t : ℕ) (B : Finset (Colon Z.1)) (hB : B ∈ r.candidates t) :
    (gammaNet Z.1 r.localFinite).flux B (meanSegment p hd Z t) ≤ 1 := by
  let I := intensity p hd Z t
  let B' := namedSide Z B
  have hs : I (tailIn B') ≤ 1 + I (headIn B') := by
    calc
      _ ≤ ∫⁻ W, 1 + directedCount hd t (headIn B') W ∂posterior p hd Z := by
        apply lintegral_mono_ae
        filter_upwards [r.fibre] with W hW
        apply count_le hW.1
        rw [hW.2]
        exact (r.conditions hB).2.2.1
      _ = _ := by
        rw [lintegral_add_right' _ (r.intensity_formula t _).1,lintegral_const,measure_univ,mul_one]
        rfl
  have hf : I (headIn B') ≠ ⊤ := (r.intensity_formula t _).2.1
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hf⟩) hs
  rw [ENNReal.toReal_add ENNReal.one_ne_top hf,ENNReal.toReal_one] at he
  rw [r.flux_eq,sub_le_iff_le_add]
  exact he

def truncatedCost (hd : 2 ≤ d) (t : ℕ) (W : MarkedInput d) :=
  retainedSum hd t (fun B ↦ ((namedBoundary (sampledObservation hd W) B).ncard : ℝ≥0∞)⁻¹) W

include r in
theorem Regular.cost_measurable (t : ℕ) :
    AEMeasurable (truncatedCost hd t) (posterior p hd Z) := by
  let f (B) := ((namedBoundary (sampledObservation hd Z) B).ncard : ℝ≥0∞)⁻¹
  apply (r.retained_measurable r.fibre t f).congr
  filter_upwards [r.fibre] with W hW
  rw [truncatedCost,hW.2]

theorem Regular.cost_integral (t : ℕ) :
    (∫⁻ W, truncatedCost hd t W ∂posterior p hd Z) =
      ENNReal.ofReal (∑ A ∈ r.candidates t, alpha hd Z (posterior p hd Z) A /
        (gammaNet Z.1 r.localFinite).kappa A) := by
  let f (B) := ((namedBoundary (sampledObservation hd Z) B).ncard : ℝ≥0∞)⁻¹
  have eq : (∫⁻ W, truncatedCost hd t W ∂posterior p hd Z) =
      ∫⁻ W, retainedSum hd t f W ∂posterior p hd Z := by
    apply lintegral_congr_ae
    filter_upwards [r.fibre] with W hW
    rw [truncatedCost,hW.2]
  have hn (A) (ha : A ∈ r.candidates t) : f (namedSide Z A) ≠ ⊤ := by
    have hf : (namedBoundary (sampledObservation hd Z) (namedSide Z A)).Finite := by
      rw [namedBoundary_eq hd Z r.localFinite r.names]
      exact finite_toSet _
    have hp := (Set.ncard_pos hf).mpr (r.conditions ha).2.2.2
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hp.ne')
  obtain ⟨hfin,hreal⟩ := r.retained_real r.fibre t f hn
  rw [eq,← ENNReal.ofReal_toReal hfin,hreal]
  apply congrArg ENNReal.ofReal
  refine sum_congr rfl fun A _ ↦ ?_
  rw [div_eq_mul_inv,gamma_kappa]
  simp only [f,namedBoundary_card hd Z r.localFinite r.names,ENNReal.toReal_inv,ENNReal.toReal_natCast]

/-- One fibre, one inequality valid for all cutoffs and all flows. -/
theorem Regular.segment (t : ℕ) :
    let G := gammaNet Z.1 r.localFinite
    let c := ∫⁻ W, truncatedCost hd t W ∂posterior p hd Z
    G.energy (meanSegment p hd Z t) ≤ c ∧
    ∀ K, G.UnitFlow (gammaRoot Z.1) K → c ≤ G.energy K := by
  dsimp only
  rw [r.mean_eq,r.cost_integral]
  refine (gammaNet Z.1 r.localFinite).segment _ _ _ (fun A hA ↦ (r.conditions hA).1)
    (fun _ _ ↦ ENNReal.toReal_nonneg) ?_
  intro A hA
  rw [← r.mean_eq]
  exact r.flux_le t A hA

end BRW.Merged
