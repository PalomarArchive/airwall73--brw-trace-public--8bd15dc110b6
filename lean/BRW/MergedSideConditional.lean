module

public import BRW.MergedSideSelection

@[expose] public section

/-! The conditional statement underlying the paragraph after (7.4).
A single exceptional set for all finite named sides and all subsets
of the directed boundary, including a posterior choice of one edge. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Merged.Sides
open Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {p : CriticalOffspring} {Z : MarkedInput d}

theorem conditional (r : Regular p hd Z) (hx : Exchange p hd Z)
    (B : Set Name) (hb : B.Finite) (U : Set (Directed d)) :
    let ν := posterior p hd Z
    NullMeasurableSet (selected hd B U) ν ∧
    ν (selected hd B U) = ν (occurs hd B) * uniformMass (sampledObservation hd Z) B U := by
  obtain ⟨Q,L,he⟩ := realize r.toGood hb U
  obtain ⟨hm,hi⟩ := hx B.ncard Q L
  have eq := r.fibre.mono fun W h ↦ atom h.1 (he W h.1 h.2)
  have hl : boundedRayMass false hd B.ncard (score Q L) =ᵐ[posterior p hd Z]
      (selected hd B U).indicator (1 : MarkedInput d → ℝ≥0∞) :=
    eq.mono fun _ h ↦ h.1
  have hr : boundedRayMass true hd B.ncard (score Q L) =ᵐ[posterior p hd Z]
      (occurs hd B).indicator (fun _ ↦ uniformMass (sampledObservation hd Z) B U) := by
    filter_upwards [eq,r.fibre] with W h hw
    rw [h.2,hw.2]
  have hn : NullMeasurableSet (selected hd B U) (posterior p hd Z) := by
    have hm' := (hm.congr hl).nullMeasurableSet_preimage (measurableSet_singleton 1)
    have heq : (selected hd B U).indicator (1 : MarkedInput d → ℝ≥0∞) ⁻¹' {1} =
        selected hd B U := by
      ext W
      simp [Set.indicator_apply]
    rwa [heq] at hm'
  refine ⟨hn,?_⟩
  rw [lintegral_congr_ae hl,lintegral_congr_ae hr,lintegral_indicator_one₀ hn,
    lintegral_indicator_const (measurable_occurs hd hb),mul_comm] at hi
  exact hi

theorem single (p : CriticalOffspring) (hd : 2 ≤ d) (h5 : 5 ≤ d) :
    ∀ᵐ Z ∂markedInputLaw p hd, ∀ B : Set Name, B.Finite → ∀ f : Directed d,
      let ν := posterior p hd Z
      let E := namedBoundary (sampledObservation hd Z) B
      ν (selected hd B {f}) = if f ∈ E then ν (occurs hd B) / (E.ncard : ℝ≥0∞) else 0 := by
  filter_upwards [regular_ae p h5 hd,exchange_ae p hd h5] with Z r h B hb f
  dsimp only
  rw [(conditional r h B hb {f}).2,uniformMass]
  split
  · rename_i hf
    rw [tsum_eq_single (⟨f,hf⟩ : namedBoundary (sampledObservation hd Z) B)]
    · simp [weightOf,div_eq_mul_inv]
    intro e he
    have hh : e.val ≠ f := fun eq ↦ he (Subtype.ext eq)
    simp [weightOf,hh]
  · rename_i hf
    have hn (e : namedBoundary (sampledObservation hd Z) B) :
        weightOf {f} e.val = 0 := by
      have hh : e.val ≠ f := fun eq ↦ hf (eq ▸ e.property)
      simp [weightOf,hh]
    simp [hn]

end BRW.Merged.Sides
