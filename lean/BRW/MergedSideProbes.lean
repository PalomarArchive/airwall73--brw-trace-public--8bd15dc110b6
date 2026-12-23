module

public import BRW.MergedIntensity

@[expose] public section

/-! Dec23 §§7.3–8.1. Countably many public questions distinguish any
one finite side inside a finite window. Both hits and misses matter. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Merged.Sides
open Simplified.Dimer
attribute [local instance] publicCutSigma

abbrev Code := Finset (OpenCode Name × Bool)

def fits (Q : Code) (B : Set Name) :=
  ∀ q ∈ Q, (∃ a ∈ B, a ∈ hitRegion q.1) ↔ q.2 = true

theorem distinguish (U B : Set Name) (hf : U.Finite) (hs : B ⊆ U) :
    ∃ Q : Code, ∀ A ⊆ U, fits Q A ↔ A = B := by
  have he (a : Name) := code_on_finite U {a} hf (Set.finite_singleton _)
  choose L hL using he
  let f (a : Name) := (L a,decide (a ∈ B))
  refine ⟨hf.toFinset.image f,fun A hA ↦ ?_⟩
  have htest (a : Name) : (∃ b ∈ A, b ∈ hitRegion (L a)) ↔ a ∈ A := by
    constructor
    · rintro ⟨b,hb,h⟩
      exact ((hL a b (hA hb)).mp h : b = a) ▸ hb
    · exact fun h ↦ ⟨a,h,(hL a a (hA h)).mpr rfl⟩
  simp only [fits,forall_mem_image,f,hf.mem_toFinset,htest,decide_eq_true_eq]
  exact ⟨fun h ↦ Set.ext (fun a ↦ ⟨fun ha ↦ (h (hA ha)).mp ha,
    fun ha ↦ (h (hs ha)).mpr ha⟩),by rintro rfl; simp⟩

variable {d : ℕ}

def score (Q : Code) (L : OpenCode (Directed d)) (D : PublicCutData d) :=
  if fits Q D.2.1 then bondScore (hitRegion L) D else 0

theorem measurable_score (Q : Code) (L : OpenCode (Directed d)) :
    Measurable (score Q L) := by
  apply Measurable.ite _ (measurable_bondScore (open_hitRegion L).measurableSet) measurable_const
  change MeasurableSet {D : PublicCutData d | ∀ q ∈ Q,
    (∃ a ∈ D.2.1, a ∈ hitRegion q.1) ↔ q.2 = true}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro _
  have hm := (PublicProbe.side (d := d) _ (open_hitRegion q.1).measurableSet).measurable_holds
  by_cases h : q.2 = true
  · simpa only [h,iff_true,PublicProbe.holds] using hm
  · simpa [h,PublicProbe.holds,Set.compl_ofPred] using hm.compl

variable [NeZero d]

def Exchange (p : CriticalOffspring) (hd : 2 ≤ d) (Z : MarkedInput d) :=
  ∀ (t : ℕ) (Q : Code) (L : OpenCode (Directed d)),
    let ν := posterior p hd Z
    AEMeasurable (boundedRayMass false hd t (score Q L)) ν ∧
      (∫⁻ W, boundedRayMass false hd t (score Q L) W ∂ν) =
        ∫⁻ W, boundedRayMass true hd t (score Q L) W ∂ν

theorem exchange_ae (p : CriticalOffspring) (hd : 2 ≤ d) (h5 : 5 ≤ d) :
    ∀ᵐ Z ∂markedInputLaw p hd, Exchange p hd Z := by
  refine ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun Q ↦ ae_all_iff.mpr fun L ↦ ?_
  have hm := measurable_score Q L
  exact (posterior_measurable (obs_measurable hd)
    (aemeasurable_boundedRayMass p h5 t false _ hm)).and
      (conditional_uniform p hd h5 t _ hm)

end BRW.Merged.Sides
