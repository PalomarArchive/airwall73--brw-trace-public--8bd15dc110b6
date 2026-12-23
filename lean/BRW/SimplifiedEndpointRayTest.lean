module

public import BRW.SimplifiedVacantNetwork

@[expose] public section

/-! The public test on the original endpoint law. Every selected edge of
the actual finite spine is evaluated using one common draw of all names
and all matchings on that tree. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open BRW.Cut (WordAdjacent)

/-- Every spine particle through the owner of the vacancy is a positive-degree retained star. -/
def vacantSpineStar (ω : SpatialSample starDim) (n k : ℕ) (hk : k≤n) : (vacantNetwork ω n).Stars :=
  ⟨spine ω.1 k,⟨spine_mem_kestenTree _ _,fun he ↦ by have hl := he.length_le; simp at hl; omega⟩,by
    change 0<kestenDegree ω.1 (spine ω.1 k)
    simpa [kestenDegree] using Nat.zero_lt_of_lt (ω.1.1 k).2.isLt⟩

/-- The two reciprocal original terminal records at the selected spine edge. -/
def vacantSpineEnds (ω : SpatialSample starDim) (n : ℕ) (i : Fin n) : (vacantNetwork ω n).Ends × (vacantNetwork ω n).Ends := by
  let a := vacantSpineStar ω n i.val i.isLt.le
  let b := vacantSpineStar ω n (i.val+1) i.isLt
  have adj : WordAdjacent a.val b.val := Or.inr ⟨by simp [b,vacantSpineStar,spine],by simp [a,b,vacantSpineStar,spine]⟩
  exact (⟨(a.val,b.val),a.property.1,b.property.1,a.property.2,adj⟩,
    ⟨(b.val,a.val),b.property.1,a.property.1,b.property.2,Or.symm adj⟩)

/-- The geometrically oriented public mark of the actual native edge and its root component. -/
def vacantRayTest (ω : SpatialSample starDim) (n : ℕ) (i : Fin n)
    (X : (vacantNetwork ω n).Names × (vacantNetwork ω n).Draw) : TestInput :=
  let G := vacantNetwork ω n
  let a := G.record X.1 (vacantSpineEnds ω n i).1
  let b := G.record X.1 (vacantSpineEnds ω n i).2
  ⟨G.observe (vacantSpineStar ω n 0 (Nat.zero_le _)) X,
    (fun s : G.Stars ↦ X.1 (.inl s)) '' {s | ¬spine ω.1 (i.val+1) <+: s.val},
    if a.site=(bondEnds a.bond).1 then (a,b) else (b,a)⟩

/-- Integrate the sum over the actual path to the vacant slot on one common native auxiliary draw. -/
def vacantRaySum (ω : SpatialSample starDim) (n : ℕ) (Φ : TestInput → ℝ≥0∞) : ℝ≥0∞ :=
  if hf : (vacantNetwork ω n).vertices.Finite then
    ∫⁻ X, ∑ i : Fin n, Φ (vacantRayTest ω n i X) ∂(vacantNetwork ω n).law hf
  else 0

/-- The left side of the finite pairing in dimensions at least five, evaluated on the genuine endpoint experiment before cutting or rerooting. -/
def vacantPathIntegral (p : CriticalOffspring) (z : Site starDim) (Φ : TestInput → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ ω in {ω : SpatialSample starDim | spatialSpine 0 ω (n+1)=z}, vacantRaySum ω (n+1) Φ ∂spatialLaw p starDim

end BRW.Simplified
