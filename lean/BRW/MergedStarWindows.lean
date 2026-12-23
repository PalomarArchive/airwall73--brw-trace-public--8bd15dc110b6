module

public import BRW.MergedStarGraph
public import BRW.CubeSum
import all BRW.ProofCutIntensity

@[expose] public section

/-! Exact closed boxes and strict lower radius in Dec23 §5.1.
Both endpoints of every terminal are included. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified.Segment
open BRW.Cut (observationFinite)
open private observationFinite_ae from BRW.ProofCutIntensity

variable [ambientStar : StarDimension]

def Local (D : Observations starDim) : Prop :=
  ∀ x : Site starDim, {a ∈ D.stars | a.2 = x}.Finite

theorem local_ae (p : CriticalOffspring) : ∀ᵐ D ∂observationLaw p, Local D :=
  (observationFinite_ae p).mono fun _ h ↦ h.1

variable {D : Observations starDim}

/-- The test R(A) > s avoids a supremum over the empty set. -/
def beyond (D : Observations starDim) (A : Set Name) (s : ℝ) : Prop :=
  (∃ v ∈ D.stars, v.1 ∈ A ∧ s < dist v.2 0) ∨
    ∃ u ∈ D.terminals, u.carrier ∈ A ∧ (s < dist u.site 0 ∨ s < dist u.toward 0)

theorem beyond_mono {A B : Set Name} {s : ℝ} (hle : A ⊆ B)
    (ha : beyond D A s) : beyond D B s := by
  rcases ha with ⟨v,hv,hm,h⟩|⟨u,hu,hm,h⟩
  · exact Or.inl ⟨v,hv,hle hm,h⟩
  · exact Or.inr ⟨u,hu,hle hm,h⟩

def kept (D : Observations starDim) (s t : ℝ) (A : Set Name) :=
  beyond D A s ∧ ¬ beyond D A t

def box (hl : Local D) (t : ℝ) : Finset Name :=
  ((latticeCube 0 t).biUnion fun x ↦ (hl x).toFinset).image Prod.fst

theorem mem_box {hl : Local D} {t : ℝ} {a : Name} :
    a ∈ box hl t ↔ ∃ v ∈ D.stars, v.2 ∈ latticeCube 0 t ∧ v.1 = a := by
  rw [box,mem_image]
  simp only [mem_biUnion,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  constructor
  · rintro ⟨v,⟨x,hx,hv,rfl⟩,he⟩
    exact ⟨v,hv,hx,he⟩
  · rintro ⟨v,hv,hx,he⟩
    exact ⟨v,⟨_,hx,hv,rfl⟩,he⟩

theorem inside_box (hl : Local D) {t : ℝ} (ht : 0 ≤ t) {A : Set Name}
    (ha : A ⊆ Prod.fst '' D.stars) (hb : ¬ beyond D A t) : A ⊆ (box hl t : Set Name) := by
  intro a hm
  obtain ⟨v,hv,rfl⟩ := ha hm
  apply mem_box.mpr
  refine ⟨v,hv,(mem_latticeCube_iff_dist_le _ _ ht).mpr ?_,rfl⟩
  rw [dist_comm]
  exact le_of_not_gt fun h ↦ hb (Or.inl ⟨v,hv,hm,h⟩)

/-- All possible observed sides in the window. This finite family
depends only on D and the radii. -/
def window (hl : Local D) (s t : ℝ) : Finset (Finset Name) :=
  (box hl t).powerset.filter (fun A ↦ D.root ∈ A ∧ kept D s t A)

theorem from_window {hl : Local D} {s t : ℝ} {A : Finset Name}
    (ha : A ∈ window hl s t) :
    A ⊆ box hl t ∧ D.root ∈ A ∧ kept D s t A := by
  simpa only [window,mem_filter,mem_powerset] using ha

theorem from_stars {hl : Local D} {s t : ℝ} {A : Finset Name}
    (ha : A ∈ window hl s t) : (A : Set Name) ⊆ Prod.fst '' D.stars := by
  intro a hm
  obtain ⟨v,hv,_,he⟩ := mem_box.mp ((from_window ha).1 hm)
  exact ⟨v,hv,he⟩

theorem in_window_iff (hl : Local D) {s t : ℝ} (ht : 0 ≤ t) {A : Set Name}
    (hr : D.root ∈ A) (ha : A ⊆ Prod.fst '' D.stars) :
    (∃ B ∈ window hl s t, A = (B : Set Name)) ↔ kept D s t A := by
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact (from_window hB).2.2
  · intro hk
    have hs := inside_box hl ht ha hk.2
    have hf := (box hl t).finite_toSet.subset hs
    refine ⟨hf.toFinset,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_⟩,hf.coe_toFinset.symm⟩
    · exact fun a hm ↦ hs (hf.mem_toFinset.mp hm)
    · exact hf.mem_toFinset.mpr hr
    · rwa [hf.coe_toFinset]

end BRW.Merged.Star
