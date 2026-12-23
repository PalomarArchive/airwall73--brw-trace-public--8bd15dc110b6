module

public import BRW.MergedBushDistance
public import BRW.MergedScalePairs
import all BRW.ProofContactsGrowLinearly

@[expose] public section

/-! Exact indicators for the finite distance bands in §1.3.
All endpoints and distances are read in the original tree. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Merged.Scale
open Recurrence
open BRW (InBushAt)
open private bushSize_eq_tsum from BRW.ProofContactsGrowLinearly

variable (g : KestenSample) (n : ℕ) (f : Bool)

def particles : Set (List ℕ) := {w | ∃ h : w ∈ family g, atScale g n f ⟨w,h⟩}

def entry (q : ℕ × ℕ) (w : List ℕ) :=
  InBushAt g (idx n f q) (height n q) w

private theorem entry_iff (w : List ℕ) : w ∈ particles g n f ↔ ∃ q ∈ band n f, entry g n f q w := by
  constructor
  · rintro ⟨h,hw⟩
    obtain ⟨i,hi,_⟩ := existsUnique_bush g h
    have h₀ : i ≤ w.length := by simpa using hi.2.1.length_le
    obtain ⟨q,hq,he,ht⟩ := (onSide_iff ..).mp ((atScale_iff g hi n f).mp hw)
    exact ⟨q,hq,by unfold entry; rw [he,ht]; exact ⟨by dsimp; omega,hi⟩⟩
  · rintro ⟨q,hq,hl,hb⟩
    refine ⟨hb.1,(atScale_iff g hb n f).mpr ((onSide_iff ..).mpr ⟨q,hq,rfl,?_⟩)⟩
    dsimp
    omega

private theorem entry_unique {w : List ℕ} {q r : ℕ × ℕ}
    (hq : q ∈ band n f) (hr : r ∈ band n f)
    (he : entry g n f q w) (he' : entry g n f r w) : q = r := by
  obtain ⟨hl,hb⟩ := he
  obtain ⟨hl',hb'⟩ := he'
  have hi := (existsUnique_bush g hb.1).unique hb hb'
  exact unique_index n f hq hr (Prod.ext hi (by dsimp; omega))

private theorem sum_iff {ι : Type} (s : Finset ι) (A : Prop) (F : ι → Prop)
    (ha : A ↔ ∃ i ∈ s, F i) (hu : ∀ i ∈ s, ∀ j ∈ s, F i → F j → i = j) :
    (∑ i ∈ s, if F i then (1 : ℝ≥0∞) else 0) = if A then 1 else 0 := by
  by_cases h : A
  · obtain ⟨i,hi,hf⟩ := ha.mp h
    rw [sum_eq_single_of_mem i hi,ite_eq_left h,ite_eq_left hf]
    exact fun j hj hn ↦ ite_eq_right fun h ↦ hn (hu j hj i hi h hf)
  rw [ite_eq_right h]
  exact sum_eq_zero fun i hi ↦ ite_eq_right fun he ↦ h (ha.mpr ⟨i,hi,he⟩)

theorem particle_indicator :
    sideSize n f g = ∑' w, if w ∈ particles g n f then (1:ℝ≥0∞) else 0 := by
  let X (q : ℕ × ℕ) (w : List ℕ) := if entry g n f q w then (1:ℝ≥0∞) else 0
  have he : sideSize n f g = ∑ q ∈ band n f, ∑' w, X q w :=
    sum_congr rfl fun q _ ↦ bushSize_eq_tsum g (idx n f q) (height n q)
  rw [he,← Summable.tsum_finsetSum (fun q _ ↦ ENNReal.summable (f := X q))]
  exact tsum_congr fun w ↦ sum_iff _ _ (fun q ↦ entry g n f q w) (entry_iff g n f w)
    (fun _ hq _ hr ↦ entry_unique g n f hq hr)

end BRW.Merged.Scale
