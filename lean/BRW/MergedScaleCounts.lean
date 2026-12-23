module

public import BRW.MergedScaleIndicator
public import BRW.MergedGenealogy
import all BRW.MergedScaleIndicator

@[expose] public section

/-! Finite sets of actual particles and pairs in the two distance bands.
Their cardinalities are the random variables estimated in §1.3. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Merged.Scale
open BRW.Merged.Scale (entry)
open private entry_iff entry_unique sum_iff from BRW.MergedScaleIndicator
open Simplified
open BRW.Simplified (pairAt near atDepth)

theorem finite_particles (g : KestenSample) (n : ℕ) (f : Bool) :
    (particles g n f).Finite := by
  refine (Tree.parents (kestenDegree g) (3*n+2)).finite_toSet.subset fun w hw ↦ ?_
  obtain ⟨q,hq,hl,hb⟩ := (entry_iff g n f w).mp hw
  refine Tree.mem_parents.mpr ⟨?_,hb.1⟩
  rw [mem_band] at hq
  cases f <;> simp only [idx,height,Bool.false_eq_true,ite_true,ite_false] at hq hl <;> omega

private theorem count_eq {α : Type} (s : Set α) (hs : s.Finite) :
    (∑' w, if w ∈ s then (1:ℝ≥0∞) else 0) = (s.ncard : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := hs.toFinset)
    (fun w hw ↦ ite_eq_right (fun h ↦ hw (hs.mem_toFinset.mpr h)))]
  rw [sum_congr rfl (fun w hw ↦ ite_eq_left (hs.mem_toFinset.mp hw)),sum_const,
    nsmul_eq_mul,mul_one,Set.ncard_eq_toFinset_card _ hs]

theorem sideSize_card (g : KestenSample) (n : ℕ) (f : Bool) :
    sideSize n f g = ((particles g n f).ncard : ℝ≥0∞) := by
  rw [particle_indicator,count_eq _ (finite_particles g n f)]

variable {d : ℕ} (n : ℕ) (ω : SpatialSample d)

def nearby : Set (List ℕ × List ℕ) :=
  {w | w.1 ∈ particles ω.1 n false ∧ w.2 ∈ particles ω.1 n true ∧
    graphNorm (position 0 ω.2 w.2 - position 0 ω.2 w.1) ≤ 3}

theorem finite_nearby : (nearby n ω).Finite :=
  ((finite_particles ω.1 n false).prod (finite_particles ω.1 n true)).subset
    (fun _ hw ↦ ⟨hw.1,hw.2.1⟩)

theorem pairs_indicator :
    scalePairs n ω = ∑' w, if w ∈ nearby n ω then (1:ℝ≥0∞) else 0 := by
  let A := band n false ×ˢ band n true
  let F (q : (ℕ × ℕ) × (ℕ × ℕ)) (w : List ℕ × List ℕ) :=
    entry ω.1 n false q.1 w.1 ∧ entry ω.1 n true q.2 w.2 ∧ near w.1 w.2 ω.2
  let X (q : (ℕ × ℕ) × (ℕ × ℕ)) (w : List ℕ × List ℕ) :=
    if F q w then (1:ℝ≥0∞) else 0
  have he : scalePairs n ω = ∑ q ∈ A, ∑' w, X q w := by
    unfold scalePairs A pairsAt atDepth pairAt X F entry
    rfl
  rw [he,← Summable.tsum_finsetSum (fun q _ ↦ ENNReal.summable (f := X q))]
  apply tsum_congr
  intro w
  refine Eq.trans ?_ (sum_iff A (w ∈ nearby n ω) (fun q ↦ F q w) ?_ ?_)
  · apply sum_congr rfl
    intro q _
    unfold X
    by_cases h : F q w <;> simp [h]
  · constructor
    · rintro ⟨hl,hr,h⟩
      obtain ⟨i,hi,he⟩ := (entry_iff ..).mp hl
      obtain ⟨j,hj,hf⟩ := (entry_iff ..).mp hr
      exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,he,hf,h⟩
    · rintro ⟨q,hq,hl,hr,h⟩
      obtain ⟨hi,hj⟩ := mem_product.mp hq
      exact ⟨(entry_iff ..).mpr ⟨_,hi,hl⟩,(entry_iff ..).mpr ⟨_,hj,hr⟩,h⟩
  · rintro i hi j hj ⟨hl,hr,_⟩ ⟨hl',hr',_⟩
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    obtain ⟨hc,hd⟩ := mem_product.mp hj
    exact Prod.ext (entry_unique _ _ _ ha hc hl hl') (entry_unique _ _ _ hb hd hr hr')

theorem scalePairs_card : scalePairs n ω = ((nearby n ω).ncard : ℝ≥0∞) := by
  rw [pairs_indicator,count_eq _ (finite_nearby n ω)]

end BRW.Merged.Scale
