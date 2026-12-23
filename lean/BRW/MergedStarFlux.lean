module

public import BRW.MergedStarReindex

@[expose] public section

/-! The flux out of an arbitrary finite set along one retained
segment is bounded by one. Repeated exits and re-entries cancel. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified.Segment

variable [ambientStar : StarDimension]

def sign (e : NamedEdge starDim) (A : Set Name) : ℝ :=
  (if e.1.carrier ∈ A then 1 else 0) - (if e.2.carrier ∈ A then 1 else 0)

def current (D : Observations starDim) (s t : ℝ) (x : Sample) (e : D.pairs) : ℝ :=
  value D s t {e.val} (sign e.val) x

variable {D : Observations starDim} {x : Sample} {s t : ℝ}

theorem Spine.interval (h : Spine D x) {i j n : ℕ} (hi : kept D s t (sideAt x i))
    (hj : kept D s t (sideAt x j)) (h₁ : i ≤ n) (h₂ : n ≤ j) :
    kept D s t (sideAt x n) :=
  ⟨beyond_mono (h.nested.monotone h₁) hi.1,fun hk ↦ hj.2
    (beyond_mono (h.nested.monotone h₂) hk)⟩

theorem Spine.step_sum (h : Spine D x) (hg : Geometry D) (hl : Local D)
    (ht : 0 ≤ t) (B : Finset Name) :
    (net hg).flux B (current D s t x) =
      ∑ n ∈ (range (box hl t).card).filter (fun n ↦ kept D s t (sideAt x n)),
        sign (edgeAt x n) (sideAt x n) * cutSign ends B (edgeAt x n) := by
  let G := net hg
  unfold Network.flux current
  simp_rw [h.finite_value hl ht, sum_mul]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  let e : D.pairs := ⟨edgeAt x n,h.edge n⟩
  have hz (f : D.pairs) (hf : f ≠ e) : edgeAt x n ∉ ({f.val} : Set (NamedEdge starDim)) :=
    fun he ↦ hf (Subtype.ext (show edgeAt x n = f.val from he).symm)
  by_cases he : e ∈ G.edgesAt B
  · rw [sum_eq_single_of_mem e he]
    · by_cases hk : kept D s t (sideAt x n)
      · rw [ite_eq_left (And.intro hk (show edgeAt x n ∈ ({e.val} : Set _) from rfl)),ite_eq_left hk]
        rfl
      · rw [ite_eq_right (fun h ↦ hk h.1),ite_eq_right hk,zero_mul]
    · intro f _ hf
      rw [ite_eq_right (fun h ↦ hz f hf h.2),zero_mul]
  · have hs : cutSign ends B (edgeAt x n) = 0 := G.sign_zero he
    simp only [hs,mul_zero,ite_self]
    apply sum_eq_zero
    intro f hf
    rw [ite_eq_right (fun h ↦ hz f (ne_of_mem_of_not_mem hf he) h.2),zero_mul]

theorem Spine.flux_le (h : Spine D x) (hg : Geometry D) (hl : Local D)
    (ht : 0 ≤ t) (B : Finset Name) : (net hg).flux B (current D s t x) ≤ 1 := by
  obtain ⟨v,_,hv⟩ := h.steps
  let f (n : ℕ) : ℝ := if v n ∈ B then 1 else 0
  have hs (n : ℕ) :
      sign (edgeAt x n) (sideAt x n) * cutSign ends B (edgeAt x n) = f n - f (n+1) := by
    obtain ⟨hi,ho,he⟩ := hv n
    change ((if (ends (edgeAt x n)).1 ∈ sideAt x n then (1 : ℝ) else 0) -
        (if (ends (edgeAt x n)).2 ∈ sideAt x n then 1 else 0)) * _ = _
    rcases he with he|he <;> simp [cutSign,he,hi,ho,f]
  let I := (range (box hl t).card).filter (fun n ↦ kept D s t (sideAt x n))
  rw [h.step_sum hg hl ht B, sum_congr rfl (fun n _ ↦ hs n)]
  by_cases hn : I.Nonempty
  · let a := I.min' hn
    let b := I.max' hn
    have ha : a ∈ I := min'_mem _ _
    have hb : b ∈ I := max'_mem _ _
    have he : I = Ico a (b+1) := by
      ext n
      constructor
      · intro hm
        exact mem_Ico.mpr ⟨min'_le _ _ hm,Nat.lt_succ_of_le (le_max' _ _ hm)⟩
      · intro hm
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
        have h₃ := Nat.le_of_lt_succ h₂
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt h₃
          (mem_range.mp (mem_filter.mp hb).1)),h.interval (mem_filter.mp ha).2
            (mem_filter.mp hb).2 h₁ h₃⟩
    change ∑ n ∈ I, (f n - f (n+1)) ≤ 1
    rw [he,sum_Ico_eq_sum_range]
    have htel := sum_range_sub' (fun j ↦ f (a+j)) (b+1-a)
    simp only [Nat.add_zero,← Nat.add_assoc] at htel
    rw [htel]
    dsimp [f]
    split_ifs <;> norm_num
  · change ∑ n ∈ I, (f n - f (n+1)) ≤ 1
    simp [not_nonempty_iff_eq_empty.mp hn]

end BRW.Merged.Star
