module

public import BRW.SimplifiedBoundarySum
public import BRW.MergedStarWindows

@[expose] public section

/-! The radius read from the first component of the two-tree experiment
is exactly its ordinary radius. Reading terminal tips is essential here. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Simplified

variable [ambientStar : StarDimension] {z : Site starDim} {c f : SpatialCutPrefix}
  {T U : Ord.Sample starDim}

theorem prefix_position (ht : T ∈ c.ordinaryEvent) (x : Site starDim) (w : List ℕ)
    (hw : w ∈ ordinaryTree c.1.degree) :
    position x c.directions w = position x T.2 w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    have he := (prefix_steps_iff c _).mpr ⟨hw,by simp⟩
    rw [position_child,position_child,ih (Descriptive.Tree.mem_of_append hw)]
    have hh := ((c.mem_ordinaryEvent T).mp ht).2.2 ⟨_,he⟩
    simp [SpatialCutPrefix.directions,he,hh]

abbrev firstSide (X : PooledDraw z c f) := (poolGeometry z (c,f)).side X

theorem side_tag {X : PooledDraw z c f} (hi : Function.Injective X.1)
    (v : Star (pooledVertices c f : Set (List ℕ))) :
    X.1 (.inl v) ∈ firstSide X ↔ v.val.head? = some 0 :=
  ⟨fun ⟨u,hu,h⟩ ↦ (Sum.inl.inj (hi h)) ▸ hu,fun h ↦ ⟨v,h,rfl⟩⟩

theorem first_bound (ht : T ∈ c.ordinaryEvent) {v : List ℕ}
    (hv : v ∈ pooledVertices c f) (h : v.head? = some 0) :
    ENNReal.ofReal (dist (pooledSite z c f v) 0) ≤ Ord.radius T := by
  obtain ⟨w,rfl⟩ : ∃ w, v = 0::w := by
    cases v with
    | nil => simp at h
    | cons i w => simp at h; exact ⟨w,by rw [h]⟩
  have hw := (pooled_mem c f w).1.mp hv
  have hw' : w ∈ ordinaryTree T.1 := (Set.ext_iff.mp (c.ordinaryEvent_tree ht) w).mpr hw
  apply le_iSup_of_le w
  rw [ite_eq_left hw']
  simp [pooledSite,prefix_position ht 0 w hw]

theorem tip_bound (ht : T ∈ c.ordinaryEvent) {X : PooledDraw z c f}
    (hi : Function.Injective X.1) (u : Terminal (pooledVertices c f : Set (List ℕ)))
    (hu : X.1 (.inl u.carrier) ∈ firstSide X) :
    ENNReal.ofReal (dist (u.site (pooledSite z c f)) 0) ≤ Ord.radius T ∧
      ENNReal.ofReal (dist (u.toward (pooledSite z c f)) 0) ≤ Ord.radius T := by
  have h₁ := (side_tag hi u.carrier).mp hu
  have h₂ := (terminal_carrier_tag (show [] ∉ (pooledVertices c f : Set _) by
    simp [pooledVertices]) u).symm.trans h₁
  refine ⟨first_bound ht u.carrier.property.1 h₁,?_⟩
  unfold Terminal.toward
  split
  · apply first_bound ht u.property.1.2.2
    have h := u.property.1.2.2
    have hne : u.val.1.dropLast ≠ [] := fun he ↦ by simp [he,pooledVertices] at h
    cases e : u.val.1 with
    | nil => simp [e] at h₂
    | cons i r =>
      cases r with
      | nil => simp [e] at hne
      | cons j t => simpa [e] using h₂
  · exact first_bound ht u.property.1.2.1 h₂

theorem pooled_beyond (ht : T ∈ c.ordinaryEvent) {X : PooledDraw z c f}
    (hi : Function.Injective X.1) {s : ℝ} (hs : 0 ≤ s) :
    beyond (pooledObservation X) (firstSide X) s ↔ ENNReal.ofReal s < Ord.radius T := by
  constructor
  · rintro (⟨_,⟨v,rfl⟩,ha,h⟩|⟨_,⟨u,rfl⟩,ha,h⟩)
    · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs |>.mpr h).trans_le
        (first_bound ht v.property.1 ((side_tag hi v).mp ha))
    · obtain ⟨h₁,h₂⟩ := tip_bound ht hi u ha
      rcases h with h|h
      · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mpr h).trans_le h₁
      · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mpr h).trans_le h₂
  · intro h
    obtain ⟨w,hw⟩ := lt_iSup_iff.mp h
    split at hw
    case isFalse => exact (not_lt_of_ge bot_le hw).elim
    rename_i hm
    have hmem : w ∈ ordinaryTree c.1.degree := (Set.ext_iff.mp (c.ordinaryEvent_tree ht) w).mp hm
    have hd : s < dist (pooledSite z c f (0::w)) 0 := by
      simpa [pooledSite,prefix_position ht 0 w hmem] using
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hw
    have hn : w ≠ [] := by
      rintro rfl
      simp [pooledSite] at hd
      exact hs.not_gt hd
    have he : IsTreeEdge (pooledVertices c f : Set _) (0::w) := by
      refine ⟨by simp,(pooled_mem c f w).1.mpr hmem,?_⟩
      have hw' : w.dropLast ∈ ordinaryTree c.1.degree := by
        rw [← List.dropLast_append_getLast hn] at hmem
        exact Descriptive.Tree.mem_of_append hmem
      rw [show (0::w).dropLast = 0::w.dropLast from by cases w <;> simp_all]
      exact (pooled_mem c f _).1.mpr hw'
    let u := parentTerminal he
    have hm' : X.1 (.inl u.carrier) ∈ firstSide X := (side_tag hi u.carrier).mpr
      (terminal_carrier_tag (by simp [pooledVertices]) u)
    exact .inr ⟨_,⟨u,rfl⟩,hm',.inr hd⟩

end BRW.Merged.Star
