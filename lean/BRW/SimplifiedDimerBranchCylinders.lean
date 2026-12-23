module

public import BRW.SimplifiedDimerBranchDomain

@[expose] public section

/-! Word-by-word reconstruction of an actual prescribed marked colony shape.
The boundary roots are disjoint from the real particles; the only
directions needed beyond the real particles are those at the formal exits. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A child attachment starts at a real root or is itself an unread slot. -/
theorem BranchShape.root_status (hd : 2≤d) (s : BranchShape d) (a : s.Assignment hd) :
    []∈s.realWords hd a ∨ ∃ v, s.gapKey hd a v=[] := by
  cases s with
  | vacant => exact .inr ⟨(),rfl⟩
  | colony T j J ch =>
    obtain ⟨X,_,hV,_⟩ := a.1.property
    exact .inl (mem_union_left _ ((Set.ext_iff.mp hV []).mp (root_interior ((tablePort hd T) j).inside_mem X)))

/-- No real word of a complete assignment lies at or below any of its unread slots. -/
theorem BranchShape.gap_excludes_real (hd : 2≤d) (s : BranchShape d) (a : s.Assignment hd) (w : List ℕ)
    (hw : w∈s.realWords hd a) (v : s.Gaps) : ¬s.gapKey hd a v <+: w := by
  induction s generalizing w with
  | vacant => exact (notMem_empty _ hw).elim
  | colony T j J ch ih =>
    obtain ⟨X,_,hV,hfit⟩ := a.1.property
    rcases v with ⟨i,v⟩
    let g := a.1.val.1
    have he : g i∈exits T.1 ((tablePort hd T) j).inside X := hfit.2.1 ▸ Set.mem_range_self i
    rcases mem_union.mp hw with hr | hr
    · intro hh
      have hprefix := (List.prefix_append (g i) ((ch i).gapKey hd _ v)).trans hh
      exact he.2.2.1 (((Set.ext_iff.mp hV w).mpr hr).2 _ hprefix)
    · obtain ⟨k,_,hk⟩ := mem_biUnion.mp hr
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
      rintro ⟨tail,ht⟩
      change (g i++(ch i).gapKey hd _ v)++tail=g k++u at ht
      rw [List.append_assoc] at ht
      have eq := exit_descendants_injective hfit (a₁ := (i,(ch i).gapKey hd _ v++tail)) (a₂ := (k,u)) ht
      obtain rfl := congrArg Prod.fst eq
      exact ih i _ _ hu v ⟨tail,congrArg Prod.snd eq⟩

/-- In a single-vacancy shape the real addresses are exactly the entire ordinary root side at that specified child. -/
theorem BranchShape.one_slot_domain (hd : 2≤d) (s : BranchShape d) (a : s.Assignment hd) (i : s.Gaps)
    (hi : ∀ j : s.Gaps, j=i) {X : Ord.Sample d} (h : X∈s.realEvent hd a) (w : List ℕ) :
    w∈s.realWords hd a ↔ w∈ordinaryTree X.1 ∧ ¬s.gapKey hd a i <+: w := by
  have hh := s.domain hd a X h
  refine ⟨fun hw ↦ ⟨hh.1 _ hw,s.gap_excludes_real hd a w hw i⟩,fun ⟨hw,hn⟩ ↦ ?_⟩
  rcases hh.2.2 w hw with he | ⟨j,hj⟩
  · exact he
  · exact (hn (hi j ▸ hj)).elim

/-- A realised complete shape can be read from just its real degrees and its real and exit directions. Unread descendant fields can be changed arbitrarily. -/
theorem BranchShape.realEvent_congr (hd : 2≤d) (s : BranchShape d) (a : s.Assignment hd) {X Y : Ord.Sample d}
    (hx : X∈s.realEvent hd a) (degree : ∀ w∈s.realWords hd a, Y.1 w=X.1 w)
    (step : ∀ w, w≠[] → (w∈s.realWords hd a ∨ ∃ i, s.gapKey hd a i=w) → Y.2 w=X.2 w) :
    Y∈s.realEvent hd a := by
  induction s generalizing X Y with
  | vacant => trivial
  | colony T j J ch ih =>
    let g := a.1.val.1
    have localReal {w} (h : w∈a.1.val.2.1) : w∈(BranchShape.colony T j J ch).realWords hd a := mem_union_left _ h
    have childReal (i) {w} (h : w∈(ch i).realWords hd (a.2 i)) : g i++w∈(BranchShape.colony T j J ch).realWords hd a :=
      mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ h⟩)
    have hex (i) : g i≠[] := by
      obtain ⟨_,k⟩ := realized_cylinder a.1.property hx.1
      exact (show g i∈exits T.1 ((tablePort hd T) j).inside X from k.2.1 ▸ Set.mem_range_self i).1
    refine ⟨⟨fun w ↦ (degree _ (localReal w.property)).trans (hx.1.1 w),?_⟩,?_⟩
    · intro w
      apply Eq.trans _ (hx.1.2 w)
      rcases mem_union.mp w.property with hw | hw
      · exact step _ (mem_erase.mp hw).1 (.inl (localReal (mem_erase.mp hw).2))
      · obtain ⟨i,_,hi⟩ := mem_image.mp hw
        change g i=w.val at hi
        rw [← hi]; apply step _ (hex i)
        rcases (ch i).root_status hd (a.2 i) with hr | ⟨v,hv⟩
        · exact .inl (by simpa using childReal i hr)
        · exact .inr ⟨⟨i,v⟩,by change g i++_=g i; rw [hv,List.append_nil]⟩
    · intro i
      apply ih i (a.2 i) (hx.2 i)
      · intro w hw; exact degree _ (childReal i hw)
      · intro w hn hw
        change Y.2 (branchStep g (Y.1 []) (i,w))=X.2 (branchStep g (X.1 []) (i,w))
        simp only [branchStep,hn,ite_false]
        apply step _ (by simp [hex i])
        rcases hw with hw | ⟨v,rfl⟩
        · exact .inl (childReal i hw)
        · exact .inr ⟨⟨i,v⟩,rfl⟩

end BRW.Simplified.Dimer
