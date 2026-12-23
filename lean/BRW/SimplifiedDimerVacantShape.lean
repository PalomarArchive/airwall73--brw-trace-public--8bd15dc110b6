module

public import BRW.SimplifiedDimerActualShape

@[expose] public section

/-! Recovering a whole marked colony genealogy with one hidden exit
from an addressed ordinary sample. The final vacancy discards the entire
continuation there. All other first-exit subtrees are read in full. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The last step at a formal external port must have a first exit from the starting dimer, even if the path previously reentered that dimer. -/
theorem external_word_branch {a : Site d} (hn : base a=a) (P : ℕ → Port a) (I : Finset ℕ) (j : ℕ)
    (g : ↥(I.erase j) → List ℕ) (X : Ord.Sample d) (fit : Fits P I j g X) (w : List ℕ)
    (hw : w∈ordinaryTree X.1) (cross : base (position (P j).inside X.2 w.dropLast)≠base (position (P j).inside X.2 w)) :
    ∃ (i : ↥(I.erase j)) (tail : List ℕ), g i++tail=w := by
  rcases first_exit_covers (P j).inside_mem X w hw with h | ⟨v,hv,tail,ht⟩
  · have same {x : Site d} (hx : x∈sites a) : base x=a := ((base_eq_iff x a).mpr (hn.symm ▸ hx)).trans hn
    exact (cross ((same (h.2 _ w.dropLast_prefix)).trans (same (h.2 _ (List.prefix_refl w))).symm)).elim
  · obtain ⟨i,rfl⟩ := fit.2.1.symm ▸ hv
    exact ⟨i,tail,ht⟩

/-- Every finite ordinary sample with a designated true child on an external bond has a complete marked shape. The labelled address of its only vacancy is exactly that child, and every retained incidence is read from the actual tree. -/
theorem vacant_shape_exists (hd : 2≤d) (m : ℕ) {b : Site d} (hn : base b=b) (incoming : Port b)
    (X : Ord.Sample d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) (height : ∀ w∈ordinaryTree X.1, w.length ≤ m)
    (w : List ℕ) (hw : w∈ordinaryTree X.1) (cross : base (position incoming.inside X.2 w.dropLast)≠base (position incoming.inside X.2 w))
    (labels : List ℕ → ℕ) (hi : Function.Injective labels) (j₀ : ℕ) (avoid : ∀ u, u≠[] → labels u≠j₀)
    (mark : List ℕ → Table d → Finset ℕ) :
    ∃ (S : BranchShape d) (a : S.Assignment hd) (v : S.Gaps), S.enteredAt hd incoming.inside incoming.outside ∧ S.normalized ∧
      S.compatible hd ∧ X∈S.realEvent hd a ∧ (∀ u, u=v) ∧ S.gapKey hd a v=w ∧ S.labelled hd a labels j₀ ∧
      ∀ i, S.marksAt i=mark (S.nodeKey hd a i) (S.tableAt i) ∩ (S.tableAt i).2.1 := by
  induction m using Nat.strong_induction_on generalizing b X w labels j₀ mark with
  | h m ih =>
    let label (v : ↥(trueExits b incoming.inside X hf)) := labels v.val
    have hj (v : ↥(trueExits b incoming.inside X hf)) := avoid v.val (((Set.Finite.mem_toFinset _).mp v.property : v.val∈exits b incoming.inside X).1)
    obtain ⟨T,j,k,hT,he,he₁,he₂,hreal,hc,recov⟩ := actual_local_config hd incoming X hf j₀ label
      (fun _ _ h ↦ Subtype.ext (hi h)) hj
    let P := tablePort hd T
    let g := k.1
    have hnorm : base T.1=T.1 := hT.symm ▸ hn
    have fit := (realized_cylinder hreal hc).2
    obtain ⟨t,tail,ht⟩ := external_word_branch hnorm P T.2.1 j g X fit w hw (he₁.symm ▸ cross)
    have hx (i) : g i∈exits T.1 (P j).inside X := fit.2.1 ▸ Set.mem_range_self i
    have child (i : ↥(T.2.1.erase j.val)) :
        ∃ (S : BranchShape d) (a : S.Assignment hd), S.accepts (P i) hd ∧ S.normalized ∧
          S.compatible hd ∧ branchTrees g X i∈S.realEvent hd a ∧ S.labelled hd a (fun u ↦ labels (g i++u)) (labels []) ∧
          (∀ v, S.marksAt v=mark (g i++S.nodeKey hd a v) (S.tableAt v) ∩ (S.tableAt v).2.1) ∧
          (if i=t then ∃ v : S.Gaps, (∀ u, u=v) ∧ S.gapKey hd a v=tail else IsEmpty S.Gaps) := by
      have data := branchTree_height P T.2.1 j g X hf fit i m height
      have lt : m-1 < m := by have h0 := data.2 [] (root_mem_ordinaryTree _); simp at h0; omega
      have height' (u) (hu : u∈ordinaryTree (branchTrees g X i).1) : u.length ≤ m-1 := by have := data.2 u hu; omega
      have inj := hi.comp (List.append_right_injective (g i))
      have fresh (u : List ℕ) (_ : u≠[]) : labels (g i++u)≠labels [] := fun h ↦ (hx i).1 (List.append_eq_nil_iff.mp (hi h)).1
      by_cases hit : i=t
      · subst i
        by_cases empty : tail=[]
        · refine ⟨.vacant,(),trivial,trivial,trivial,Set.mem_univ _,trivial,fun v ↦ Empty.elim v,?_⟩
          simp only [ite_true]; exact ⟨(),fun u ↦ @Subsingleton.elim Unit _ u (),empty.symm⟩
        · have legal := (branchTrees_particle g X t (hx t).2.1 tail).mpr (ht.symm ▸ hw)
          have ext : base (position (P t).outside (branchTrees g X t).2 tail.dropLast)≠base (position (P t).outside (branchTrees g X t).2 tail) := by
            rw [branchTrees_position P T.2.1 j g X fit,branchTrees_position P T.2.1 j g X fit,← List.dropLast_append_of_ne_nil empty,ht,he₁]
            exact cross
          obtain ⟨S,a,v,hs,hn',hc',hX,hu,hv,hl,hm⟩ := ih (m-1) lt (base_base _) ((P t).back hnorm) _ data.1 height'
            tail legal ext _ inj (labels []) fresh (fun u ↦ mark (g t++u))
          refine ⟨S,a,S.accepts_of_entered hd (P t) hs,hn',hc',hX,hl,hm,?_⟩
          simp only [ite_true]; exact ⟨v,hu,hv⟩
      · obtain ⟨S,a,hs,hn',hc',hX,hv,hl,hm⟩ := closed_shape_exists hd (m-1) (base_base _) ((P i).back hnorm)
          _ data.1 height' _ inj (labels []) fresh (fun u ↦ mark (g i++u))
        exact ⟨S,a,S.accepts_of_entered hd (P i) hs,hn',hc',hX,hl,hm,ite_eq_right hit ▸ hv⟩
    choose ch c h using child
    have gaps (i) := (h i).2.2.2.2.2.2
    obtain ⟨v,hu,hkey⟩ := (show ∃ v : (ch t).Gaps, (∀ u, u=v) ∧ (ch t).gapKey hd (c t) v=tail from by simpa using gaps t)
    let marks : ↥T.2.1.powerset := ⟨(mark [] T)∩T.2.1,mem_powerset.mpr inter_subset_right⟩
    refine ⟨.colony T j marks ch,(⟨k,hreal⟩,c),⟨t,v⟩,⟨he₁,he₂⟩,⟨hnorm,fun i ↦ (h i).2.1⟩,
      fun i ↦ ⟨(h i).1,(h i).2.2.1⟩,⟨hc,fun i ↦ (h i).2.2.2.1⟩,?_,(congrArg (g t++·) hkey).trans ht,
      ⟨he,config_exit_labels hd incoming X hf labels T j k hT he₁ fit recov,fun i ↦ (h i).2.2.2.2.1⟩,?_⟩
    · rintro ⟨i,u⟩; by_cases eq : i=t
      · subst i; rw [hu u]
      · exact (show IsEmpty (ch i).Gaps from by simpa [eq] using gaps i).false u |>.elim
    · rintro (_ | ⟨i,u⟩)
      · rfl
      · exact (h i).2.2.2.2.2.1 u

end BRW.Simplified.Dimer
