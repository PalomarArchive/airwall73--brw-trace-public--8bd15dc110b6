module

public import BRW.MergedGenealogy
public import BRW.MergedBushComponent

@[expose] public section

/-! Section 1.1. Rays in the undirected genealogy and vertex sets after cutting a link. -/

noncomputable section
open SimpleGraph MeasureTheory
namespace BRW.Merged
namespace Words
variable {T : Words}

theorem ray_children (v : ℕ → T) (h0 : (v 0).val = []) (h : Function.Injective v)
    (ha : ∀ n, (graph T).Adj (v n) (v (n+1))) (n : ℕ) :
    Child (v n) (v (n+1)) := by
  induction n with
  | zero =>
    refine (ha 0).resolve_right fun hb ↦ ?_
    have := hb.depth
    simp [h0] at this
  | succ n ih =>
    refine (ha (n+1)).resolve_right fun hb ↦ ?_
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := hb
    have he : v n = v (n+1+1) :=
      Subtype.ext (List.append_singleton_inj.mp (hi.symm.trans hj)).1
    have := h he
    omega

/-- The component not containing the root is precisely the descendant subtree.
This is valid even in the presence of infinitely many vertices. -/
theorem other_component (hT : Closed T) {u v : T} (h : Child u v) (x : T) :
    ((graph T).deleteEdges {s(u,v)}).Reachable v x ↔ v.val <+: x.val := by
  refine ⟨fun hr ↦ (separates h hr).mp (List.prefix_refl _),?_⟩
  obtain ⟨w,hw⟩ := x
  change v.val <+: w → _
  intro hp
  induction w using List.reverseRecOn with
  | nil =>
    have hl := hp.length_le
    have := h.depth
    simp only [List.length_nil] at hl
    omega
  | append_singleton w j ih =>
    by_cases he : v = ⟨w ++ [j],hw⟩
    · rw [he]
    have hl : v.val.length ≤ w.length := by
      by_contra! hn
      exact he (Subtype.ext (hp.eq_of_length_le (by simp; omega)))
    have ht := hT w j hw
    refine (ih ht (List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hl)).trans
      (Adj.reachable (deleteEdges_adj.mpr ⟨Or.inl ⟨j,rfl⟩,?_⟩))
    intro hs
    change s((⟨w,ht⟩ : T),⟨w ++ [j],hw⟩) = s(u,v) at hs
    rcases Sym2.eq_iff.mp hs with hs|hs
    · exact he hs.2.symm
    · have hu : w ++ [j] = u.val := congrArg Subtype.val hs.2
      have := h.depth
      rw [← hu] at this
      simp at this
      omega

end Words

namespace Scale
open Words

theorem vertex_injective (g : KestenSample) : Function.Injective (vertex g) := by
  intro i j h
  have : spine g i = spine g j := congrArg Subtype.val h
  exact (length_spine g i).symm.trans ((congrArg List.length this).trans (length_spine g j))

def IsRay (g : KestenSample) (v : ℕ → family g) : Prop :=
  v 0 = vertex g 0 ∧ Function.Injective v ∧ ∀ i, (graph (family g)).Adj (v i) (v (i+1))

theorem spine_ray (g : KestenSample) : IsRay g (vertex g) :=
  ⟨rfl,vertex_injective g,fun i ↦ Or.inl (spine_child g i)⟩

theorem graph_ray (p : CriticalOffspring) :
    ∀ᵐ g ∂kestenLaw p, ∀ v, IsRay g v ↔ v = vertex g := by
  filter_upwards [Tree.unique_ray p] with g hg
  intro v
  refine ⟨fun hv ↦ ?_,fun he ↦ he ▸ spine_ray g⟩
  have he : (fun n ↦ (v n).val) = spine g := hg.unique
    ⟨congrArg Subtype.val hv.1,fun i ↦ (v i).property,
      ray_children v (congrArg Subtype.val hv.1) hv.2.1 hv.2.2⟩
    ⟨rfl,spine_mem_kestenTree g,fun i ↦ spine_child g i⟩
  exact funext fun i ↦ Subtype.ext (congrFun he i)

theorem sides (g : KestenSample) (n : ℕ) (x : family g) :
    let G := (graph (family g)).deleteEdges {link g n}
    G.Reachable (vertex g (n+1)) x ↔ ¬ G.Reachable (vertex g 0) x := by
  dsimp only
  rw [spine_component,not_not]
  exact other_component (ordinary_closed (kestenDegree g)) (spine_child g n) x

theorem components (p : CriticalOffspring) :
    ∀ᵐ g ∂kestenLaw p, ∀ n : ℕ,
      let G := (graph (family g)).deleteEdges {link g n}
      {x | G.Reachable (vertex g 0) x}.Finite ∧
      {x | G.Reachable (vertex g (n+1)) x}.Infinite := by
  filter_upwards [Recurrence.kesten_bushes_finite_ae p] with g hg
  intro n
  constructor
  · have hf := (Finset.range (n+1)).finite_toSet.biUnion (fun i _ ↦ hg i)
    apply (hf.preimage (f := fun x : family g ↦ x.val) Subtype.val_injective.injOn).subset
    intro x hx
    obtain ⟨i,hi,_⟩ := existsUnique_bush g x.property
    have hle : i ≤ n := by
      by_contra! ht
      exact (spine_component g n x).mp hx ((spine_prefix g ht).trans hi.2.1)
    exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hi
  · have hinj : Function.Injective (fun i : ℕ ↦ vertex g (n+1+i)) :=
      fun i j h ↦ Nat.add_left_cancel (vertex_injective g h)
    apply (Set.infinite_range_of_injective hinj).mono
    refine Set.range_subset_iff.mpr fun i ↦ (sides g n _).mpr fun h ↦ ?_
    exact (spine_component g n _).mp h (spine_prefix g (Nat.le_add_right _ i))

end Scale
end BRW.Merged
