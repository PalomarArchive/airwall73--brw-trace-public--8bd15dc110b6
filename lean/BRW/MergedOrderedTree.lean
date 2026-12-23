module

public import BRW.StarTerminals
public import BRW.Tree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! Rooted word trees and the spanning tree left after deleting nonroot
leaves. Every original parent-child edge separates two prefix classes. -/

noncomputable section
open SimpleGraph
namespace BRW.Merged

abbrev Words := Set (List ℕ)

namespace Words
variable {T : Words}

def Closed (T : Words) : Prop :=
  ∀ u i, u ++ [i] ∈ T → u ∈ T

def Child (u v : T) : Prop := ∃ i, v.val = u.val ++ [i]

theorem Child.ne {u v : T} (h : Child u v) : u ≠ v := by
  rintro rfl
  obtain ⟨_,he⟩ := h
  have hh := congrArg List.length he
  simp at hh

def graph (T : Words) : SimpleGraph T where
  Adj u v := Child u v ∨ Child v u
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ h.elim (fun e ↦ e.ne rfl) (fun e ↦ e.ne rfl)⟩

theorem from_root (hr : [] ∈ T) (hT : Closed T) (u : T) :
    (graph T).Reachable ⟨[],hr⟩ u := by
  obtain ⟨w,hw⟩ := u
  induction w using List.reverseRecOn with
  | nil => exact Reachable.rfl
  | append_singleton w i ih =>
    have hp := hT w i hw
    have ha : (graph T).Adj ⟨w,hp⟩ ⟨w ++ [i],hw⟩ := Or.inl ⟨i,rfl⟩
    exact (ih hp).trans ha.reachable

private theorem same_branch {u v w x : T} (h : Child u v) (hg : Child w x)
    (hne : s(w,x) ≠ s(u,v)) : (v.val <+: w.val) ↔ (v.val <+: x.val) := by
  obtain ⟨i,hi⟩ := hg
  have hx : w.val ++ [i] ≠ v.val := by
    intro he
    obtain ⟨j,hj⟩ := h
    have hw : w = u := Subtype.ext (List.append_singleton_inj.mp (he.trans hj)).1
    exact hne (Sym2.eq_iff.mpr (.inl ⟨hw,Subtype.ext (hi.trans he)⟩))
  rw [hi]
  refine ⟨fun hp ↦ hp.trans (List.prefix_append _ _),fun hp ↦ ?_⟩
  have hl : v.val.length ≤ w.val.length := by
    by_contra! hn
    exact hx (hp.eq_of_length_le (by simp; omega)).symm
  rw [List.prefix_iff_eq_take] at hp ⊢
  simpa only [List.take_append_of_le_length hl] using hp

theorem separates {u v : T} (h : Child u v) {w x : T}
    (hr : ((graph T).deleteEdges {s(u,v)}).Reachable w x) :
    (v.val <+: w.val) ↔ (v.val <+: x.val) := by
  obtain ⟨q⟩ := hr
  induction q with
  | nil => rfl
  | @cons w y x ha q ih =>
    refine Iff.trans ?_ ih
    have hne : s(w,y) ≠ s(u,v) := (SimpleGraph.deleteEdges_adj.mp ha).2
    rcases ha.1 with h₁ | h₂
    · exact same_branch h h₁ hne
    · exact (same_branch h h₂ (by rwa [Sym2.eq_swap])).symm

theorem bridge {u v : T} (h : Child u v) : (graph T).IsBridge s(u,v) := by
  rw [isBridge_iff]
  intro hr
  have hh := ((separates h hr).mpr (List.prefix_refl _)).length_le
  obtain ⟨_,he⟩ := h
  simp [he] at hh

theorem is_tree (hr : [] ∈ T) (hT : Closed T) : (graph T).IsTree := by
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨_,from_root hr hT⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  rintro u v (h|h)
  · exact bridge h
  · rw [Sym2.eq_swap]
    exact bridge h

def stars (T : Words) : Words := {w ∈ T | IsStar T w}

theorem closed_stars (hT : Closed T) : Closed (stars T) :=
  fun u i h ↦ ⟨hT u i h.1,Or.inr ⟨i,h.1⟩⟩

theorem true_spanning (hr : [] ∈ T) (hT : Closed T) : (graph (stars T)).IsTree :=
  is_tree ⟨hr,Or.inl rfl⟩ (closed_stars hT)

theorem child_iff_true {u v : Star T} :
    Child (T := stars T) u v ↔ ∃ h : IsTreeEdge T v.val,
      (parentTerminal h).carrier = u ∧ (childTerminal h v.property.2).carrier = v ∧
        TruePair (parentTerminal h) (childTerminal h v.property.2) := by
  constructor
  · rintro ⟨i,hi⟩
    have h : IsTreeEdge T v.val :=
      ⟨by simp [hi],v.property.1,by simpa [hi] using u.property.1⟩
    exact ⟨h,Subtype.ext (by change v.val.dropLast = _; simp [hi]),rfl,
      truePair_parent_child h v.property.2⟩
  · rintro ⟨h,he,_⟩
    refine ⟨v.val.getLast h.1,?_⟩
    rw [← he]
    exact (List.dropLast_append_getLast h.1).symm

theorem true_adj (t u : Terminal T) (h : TruePair t u) :
    (graph (stars T)).Adj t.carrier u.carrier := by
  have dir (l r : Terminal T) (hl : l.val.2 = false) (hr : r.val.2 = true)
      (he : l.val.1 = r.val.1) : Child (T := stars T) l.carrier r.carrier := by
    refine ⟨r.val.1.getLast r.property.1.1,?_⟩
    simp [Terminal.carrier,hl,hr,he,List.dropLast_append_getLast]
  cases ht : t.val.2
  · exact Or.inl (dir _ _ ht (by simpa [ht] using h.2.symm) h.1)
  · exact Or.inr (dir _ _ (by simpa [ht] using h.2.symm) ht h.1.symm)

theorem ordinary_closed (b : OffspringField) : Closed (ordinaryTree b : Words) :=
  fun w i h ↦ ((child_mem_ordinaryTree b w i).mp h).1

theorem kesten_true_tree (g : KestenSample) :
    (graph (stars (kestenTree g : Words))).IsTree :=
  true_spanning (root_mem_ordinaryTree _) (ordinary_closed _)

end Words
end BRW.Merged
