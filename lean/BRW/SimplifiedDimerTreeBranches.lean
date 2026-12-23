module

public import BRW.SimplifiedDimerTreeEntrance
public import Mathlib.Data.List.Chain

@[expose] public section

/-! At every entrance of a finite named tree, the descendants split
without overlap into the current colony and the branches at all its real
outgoing incidences. This construction also works after a far-side reroot. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer.NamedTreeInventory
variable {n d : ℕ} [NeZero d] {hd : 2≤d} (T : NamedTreeInventory hd n)

/-- Vertices whose simple root path continues the path to the given colony. -/
abbrev Below (i : Fin n) := {u : Fin n // (T.path i).support <+: (T.path u).support}

/-- All real outgoing incidences at this entrance, with their distinct neighbour-name labels. -/
abbrev Children (i : Fin n) := {k : Fin n // T.graph.Adj i k ∧ k.val≠T.entrance i}

/-- Removing the last edge of the extended graph path gives exactly the original path. -/
theorem child_support {i : Fin n} (k : T.Children i) : (T.path k.val).support=(T.path i).support++[k.val] := by
  rw [(T.path_child i k k.property.1 k.property.2).1,Walk.support_concat]

/-- Forget the initial branch tag of a descendant, keeping its actual name index. -/
def belowChild {i : Fin n} (k : T.Children i) (u : T.Below k.val) : T.Below i :=
  ⟨u.val,((T.child_support k).symm ▸ List.prefix_append (T.path i).support [k.val]).trans u.property⟩

/-- An actual strict descendant selects its unique immediate outgoing neighbour at this entrance. -/
theorem descendant_child {i u : Fin n} (h : (T.path i).support <+: (T.path u).support) (hne : u≠i) :
    ∃ k : T.Children i, (T.path k.val).support <+: (T.path u).support := by
  obtain ⟨tail,he⟩ := h
  cases tail with
  | nil =>
    rw [List.append_nil] at he
    have last (v) : (T.path v).support.getLast?=some v := by simp [List.getLast?_eq_getLast_of_ne_nil]
    exact (hne (Option.some.inj ((last u).symm.trans ((congrArg List.getLast? he.symm).trans (last i))))).elim
  | cons k rest =>
    have chain := (List.isChain_append.mp (he.symm ▸ (T.path u).isChain_adj_support)).2.2
    have adj : T.graph.Adj i k := chain i (by simp [List.getLast?_eq_getLast_of_ne_nil]) k (by simp)
    have nd := (T.path_unique u).1.support_nodup
    have absent : k∉(T.path i).support := fun h ↦ (List.disjoint_of_nodup_append (he.symm ▸ nd)) h (List.mem_cons_self ..)
    have out : k.val≠T.entrance i := by
      unfold entrance; split
      next => exact k.isLt.ne
      next => intro eq; exact absent ((Fin.ext eq).symm ▸ (T.path i).getVert_mem_support _)
    let c : T.Children i := ⟨k,adj,out⟩
    refine ⟨c,?_⟩; rw [T.child_support c]; exact ⟨rest,by simpa [List.append_assoc,c] using he⟩

/-- The vertex set below one entrance is bijective to its root plus the disjoint union of all actual child branches. -/
def belowEquiv (i : Fin n) : Option ((k : T.Children i) × T.Below k.val) ≃ T.Below i := by
  let f : Option ((k : T.Children i) × T.Below k.val) → T.Below i
    | none => ⟨i,List.prefix_refl _⟩
    | some ⟨k,u⟩ => T.belowChild k u
  have noRoot (k : T.Children i) (u : T.Below k.val) : u.val≠i := by
    intro eq
    have h := u.property.length_le
    rw [eq,T.child_support k,List.length_append,List.length_singleton] at h
    omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (_ | ⟨a,u⟩) (_ | ⟨b,v⟩) hh
    · rfl
    · exact (noRoot b v (congrArg Subtype.val hh).symm).elim
    · exact (noRoot a u (congrArg Subtype.val hh)).elim
    · have uv : u.val=v.val := congrArg Subtype.val hh
      obtain ⟨u,hu⟩ := u; obtain ⟨v,hv⟩ := v
      change u=v at uv
      have hp := List.prefix_iff_eq_take.mp hu
      have hq := List.prefix_iff_eq_take.mp hv
      rw [T.child_support a,uv,List.length_append,List.length_singleton] at hp
      rw [T.child_support b,List.length_append,List.length_singleton] at hq
      have ab : a=b := Subtype.ext (List.singleton_inj.mp (List.append_cancel_left (hp.trans hq.symm)))
      subst b; subst v; rfl
  · intro u; by_cases eq : u.val=i
    · exact ⟨none,Subtype.ext eq.symm⟩
    · obtain ⟨k,hk⟩ := T.descendant_child u.property eq
      exact ⟨some ⟨k,⟨u.val,hk⟩⟩,Subtype.ext rfl⟩

end BRW.Simplified.Dimer.NamedTreeInventory
