module

public import BRW.SimplifiedDimerRankedEndpoint
public import BRW.SimplifiedDimerMarkReadout

@[expose] public section

/-! Compare the genuine spatial endpoint window with all ports of its
canonical ordinary filling. The sole additional vertex is the hidden
vacancy. Outside its spatial box there is no correction to the observed
incidence table, including the formal root. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A real parent-closed endpoint prefix contains the parent of each
of its nonroot particles. -/
theorem EndpointCode.real_prefix (c : EndpointCode d) {w u : List ℕ} (hw : w∈c.1.parents) (pre : u <+: w) : u∈c.1.parents := by
  have h := (c.1.rootSide w).mp hw
  obtain ⟨l,eq⟩ := pre
  exact (c.1.rootSide u).mpr ⟨Descriptive.Tree.mem_of_append (eq.symm ▸ h.1 : u++l∈ordinaryTree c.1.degree),fun k ↦ h.2 (k.trans ⟨l,eq⟩)⟩

omit [NeZero d] in
/-- Site rows of an original finite spatial record are precisely its
retained particles in the box; the vacancy itself has no particle row. -/
theorem EndpointCode.windowSite_iff (c : EndpointCode d) (s : Dir d) (B : Finset (Site d)) (w : List ℕ) (x : Site d) :
    windowSite (finiteWindow B (c.record s)) w=some x ↔ w∈c.1.parents ∧ position 0 (c.steps s) w=x ∧ x∈B := by
  by_cases hw : w∈c.1.parents
  · have notgap := ((c.1.rootSide w).mp hw).2
    by_cases hB : position 0 (c.steps s) w∈B
    · simp only [windowSite,finiteWindow,EndpointCode.record,notgap,ite_false,hw,ite_true,entry,hB,Option.some.injEq,true_and]
      exact ⟨fun e ↦ ⟨e,e ▸ hB⟩,And.left⟩
    · simp [windowSite,finiteWindow,EndpointCode.record,notgap,hw,entry,hB]
      rintro rfl; exact hB
  · by_cases gap : c.1.exitWord <+: w <;> simp [windowSite,finiteWindow,EndpointCode.record,gap,hw,entry]

/-- Every visible real colony uses its true representative in the finite
endpoint. Its ancestral path may otherwise extend outside the box. -/
theorem EndpointCode.windowOwner_eq (c : EndpointCode d) (s : Dir d) (B : Finset (Site d)) (w : List ℕ) (hw : w∈c.1.parents)
    (hB : sites (base (position 0 (c.steps s) w))⊆B) :
    windowOwner (finiteWindow B (c.record s)) w=owner 0 (c.steps s) w := by
  induction w using List.reverseRecOn with
  | nil => simp [windowOwner,owner]
  | append_singleton u k ih =>
    have hp := c.real_prefix hw (List.prefix_append u [k])
    let v := u++[k]
    have eq : windowInternal (finiteWindow B (c.record s)) u v ↔ base (position 0 (c.steps s) u)=base (position 0 (c.steps s) v) := by
      constructor
      · rintro ⟨x,y,hx,hy,he⟩
        rw [((c.windowSite_iff ..).mp hx).2.1,((c.windowSite_iff ..).mp hy).2.1,he]
      · intro he
        exact ⟨_,_,(c.windowSite_iff ..).mpr ⟨hp,rfl,hB ((base_eq_iff ..).mp he)⟩,(c.windowSite_iff ..).mpr ⟨hw,rfl,hB (mem_sites_base _)⟩,he⟩
    simp only [windowOwner,List.reverseRecOn_concat,owner_child]
    by_cases he : base (position 0 (c.steps s) u)=base (position 0 (c.steps s) v)
    · rw [ite_eq_left (eq.mpr he),ite_eq_left he]; exact ih hp (he.symm ▸ hB)
    · rw [ite_eq_right (mt eq.mp he),ite_eq_right he]

/-- The external or formal port of a complete ordinary filling, in the
original ordered-particle coordinates, including the unsampled vacancy. -/
def filledPort (hd : 2≤d) (X : Ord.Sample d) (r : List ℕ) : PortKey → Site d × Site d → Prop
  | none,xy => r=[] ∧ xy=((formalRootPort hd).inside,(formalRootPort hd).outside)
  | some (u,v),xy => u∈ordinaryTree X.1 ∧ v∈ordinaryTree X.1 ∧ ((∃ k, v=u++[k]) ∨ ∃ k, u=v++[k]) ∧
    owner 0 X.2 u=r ∧ owner 0 X.2 v≠r ∧ xy=(position 0 X.2 u,position 0 X.2 v)

/-- A spatial window away from the vacancy reads exactly the physical
row of every addressed port of the complete ordinary filling at this
representative, with both endpoint sites and the root mark retained. -/
theorem EndpointCode.windowPort_iff (c : EndpointCode d) (s : Dir d) (hd : 2≤d) (B : Finset (Site d)) (r : List ℕ) (a : Site d)
    (hr : base (position 0 (c.steps s) r)=a) (halo : withNeighbours (sites a)⊆B)
    (distant : position 0 (c.steps s) c.1.exitWord∉B) (q : PortKey) (xy : Site d × Site d) :
    windowPort hd (finiteWindow B (c.record s)) a r q xy ↔ filledPort hd (c.sample s) r q xy := by
  cases q with
  | none => rfl
  | some q =>
    obtain ⟨u,v⟩ := q
    have inside : sites a⊆B := fun _ h ↦ halo (mem_union_left _ h)
    have real (w : List ℕ) (hw : w∈ordinaryTree (c.sample s).1) (vis : position 0 (c.steps s) w∈B) : w∈c.1.parents := by
      have m := (Set.ext_iff.mp (c.sample_words s) w).mp hw
      rcases mem_insert.mp m with h|h
      · exact (distant (h ▸ vis)).elim
      · exact h
    constructor
    · rintro ⟨wu,wv,hx,hy,own,adj⟩
      obtain ⟨hu,su,_⟩ := (c.windowSite_iff ..).mp wu
      obtain ⟨hv,sv,_⟩ := (c.windowSite_iff ..).mp wv
      have ba := (congrArg base su).trans hx
      have key := (c.windowOwner_eq s B u hu (ba.symm ▸ inside)).symm.trans own
      exact ⟨((c.1.rootSide u).mp hu).1,((c.1.rootSide v).mp hv).1,adj,key,fun eq ↦ hy ((congrArg base sv).symm.trans (((owner_adj_iff (c.steps s) adj).mp (key.trans eq.symm)).symm.trans ba)),Prod.ext su.symm sv.symm⟩
    · rintro ⟨hu,hv,adj,key,other,rfl⟩
      have ba := (owner_base 0 (c.steps s) u).symm.trans ((congrArg (fun w ↦ base (position 0 (c.steps s) w)) key).trans hr)
      have src : position 0 (c.steps s) u∈sites a := ba ▸ mem_sites_base _
      have step : (lattice d).Adj (position 0 (c.steps s) u) (position 0 (c.steps s) v) := by
        rcases adj with ⟨k,rfl⟩ | ⟨k,rfl⟩
        · exact position_child_adj _ _ _ _
        · exact (position_child_adj _ _ _ _).symm
      have vis := endpoints_mem_withNeighbours (sites a) step (.inl src)
      have ureal := real u hu (halo vis.1)
      exact ⟨(c.windowSite_iff ..).mpr ⟨ureal,rfl,halo vis.1⟩,(c.windowSite_iff ..).mpr ⟨real v hv (halo vis.2),rfl,halo vis.2⟩,ba,
        fun h ↦ other (((owner_adj_iff (c.steps s) adj).mpr (ba.trans h.symm)).symm.trans key),
        (c.windowOwner_eq s B u ureal (ba.symm ▸ inside)).trans key,adj⟩

end BRW.Simplified.Dimer
