module

public import BRW.SimplifiedDimerWindowOwners

@[expose] public section

/-! All external incidence keys and physical bonds of a visible colony
are read inside that dimer and its neighbouring sites. This includes the
separately marked formal root incidence. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- Every particle and its owner lie in the same physical dimer. -/
theorem owner_base (x : Site d) (δ : StepField d) (w : List ℕ) :
    base (position x δ (owner x δ w))=base (position x δ w) := by
  induction w using List.reverseRecOn with
  | nil => simp [owner]
  | append_singleton u k ih =>
    rw [owner_child]; split
    next he => exact ih.trans he
    next => rfl

/-- Across a true parent-child edge colony keys differ exactly when the physical dimer changes. -/
theorem owner_adj_iff (δ : StepField d) {u v : List ℕ}
    (h : (∃ k, v=u++[k]) ∨ ∃ k, u=v++[k]) :
    owner 0 δ u=owner 0 δ v ↔ base (position 0 δ u)=base (position 0 δ v) := by
  refine ⟨fun he ↦ (owner_base 0 δ u).symm.trans ((congrArg (fun w ↦ base (position 0 δ w)) he).trans (owner_base 0 δ v)),?_⟩
  rcases h with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · intro he; rw [owner_child,ite_eq_left he]
  · intro he; rw [owner_child,ite_eq_left he.symm]

/-- Port and its physical sites read in the addressed local record. -/
def windowPort (hd : 2≤d) (W : Window d) (a : Site d) (r : List ℕ) : PortKey → Site d × Site d → Prop
  | none,xy => r=[] ∧ xy=((formalRootPort hd).inside,(formalRootPort hd).outside)
  | some (u,v),xy => windowSite W u=some xy.1 ∧ windowSite W v=some xy.2 ∧
    base xy.1=a ∧ base xy.2≠a ∧ windowOwner W u=r ∧ ((∃ k, v=u++[k]) ∨ ∃ k, u=v++[k])

/-- Local port rows recover both the actual incidence key and its actual bond for every colony whose dimer and its neighbours are visible. -/
theorem windowPort_kesten (hd : 2≤d) (B : Finset (Site d)) (ω : SpatialSample d) (r : List ℕ) (a : Site d)
    (hr : base (position 0 ω.2 r)=a) (hB : withNeighbours (sites a)⊆B) (q : PortKey) (xy : Site d × Site d) :
    windowPort hd (kestenWindow B ω) a r q xy ↔ hasPortKey ω r q ∧ xy=keyBond hd ω q := by
  cases q with
  | none => rfl
  | some q =>
    obtain ⟨u,v⟩ := q
    have sitesB : sites a⊆B := fun _ h ↦ hB (mem_union_left _ h)
    constructor
    · rintro ⟨hu,hv,hx,hy,ho,hadj⟩
      obtain ⟨hu,su,_⟩ := (windowSite_kesten ..).mp hu
      obtain ⟨hv,sv,_⟩ := (windowSite_kesten ..).mp hv
      have baseU := (congrArg base su).trans hx
      have key := (windowOwner_kesten B ω u hu (baseU.symm ▸ sitesB)).symm.trans ho
      exact ⟨⟨hu,hv,hadj,key,fun eq ↦ hy ((congrArg base sv).symm.trans (((owner_adj_iff ω.2 hadj).mp (key.trans eq.symm)).symm.trans baseU))⟩,Prod.ext su.symm sv.symm⟩
    · rintro ⟨⟨hu,hv,hadj,key,other⟩,rfl⟩
      have baseU := (owner_base 0 ω.2 u).symm.trans ((congrArg (fun w ↦ base (position 0 ω.2 w)) key).trans hr)
      have src : position 0 ω.2 u∈sites a := baseU ▸ mem_sites_base _
      have hxy : (lattice d).Adj (position 0 ω.2 u) (position 0 ω.2 v) := by
        rcases hadj with ⟨k,rfl⟩ | ⟨k,rfl⟩
        · exact position_child_adj _ _ _ _
        · exact (position_child_adj _ _ _ _).symm
      have visible := endpoints_mem_withNeighbours (sites a) hxy (.inl src)
      exact ⟨(windowSite_kesten ..).mpr ⟨hu,rfl,hB visible.1⟩,(windowSite_kesten ..).mpr ⟨hv,rfl,hB visible.2⟩,baseU,
        fun h ↦ other (((owner_adj_iff ω.2 hadj).mpr (baseU.trans h.symm)).symm.trans key),
        (windowOwner_kesten B ω u hu (baseU.symm ▸ sitesB)).trans key,hadj⟩

end BRW.Simplified.Dimer
