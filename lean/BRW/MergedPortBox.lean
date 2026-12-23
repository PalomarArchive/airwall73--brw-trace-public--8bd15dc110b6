module

public import BRW.MergedPortRead
public import BRW.MergedLocalCuts

@[expose] public section

/-! Interior bonds of a spatial box have identical terminal and pair
sets in the two observations, once the box has been fully visited. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Simplified Cut
variable [ambientStar : StarDimension] {ω : SpatialSample starDim} {n : ℕ}
  {Q : Region} (X : Mix ω n)

theorem valid_before : Valid (before ω n X) := by
  rintro _ ⟨b,q,_,rfl⟩
  exact ⟨⟨q.1.val,rfl⟩,⟨q.2.val,rfl⟩,q.1.property.1.trans q.2.property.1.symm⟩

theorem valid_after : Valid (after ω n X) := by
  rintro _ ⟨_,⟨b,q,_,rfl⟩,rfl⟩
  exact ⟨⟨q.1.val,rfl⟩,⟨q.2.val,rfl⟩,
    (namedTerminal_bond (site ω) X.1 q.1.val).trans
      ((q.1.property.1.trans q.2.property.1.symm).trans (namedTerminal_bond _ X.1 q.2.val).symm)⟩

theorem Covered.edges {b : Bond} (h : Covered ω n b) :
    (before ω n X).edgesOn b = (after ω n X).edgesOn b := by
  rw [after,observeDraw_edgesOn,observedEdgesOn,long_eq X h,Equiv.finsetCongr_apply]
  ext e
  constructor
  · rintro ⟨⟨c,q,hq,rfl⟩,he⟩
    have hc : c = b := q.1.property.1.symm.trans he
    subst c
    refine mem_image.mpr ⟨h.pair q,mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    exact Prod.ext (record X q.1.val).symm (record X q.2.val).symm
  · intro he
    obtain ⟨_,ha,rfl⟩ := mem_image.mp he
    obtain ⟨q,hq,rfl⟩ := mem_map.mp ha
    refine ⟨⟨b,q,hq,Prod.ext (record X q.1.val) (record X q.2.val)⟩,?_⟩
    exact (namedTerminal_bond (site ω) X.1 _).trans (h.pair q).1.property.1

def Complete (ω : SpatialSample starDim) (n : ℕ) (Q : Region) :=
  ∀ w ∈ T ω, site ω w ∈ Q → w ∈ (G ω n).vertices

theorem Complete.covered (h : Complete ω n Q) {b : Bond} (hb : Internal Q b) :
    Covered ω n b := fun w hw hx ↦ h w hw (hb _ hx)

theorem Complete.agree (h : Complete ω n Q) : Agree Q (before ω n X) (after ω n X) := by
  refine ⟨same_root X,?_,fun _ hb ↦ (h.covered hb).ports X,fun _ hb ↦ (h.covered hb).edges X⟩
  intro v hv
  refine ⟨fun hu ↦ stars_subset X hu,?_⟩
  rintro ⟨u,rfl⟩
  let q : (G ω n).Stars :=
    ⟨u.val,h u.val u.property.1 hv,(positive (ω := ω) u.property.1).mp u.property.2⟩
  exact ⟨q,rfl⟩

end BRW.Merged.Ports
