module

public import BRW.SimplifiedDimerPublicProbes
public import BRW.SimplifiedDimerRayIntegral

@[expose] public section

/-! Every public generator, including both marks of a displayed fixed edge, is recovered by the finite spatial reader on the actual infinite genealogy. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- The named dimer rows published by the true Kesten experiment are exactly the rows of its living particles. -/
theorem sampled_dimer_iff (hd : 2≤d) (Z : MarkedInput d) (n : Name) (a : Site d) :
    (n,a)∈(sampledObservation hd Z).dimers ↔ ∃ w, w∈kestenTree Z.1.1 ∧ wordName Z w=n ∧ base (position 0 Z.1.2 w)=a := by
  rw [←decode_publicListing hd Z]
  change (∃ w, (if w∈kestenTree Z.1.1 then Sum.inr (wordName Z w,base (position 0 Z.1.2 w)) else Sum.inl ())=Sum.inr (n,a)) ↔ _
  constructor
  · rintro ⟨w,h⟩; split at h
    next hw => exact ⟨w,hw,Prod.mk.inj (Sum.inr.inj h)⟩
    next => contradiction
  · rintro ⟨w,hw,hn,hx⟩; exact ⟨w,by rw [ite_eq_left hw,hn,hx]⟩

/-- Every displayed fixed row on the actual tree, with its two marks and its physical orientation. -/
theorem sampled_fixed_iff (hd : 2≤d) (Z : MarkedInput d) (n m : Name) (x y : Site d) (l r : Bool) :
    (n,m,x,y,l,r)∈(sampledObservation hd Z).fixed ↔ ∃ u v,
      listedFixed hd Z u v ∧ wordName Z u=n ∧ wordName Z v=m ∧ position 0 Z.1.2 u=x ∧ position 0 Z.1.2 v=y ∧
      wordMark hd Z u (some (u,v))=l ∧ wordMark hd Z v (some (v,u))=r := by
  rw [←decode_publicListing hd Z]
  change (∃ q : List ℕ × List ℕ, (if listedFixed hd Z q.1 q.2 then Sum.inr _ else Sum.inl ())=Sum.inr (n,m,x,y,l,r)) ↔ _
  constructor
  · rintro ⟨⟨u,v⟩,h⟩; split at h
    next good => exact ⟨u,v,good,by simpa only [Prod.mk.injEq] using Sum.inr.inj h⟩
    next => contradiction
  · rintro ⟨u,v,good,rfl,rfl,rfl,rfl,rfl,rfl⟩; exact ⟨(u,v),by simp only [ite_eq_left good]⟩

/-- Read a spatial generator of the complete public marked cut in the
infinite Kesten experiment. All tests of a fixed physical row use the
same two public names and the actual conditional marks at its ends. -/
theorem PublicProbe.on_ray (q : PublicProbe d) (hd : 2≤d) (Z : MarkedInput d) (n t : ℕ)
    (finite : (rayRootKeys Z.1 n).Finite) (bound : (rayRootKeys Z.1 n).ncard≤t)
    (vis : q.sites⊆latticeCube 0 (2*(t:ℝ))) (e : Name × Name × Site d × Site d) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    q.window hd Q (kestenView (cutWindow Q) Z) (raySlot Z.1.1 n) e ↔ q.holds (sampledObservation hd Z,rayRootNames Z n,e) := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let V := kestenView B Z
  have sites : V.1.1=kestenWindow B Z.1 := kesten_fullRead_sites ..
  have row (w : List ℕ) (x : Site d) : windowSite V.1.1 w=some x ↔ w∈kestenTree Z.1.1 ∧ position 0 Z.1.2 w=x ∧ x∈B := sites ▸ windowSite_kesten B Z.1 w x
  have name {w : List ℕ} {x : Site d} (hw : w∈kestenTree Z.1.1) (p : position 0 Z.1.2 w=x) (inside : x∈Q) :
      readName V w=wordName Z w := by
    change Z.2.1 (windowOwner V.1.1 w)=Z.2.1 (owner 0 Z.1.2 w)
    rw [sites,windowOwner_kesten _ _ _ hw (p.symm ▸ dimer_visible Q (mem_union_left _ inside))]
  have bit {w : List ℕ} {x : Site d} (hw : w∈kestenTree Z.1.1) (p : position 0 Z.1.2 w=x) (inside : x∈Q) (key : PortKey) :
      readMark hd V x w key=wordMark hd Z w key := by
    change decide (_∈windowMarks hd (base x) (windowOwner V.1.1 w) V.1.1 Z.2.2)=_
    rw [sites,cutWindow_marks hd Q Z w hw x p (mem_union_left _ inside)]; rfl
  have cover {x : Site d} (h : x∈Q) : x∈B := mem_union_left _ (mem_union_left _ h)
  cases q with
  | dimer a H _ =>
    have near {x : Site d} (eq : base x=a) : x∈Q := vis (eq ▸ mem_sites_base x)
    constructor
    · rintro ⟨w,x,r,h,m⟩; obtain ⟨live,p,_⟩ := (row w x).mp r
      exact ⟨_,(sampled_dimer_iff ..).mpr ⟨w,live,rfl,(congrArg base p).trans h⟩,(name live p (near h)) ▸ m⟩
    · rintro ⟨a',member,m⟩; obtain ⟨w,hw,rfl,h⟩ := (sampled_dimer_iff ..).mp member
      exact ⟨w,_,(row ..).mpr ⟨hw,rfl,cover (near h)⟩,h,(name hw rfl (near h)).symm ▸ m⟩
  | root H _ =>
    have root := bit (w := []) (x := 0) (spine_mem_kestenTree Z.1.1 0) (position_nil ..) (vis (mem_singleton_self _)) none
    change (Z.2.1 [],readMark hd V 0 [] none)∈H ↔ (wordName Z [],wordMark hd Z [] none)∈H
    rw [root]; simp [wordName,owner]
  | fixed x y l r H _ =>
    have hx : x∈Q := vis (mem_insert_self ..)
    have hy : y∈Q := vis (mem_insert_of_mem (mem_singleton_self _))
    constructor
    · rintro ⟨marked,cross,u,v,adj,ru,rv,lu,lv,names⟩
      obtain ⟨hu,px,_⟩ := (row ..).mp ru; obtain ⟨hv,py,_⟩ := (row ..).mp rv
      rw [bit hu px hx] at lu; rw [bit hv py hy] at lv
      have other : owner 0 Z.1.2 u≠owner 0 Z.1.2 v := fun he ↦ cross ((congrArg base px).symm.trans (((owner_adj_iff Z.1.2 adj).mp he).trans (congrArg base py)))
      refine ⟨_,_,(sampled_fixed_iff ..).mpr ⟨u,v,⟨hu,hv,adj,other,by rw [lu,lv]; exact marked⟩,rfl,rfl,px,py,lu,lv⟩,?_⟩
      rwa [←name hu px hx,←name hv py hy]
    · rintro ⟨a,b,member,names⟩
      obtain ⟨u,v,⟨hu,hv,adj,other,marked⟩,rfl,rfl,px,py,lu,lv⟩ := (sampled_fixed_iff ..).mp member
      have cross : base x≠base y := fun he ↦ other ((owner_adj_iff Z.1.2 adj).mpr ((congrArg base px).trans (he.trans (congrArg base py).symm)))
      refine ⟨lu ▸ lv ▸ marked,cross,u,v,adj,(row ..).mpr ⟨hu,px,cover hx⟩,(row ..).mpr ⟨hv,py,cover hy⟩,(bit hu px hx _).trans lu,(bit hv py hy _).trans lv,?_⟩
      rwa [name hu px hx,name hv py hy]
  | side H _ =>
    have side : windowRootNames Q V.1.1 Z.2.1 (spine Z.1.1 (n+1))=rayRootNames Z n := by rw [sites]; exact window_root_names_eq Z n t finite bound
    change (∃ w x, ¬spine Z.1.1 (n+1) <+: w ∧ windowSite V.1.1 w=some x ∧ x∈Q ∧ readName V w∈H) ↔ ∃ a∈rayRootNames Z n, a∈H
    rw [←side]
    exact ⟨fun ⟨w,x,h,r,inQ,m⟩ ↦ ⟨_,⟨w,x,h,r,inQ,rfl⟩,m⟩,fun ⟨_,⟨w,x,h,r,inQ,rfl⟩,m⟩ ↦ ⟨w,x,h,r,inQ,m⟩⟩
  | bond H hm => rfl

end BRW.Simplified.Dimer
