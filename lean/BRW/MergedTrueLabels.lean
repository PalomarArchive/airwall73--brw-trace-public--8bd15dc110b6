module

public import BRW.MergedNamedStars
public import BRW.MergedWordDistance

@[expose] public section

/-! Section 4.2. The named true tree has exactly one label on every
simple edge, even if the larger candidate network has parallel edges. -/

noncomputable section
open SimpleGraph LatticeProb
namespace BRW.Merged.Star
open Words
variable {T : Words} {d : ℕ} {f : TreeNames T} {S : List ℕ → Site d}
  {t u x y : Terminal T}

private theorem forward (h : TruePair t u) (ht : t.val.2 = false) :
    u.val.2 = true ∧ u.val.1 = u.carrier.val ∧
    Child (T := stars T) t.carrier u.carrier := by
  have hu : u.val.2 = true := by simpa [ht] using h.2.symm
  refine ⟨hu,by simp [Terminal.carrier,hu],u.val.1.getLast u.property.1.1,?_⟩
  simp [Terminal.carrier,ht,hu,h.1,List.dropLast_append_getLast]

private theorem reverse (h : TruePair t u) (ht : t.val.2 = true) :
    t.val.1 = t.carrier.val ∧ Child (T := stars T) u.carrier t.carrier :=
  (forward h.symm (by simpa [ht] using h.2.symm)).2

theorem actual_unique (h : TruePair t u) (k : TruePair x y)
    (a : t.carrier = x.carrier) (b : u.carrier = y.carrier) : t = x ∧ u = y := by
  suffices t = x by
    subst x
    exact ⟨rfl,h.unique_partner k⟩
  cases ht : t.val.2 <;> cases hx : x.val.2
  · have hb := congrArg Subtype.val b
    have he : u.val.1 = y.val.1 :=
      (forward h ht).2.1.trans (hb.trans (forward k hx).2.1.symm)
    exact Subtype.ext (Prod.ext (h.1.trans (he.trans k.1.symm)) (ht.trans hx.symm))
  · have h₁ := (forward h ht).2.2.depth
    have h₂ := (reverse k hx).2.depth
    rw [a,b] at h₁
    omega
  · have h₁ := (reverse h ht).2.depth
    have h₂ := (forward k hx).2.2.depth
    rw [a,b] at h₁
    omega
  · exact Subtype.ext (Prod.ext ((reverse h ht).1.trans
      ((congrArg Subtype.val a).trans (reverse k hx).1.symm)) (ht.trans hx.symm))

private theorem oriented {M : BondDraw T S} (h : (t,u) ∈ drawPairs M) :
    t.site S = (bondEnds (t.bond S)).1 ∧ u.site S ≠ (bondEnds (u.bond S)).1 := by
  obtain ⟨b,p,_,e⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [p.1.property.1,p.2.property.1]
  exact ⟨p.1.property.2,p.2.property.2⟩

private theorem original {M : BondDraw T S} {hr : [] ∈ T} (hf : Function.Injective f)
    (h : namedPair S f (t,u) ∈ (observeDraw S hr f M).pairs) : (t,u) ∈ drawPairs M := by
  obtain ⟨p,hp,he⟩ := h
  have e : p = (t,u) := Prod.ext (namedTerminal_injective S hf (congrArg Prod.fst he))
    (namedTerminal_injective S hf (congrArg Prod.snd he))
  exact e ▸ hp

theorem labels {M : BondDraw T S} (hr : [] ∈ T) (hf : Function.Injective f) :
    let D := observeDraw S hr f M
    Set.InjOn D.network.endpoints {e ∈ D.pairs | genuine S f e} := by
  intro D
  rintro e ⟨he,t,u,h,rfl⟩ g ⟨hg,x,y,k,rfl⟩ hs
  change s(publicStar S f t.carrier,publicStar S f u.carrier) =
    s(publicStar S f x.carrier,publicStar S f y.carrier) at hs
  have hi := public_injective S hf
  rcases Sym2.eq_iff.mp hs with hs|hs
  · obtain ⟨rfl,rfl⟩ := actual_unique h k (hi hs.1) (hi hs.2)
    rfl
  · obtain ⟨rfl,rfl⟩ := actual_unique h k.symm (hi hs.1) (hi hs.2)
    exact ((oriented (original hf he)).2 (oriented (original hf hg)).1).elim

end BRW.Merged.Star
