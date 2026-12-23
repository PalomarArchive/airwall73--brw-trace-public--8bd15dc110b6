module

public import BRW.MergedOrderedTree
public import BRW.TreeCompletion

@[expose] public section

/-! Section 4.2. The named stars form the vertex set. Restriction of the
observed pairs to the original true pairs gives a spanning tree on this set.
Parallel labels are only forgotten in the simple adjacency relation. -/

noncomputable section
open SimpleGraph MeasureTheory LatticeProb
open scoped Classical
namespace BRW.Merged.Star
open Words
variable {T : Words} {d : ℕ} {f : TreeNames T} {S : List ℕ → Site d}

def visible (D : Observations d) (R : NamedEdge d → Prop) : SimpleGraph D.stars where
  Adj a b := a ≠ b ∧ ∃ e ∈ D.pairs, R e ∧ D.network.endpoints e = s(a.val,b.val)
  symm := by
    constructor
    rintro a b ⟨hne,e,he,hR,hs⟩
    exact ⟨hne.symm,e,he,hR,hs.trans (Sym2.eq_swap)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def genuine (S : List ℕ → Site d) (f : TreeNames T) (e : NamedEdge d) : Prop :=
  ∃ t u : Terminal T, TruePair t u ∧ namedPair S f (t,u) = e

def publicStar (S : List ℕ → Site d) (f : TreeNames T) (a : Star T) : Name × Site d :=
  (f (.inl a),S a.val)

theorem public_injective (S : List ℕ → Site d) (hf : Function.Injective f) :
    Function.Injective (publicStar S f) :=
  fun _ _ h ↦ Sum.inl.inj (hf (congrArg Prod.fst h))

theorem recorded {y : Site d} {δ : StepField d}
    (hfin : ∀ b, (bondTerminals T (position y δ) b).Finite)
    {M : BondDraw T (position y δ)}
    (hm : ∀ b, treeTruePairs T (position y δ) hfin b ⊆ M b)
    {t u : Terminal T} (h : TruePair t u) :
    (t,u) ∈ drawPairs M ∨ (u,t) ∈ drawPairs M := by
  let b := t.bond (position y δ)
  let := leftTerminalFintype T (position y δ) b (hfin b)
  let := rightTerminalFintype T (position y δ) b (hfin b)
  obtain ⟨a,ha,he⟩ := truePair_mem_bondTruePairs T (position y δ) b h rfl
    (Terminal.site_adj_toward y δ t).ne
  rcases Sym2.eq_iff.mp he with he|he
  · exact Or.inl ⟨b,a,hm b ha,Prod.ext he.1 he.2⟩
  · exact Or.inr ⟨b,a,hm b ha,Prod.ext he.1 he.2⟩

theorem actual {M : BondDraw T S}
    (hr : [] ∈ T) (hf : Function.Injective f)
    (hall : ∀ {t u : Terminal T}, TruePair t u → (t,u) ∈ drawPairs M ∨ (u,t) ∈ drawPairs M)
    (a b : Star T) :
    (visible (observeDraw S hr f M) (genuine S f)).Adj
        ⟨publicStar S f a,a,rfl⟩ ⟨publicStar S f b,b,rfl⟩ ↔
      (graph (stars T)).Adj a b := by
  constructor
  · rintro ⟨_,e,_,⟨t,u,h,rfl⟩,he⟩
    change s(publicStar S f t.carrier,publicStar S f u.carrier) =
      s(publicStar S f a,publicStar S f b) at he
    have hinj := public_injective S hf
    rcases Sym2.eq_iff.mp he with he|he
    · rw [← hinj he.1,← hinj he.2]
      exact true_adj _ _ h
    · rw [← hinj he.1,← hinj he.2]
      exact (true_adj _ _ h).symm
  · intro h
    refine ⟨fun he ↦ h.ne (public_injective S hf (congrArg Subtype.val he)),?_⟩
    have ht : ∃ t u : Terminal T, t.carrier = a ∧ u.carrier = b ∧ TruePair t u := by
      rcases h with h|h
      · obtain ⟨e,h₁,h₂,h₃⟩ := child_iff_true.mp h
        exact ⟨_,_,h₁,h₂,h₃⟩
      · obtain ⟨e,h₁,h₂,h₃⟩ := child_iff_true.mp h
        exact ⟨_,_,h₂,h₁,h₃.symm⟩
    obtain ⟨t,u,rfl,rfl,hp⟩ := ht
    rcases hall hp with h'|h'
    · exact ⟨namedPair S f (t,u),⟨_,h',rfl⟩,⟨t,u,hp,rfl⟩,rfl⟩
    · exact ⟨namedPair S f (u,t),⟨_,h',rfl⟩,⟨u,t,hp.symm,rfl⟩,Sym2.eq_swap⟩

def nameIso {M : BondDraw T S} (hr : [] ∈ T) (hf : Function.Injective f)
    (hall : ∀ {t u : Terminal T}, TruePair t u → (t,u) ∈ drawPairs M ∨ (u,t) ∈ drawPairs M) :
    graph (stars T) ≃g visible (observeDraw S hr f M) (genuine S f) where
  toEquiv := Equiv.ofInjective (publicStar S f) (public_injective S hf)
  map_rel_iff' := actual hr hf hall _ _

theorem named_tree {y : Site d} {δ : StepField d} (hr : [] ∈ T) (hc : Closed T)
    (hfin : ∀ b, (bondTerminals T (position y δ) b).Finite) :
    ∀ᵐ z ∂treeRandomization T (position y δ) hfin,
      let D := observeDraw (position y δ) hr z.1 z.2
      (visible D (genuine (position y δ) z.1)).IsTree ∧ (visible D (fun _ ↦ True)).Connected := by
  filter_upwards [treeRandomization_good T (position y δ) hfin] with z hz
  have he := nameIso hr hz.1 (recorded hfin (fun b ↦ (hz.2 b).2))
  have ht := he.isTree_iff.mp (true_spanning hr hc)
  refine ⟨ht,ht.connected.mono ?_⟩
  rintro a b ⟨h,e,he,_,hs⟩
  exact ⟨h,e,he,trivial,hs⟩

end BRW.Merged.Star
