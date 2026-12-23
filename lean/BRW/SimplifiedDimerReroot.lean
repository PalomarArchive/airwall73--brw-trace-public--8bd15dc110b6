module

public import BRW.SimplifiedReverseGeometry
public import BRW.SimplifiedStoppedDimer

@[expose] public section

/-! The boundary of a genuine stopped dimer tree after changing the entrance.
The selected leaf receives the old entrance port. All other external labels
retain both physical endpoints, including labels on repeated bonds. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A stopped boundary word has no first exit strictly below it. -/
theorem exit_no_descendant {a x : Site d} {X : Ord.Sample d} {v : List ℕ} (h : v∈exits a x X)
    {t : List ℕ} (ht : t≠[]) : v++t ∉ exits a x X := by
  intro hh
  exact h.2.2.1 (hh.2.2.2 _ (List.prefix_append ..) (by simp [ht]))

/-- Each old path vertex remains inside, with its ancestors inside, after changing the entrance. -/
theorem reversed_interior {a x y : Site d} {X : Ord.Sample d} {v : List ℕ}
    (hv : v∈exits a x X) (hy : y=position x X.2 v.dropLast) (s t : Dir d)
    (l r : List ℕ) (k : ℕ) (hs : v=l++k::r) :
    r.reverse ∈ interior a y (rerootFields v s t X) := by
  let Y := rerootFields v s t X
  have hi (l r : List ℕ) (k : ℕ) (hs : v=l++k::r) : position x X.2 l ∈ sites a :=
    hv.2.2.2 _ (hs ▸ List.prefix_append ..) (by rw [hs]; simp)
  induction r generalizing l k with
  | nil =>
    have hh : v.dropLast=l := by simp [hs]
    exact root_interior (by simpa [hy,hh] using hi l [] k hs) Y
  | cons j r ih =>
    have hs' : v=(l++[k])++j::r := by simpa using hs
    obtain ⟨hp,hm⟩ := reversed_owners X x y v s t hv.2.1 hy l (j::r) k hs
    rw [List.reverse_cons] at hp hm ⊢
    exact (child_interior ..).mpr ⟨ih _ _ hs',((child_mem_ordinaryTree ..).mp hm).2,hp ▸ hi l _ k hs⟩

/-- Reversal changes the terminal direction to the old entrance direction
and attaches the replacement exit at the old entrance site. -/
theorem reversed_exit {a : Site d} (fromPort toPort : Port a) (X : Ord.Sample d) (v : List ℕ)
    (hv : v∈exits a fromPort.inside X) (hy : toPort.inside=position fromPort.inside X.2 v.dropLast)
    (hd : X.2 v=outwardStep toPort) :
    let Y := rerootFields v (outwardStep toPort) (outwardStep fromPort) X
    v.reverse ∈ exits a toPort.inside Y ∧
      position toPort.inside Y.2 v.reverse.dropLast = fromPort.inside ∧
      position toPort.inside Y.2 v.reverse = fromPort.outside := by
  obtain ⟨k,r,rfl⟩ := List.exists_cons_of_ne_nil hv.1
  let s := outwardStep toPort
  let t := outwardStep fromPort
  let v := k::r
  let Y := rerootFields v s t X
  obtain ⟨hp,_⟩ := reversed_owners X fromPort.inside toPort.inside v s t hv.2.1 hy [] r k rfl
  have hstart : position toPort.inside Y.2 r.reverse=fromPort.inside := by simpa using hp
  have hdir := rerootFields_step v v s t X
  have he : reverseEdge v v=v.reverse := by simpa using reverseEdge_below v []
  rw [he,rerootStep,ite_eq_left rfl,show X.2 v=s from hd,Equiv.swap_apply_left] at hdir
  have hend : position toPort.inside Y.2 (r.reverse++[k]) = fromPort.outside := by
    rw [position_child,hstart,show Y.2 (r.reverse++[k])=t by simpa [v] using hdir]
    exact outwardStep_spec _
  have hdeg := rerootFields_degree v [] s t X
  rw [show reverseAddress v []=r.reverse from reverseAddress_owner [] r k] at hdeg
  simp only [List.reverse_cons,List.dropLast_concat]
  refine ⟨(child_exit ..).mpr ⟨reversed_interior hv hy _ _ [] r k rfl,?_,hend ▸ fromPort.outside_notMem⟩,hstart,hend⟩
  rw [show (rerootFields (k::r) (outwardStep toPort) (outwardStep fromPort) X).1 r.reverse=X.1 [] from hdeg]
  exact path_child_legal hv.2.1 (l := []) rfl

/-- On a side branch, both first exits and internal particles are preserved at every depth. -/
theorem reversed_side_boundary {a x y : Site d} (X : Ord.Sample d) (l r : List ℕ) (k j : ℕ) (s t : Dir d)
    (hv : l++k::r ∈ exits a x X) (hy : y=position x X.2 (l++k::r).dropLast) (hj : j≠k) (u : List ℕ) :
    let Y := rerootFields (l++k::r) s t X
    (r.reverse++j::u ∈ interior a y Y ↔ l++j::u ∈ interior a x X) ∧
    (r.reverse++j::u ∈ exits a y Y ↔ l++j::u ∈ exits a x X) := by
  have hold : l∈interior a x X := by
    have ht : l++[k] ∈ ordinaryTree X.1 := Descriptive.Tree.mem_of_append (x := l++[k]) (y := r) (by simpa using hv.2.1)
    refine ⟨((child_mem_ordinaryTree ..).mp ht).1,fun w hw ↦ hv.2.2.2 _ (hw.trans (List.prefix_append ..)) ?_⟩
    intro h; have := hw.length_le; simp [h] at this
  have hnew := reversed_interior hv hy s t l r k rfl
  have hg := reversed_side X x y l r k j s t hv.2.1 hy hj
  induction u using List.reverseRecOn with
  | nil =>
    have hd := rerootFields_degree (l++k::r) l s t X
    rw [reverseAddress_owner] at hd
    simp only [child_interior,child_exit,hd,hnew,hold,(hg []).2.1,iff_self,and_self]
  | append_singleton u i ih =>
    have hd := rerootFields_degree (l++k::r) (l++j::u) s t X
    rw [reverseAddress_side l r (j::u) k (by simpa using hj)] at hd
    have he : ∀ m : List ℕ, m++j::(u++[i])=(m++j::u)++[i] := fun _ ↦ by simp
    have hpos := (hg (u++[i])).2.1
    simp only [he] at hpos ⊢
    simp only [child_interior,child_exit,hd,ih.1,hpos,iff_self,and_self]

/-- Bijection on the whole stopped boundary. Off the selected exit it preserves both ends of every prescribed bond. -/
theorem reroot_boundary {a : Site d} (fromPort toPort : Port a) (X : Ord.Sample d) (v : List ℕ)
    (hv : v∈exits a fromPort.inside X) (hy : toPort.inside=position fromPort.inside X.2 v.dropLast)
    (hd : X.2 v=outwardStep toPort) (w : List ℕ) :
    let Y := rerootFields v (outwardStep toPort) (outwardStep fromPort) X
    let u := reverseAddress v w
    (u∈exits a toPort.inside Y ↔ w∈exits a fromPort.inside X) ∧
    (w∈exits a fromPort.inside X → w≠v →
      position toPort.inside Y.2 u.dropLast=position fromPort.inside X.2 w.dropLast ∧
      position toPort.inside Y.2 u=position fromPort.inside X.2 w) := by
  let s := outwardStep toPort
  let t := outwardStep fromPort
  let Y := rerootFields v s t X
  have hb := (reversed_exit fromPort toPort X v hv hy hd).1
  obtain ⟨c,hc⟩ : ∃ c : SpineAddress v, c.word=w := ⟨_,SpineAddress.word_locate v w⟩
  subst w
  cases c with
  | below u =>
    simp only [SpineAddress.word,reverseAddress_below]
    by_cases hu : u=[]
    · subst u; simp [hb,hv]
    · simp [exit_no_descendant hb hu,exit_no_descendant hv hu]
  | side l k r u h hn =>
    subst v
    simp only [SpineAddress.word,reverseAddress_side _ _ _ _ hn]
    cases u with
    | nil =>
      simp only [List.append_nil]
      have hi := reversed_interior hv hy s t l r k rfl
      have hold : position fromPort.inside X.2 l∈sites a :=
        hv.2.2.2 l (List.prefix_append ..) (by simp)
      have h₁ : l∉exits a fromPort.inside X := fun hx ↦ hx.2.2.1 hold
      have h₂ : r.reverse∉exits a toPort.inside (rerootFields (l++k::r) s t X) :=
        fun hx ↦ hx.2.2.1 (hi.2 _ (by simp))
      simp [s,t] at h₂
      simp [h₁,h₂]
    | cons j u =>
      have hj : j≠k := by simpa using hn
      obtain ⟨_,hp,hpar⟩ := reversed_side X fromPort.inside toPort.inside l r k j s t hv.2.1 hy hj u
      exact ⟨(reversed_side_boundary X l r k j s t hv hy hj u).2,fun _ _ ↦ ⟨hpar,hp⟩⟩

end BRW.Simplified.Dimer
