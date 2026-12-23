module

public import BRW.RecurrenceQuotientTree
public import BRW.Bush
public import BRW.RecurrenceObservableGeometry
public import Mathlib.Data.List.ChainOfFn

@[expose] public section

/-! The one-endedness of the contracted physical genealogy. Every surviving
tree bond separates a finite side, and suppressing constant runs of the
physical spine gives a simple infinite ray. -/

noncomputable section
open LatticeProb
open scoped Classical

namespace BRW.Colonies.SampleForestCoding

variable {d : ℕ} [NeZero d] {ω : SpatialSample d} {m : BudMarking} {tail head : ℕ → ℕ}
  {o : ℕ} (R : SampleForestCoding ω m tail head o)

private abbrev onSpine (n : ℕ) : Particle ω.1 := ⟨spine ω.1 n, spine_mem_kestenTree ω.1 n⟩
private abbrev projected (n : ℕ) := R.vertex (onSpine n)

private theorem spine_separates {n : ℕ} (h : R.projected n ≠ R.projected (n+1))
    {i j : ℕ} (hi : i ≤ n) (hj : n+1 ≤ j) : R.projected i ≠ R.projected j := by
  let c : BondCut R := ⟨onSpine n,onSpine (n+1),⟨_,rfl⟩,h⟩
  intro he
  have hfar : c.labelBelow (R.projected j) :=
    (c.label_iff _).mpr (spine_prefix ω.1 hj)
  rw [← he] at hfar
  have hnear : spine ω.1 (n+1) <+: spine ω.1 i := (c.label_iff _).mp hfar
  have hl := hnear.length_le
  simp at hl
  omega

/-- The physical spine, projected to components and compressed just at
its successive changes of vertex, gives an infinite simple free path. -/
theorem exists_free_ray (hcolonies : ∀ C, {u : Particle ω.1 | colonyOf 0 ω m u = C}.Finite) :
    ∃ v : ℕ → ℕ, v 0 = o ∧ Function.Injective v ∧
      ∀ n, FreeStep R.toCandidateRealization R.fixed Set.univ (v n) (v (n+1)) := by
  have hi : Function.Injective (onSpine (ω := ω)) := by
    intro a b h
    simpa [onSpine] using congrArg (fun u : Particle ω.1 => u.val.length) h
  have hfin (x : ℕ) : {n | R.projected n = x}.Finite :=
    (R.finite_components x).preimage' (f := fun n => colonyOf 0 ω m (onSpine n))
      (fun C _ => (hcolonies C).preimage (f := onSpine) hi.injOn)
  have diff (a : ℕ) : ∃ b, a < b ∧ R.projected a ≠ R.projected b := by
    obtain ⟨M,hM⟩ := (hfin (R.projected a)).toFinset.exists_nat_subset_range
    let b := max (a+1) M
    refine ⟨b, by dsimp [b]; omega, fun he => ?_⟩
    have hh := Finset.mem_range.mp (hM ((hfin _).mem_toFinset.mpr he.symm))
    dsimp [b] at hh
    omega
  let next (a : ℕ) := Nat.find (diff a)
  have spec (a : ℕ) : a < next a ∧ R.projected a ≠ R.projected (next a) := Nat.find_spec (diff a)
  have before (a : ℕ) : R.projected (next a-1) = R.projected a := by
    have hl := (spec a).1
    by_cases he : next a-1 = a
    · exact congrArg R.projected he
    by_contra hn
    exact Nat.find_min (p := fun b => a < b ∧ R.projected a ≠ R.projected b) (diff a)
      (show next a-1 < next a by omega) ⟨by omega, fun heq => hn heq.symm⟩
  have last (a : ℕ) : next a-1+1 = next a := by have := (spec a).1; omega
  have hc (a : ℕ) : R.projected (next a-1) ≠ R.projected (next a-1+1) := by
    rw [before, last]
    exact (spec a).2
  let time : ℕ → ℕ := Nat.rec 0 fun _ a => next a
  have htime : StrictMono time := strictMono_nat_of_lt_succ fun k => (spec (time k)).1
  let v (k : ℕ) := R.projected (time k)
  have hne {a b : ℕ} (hab : a < b) : v a ≠ v b := by
    have h₁ := (spec (time a)).1
    have h₂ : next (time a) ≤ time b := htime.monotone (Nat.succ_le_of_lt hab)
    exact R.spine_separates (hc (time a)) (by omega) (by rw [last]; exact h₂)
  refine ⟨v, R.root_component, fun {a b} he => ?_, fun k => ?_⟩
  · by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact hne hl he
    · exact hne hl he.symm
  · have hs := R.free_step_of_child (u := onSpine (next (time k)-1))
      (v := onSpine (next (time k)-1+1)) (j := _) rfl (hc (time k))
    change FreeStep _ _ _ (R.projected (next (time k)-1)) (R.projected (next (time k)-1+1)) at hs
    simpa only [before, last] using hs

theorem arbitrarily_long_free_paths (hcolonies : ∀ C, {u : Particle ω.1 | colonyOf 0 ω m u = C}.Finite)
    (k : ℕ) : ∃ l : List ℕ, Recurrence.ValidPath o
      (FreeStep R.toCandidateRealization R.fixed Set.univ) l ∧ k ≤ l.length := by
  obtain ⟨v, ho, hi, hs⟩ := R.exists_free_ray hcolonies
  let l := List.ofFn (fun i : Fin (k+1) => v i)
  refine ⟨l, ⟨?_, List.nodup_ofFn_ofInjective (hi.comp Fin.val_injective),
    List.isChain_ofFn.mpr (fun i _ => hs i)⟩, by simp [l]⟩
  simp [l, List.ofFn_succ, ho]

theorem step_vertices {keep : Set ℕ} {a b : ℕ}
    (h : FreeStep R.toCandidateRealization R.fixed keep a b) :
    a ∈ Set.range R.vertex ∧ b ∈ Set.range R.vertex := by
  obtain ⟨e,_,⟨bond,_,hp⟩,hab⟩ := h
  rcases Sym2.eq_iff.mp ((R.bond_ends hp).2.symm.trans hab) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

/-- Across the physical bond, either the descendants or the nondescendants
are finite. A child off the spine has all descendants on the finite root
side of the spine bond at the same depth. -/
private theorem finite_side (c : BondCut R)
    (hroot : ∀ n : ℕ, {w : List ℕ | w ∈ kestenTree ω.1 ∧ ¬ (spine ω.1 (n+1) <+: w)}.Finite) :
    {a | a ∈ Set.range R.vertex ∧ c.labelBelow a}.Finite ∨
      {a | a ∈ Set.range R.vertex ∧ ¬ c.labelBelow a}.Finite := by
  obtain ⟨j, hj⟩ := c.isChild
  let n := c.parent.val.length
  have hlen : c.child.val.length = n+1 := by simp [n,hj]
  let A := {u : Particle ω.1 | ¬(spine ω.1 (n+1) <+: u.val)}
  have hA : A.Finite := ((hroot n).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    (fun u hu => ⟨u.property,hu⟩)
  by_cases hc : c.child.val = spine ω.1 (n+1)
  · right
    apply (hA.image R.vertex).subset
    rintro _ ⟨⟨u,rfl⟩,hu⟩
    refine ⟨u, fun h => hu ((c.label_iff _).mpr ?_), rfl⟩
    change (c.child.val <+: u.val)
    rwa [hc]
  · left
    apply (hA.image R.vertex).subset
    rintro _ ⟨⟨u,rfl⟩,hu⟩
    have hpre : c.child.val <+: u.val := (c.label_iff _).mp hu
    refine ⟨u, fun hs => hc ?_,rfl⟩
    rw [List.prefix_iff_eq_take] at hpre hs
    calc
      _ = u.val.take c.child.val.length := hpre
      _ = u.val.take (spine ω.1 (n+1)).length := by rw [hlen,length_spine]
      _ = _ := hs.symm

private theorem finite_excludes_tail {v : ℕ → ℕ} (hi : Function.Injective v)
    {s : Set ℕ} (hs : s.Finite) (n : ℕ) : ¬ ∀ k ≥ n, v k ∈ s := by
  intro h
  have hf := hs.preimage (f := v) hi.injOn
  obtain ⟨M,hM⟩ := hf.toFinset.exists_nat_subset_range
  have hh := Finset.mem_range.mp (hM (hf.mem_toFinset.mpr (h _ (Nat.le_max_left n M))))
  omega

/-- For every choice of a rooted simple free ray, deleting any of its labels
leaves only finitely many vertices reachable from the root. -/
theorem finite_root_side_of_ray
    (hroot : ∀ n : ℕ, {w : List ℕ | w ∈ kestenTree ω.1 ∧ ¬ (spine ω.1 (n+1) <+: w)}.Finite)
    (v : ℕ → ℕ) (ho : v 0 = o) (hi : Function.Injective v)
    (hs : ∀ n, FreeStep R.toCandidateRealization R.fixed Set.univ (v n) (v (n+1)))
    (n e : ℕ) (hf : IsFreeLabel R.toCandidateRealization R.fixed e)
    (hen : s(tail e,head e) = s(v n,v (n+1))) :
    {i | Relation.ReflTransGen (FreeStep R.toCandidateRealization R.fixed {j | j ≠ e}) o i}.Finite := by
  obtain ⟨c,hp,hne,hends⟩ := R.cut_of_free hf
  have hd : ¬ (c.labelBelow (v n) ↔ c.labelBelow (v (n+1))) := by
    rcases Sym2.eq_iff.mp (hen.symm.trans hends) with h | h
    · simpa only [h.1,h.2] using c.separates
    · rw [h.1,h.2,iff_comm]
      exact c.separates
  have step {k : ℕ} (hk : k ≠ n) : c.labelBelow (v k) ↔ c.labelBelow (v (k+1)) := by
    obtain ⟨f,_,hfree,hk'⟩ := hs k
    apply R.bridge_cut c hp hne
    refine ⟨f, ?_, hfree, hk'⟩
    intro he
    subst f
    rcases Sym2.eq_iff.mp (hk'.symm.trans hen) with h | h
    · exact hk (hi h.1)
    · have := hi h.1
      have := hi h.2
      omega
  have before (k : ℕ) (hk : k ≤ n) : c.labelBelow (v 0) ↔ c.labelBelow (v k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (step (by omega))
  have after (k : ℕ) (hk : n+1 ≤ k) : c.labelBelow (v (n+1)) ↔ c.labelBelow (v k) := by
    induction hk with
    | refl => rfl
    | @step k hk ih => exact ih.trans (step (k := k) (Nat.ne_of_gt hk))
  have reaches {i : ℕ} (hr : Relation.ReflTransGen
      (FreeStep R.toCandidateRealization R.fixed {j | j ≠ e}) o i) :
      i ∈ Set.range R.vertex ∧ (c.labelBelow o ↔ c.labelBelow i) := by
    induction hr with
    | refl => exact ⟨⟨root ω.1, R.root_component⟩,Iff.rfl⟩
    | tail _ h ih => exact ⟨(R.step_vertices h).2,ih.2.trans (R.bridge_cut c hp hne h)⟩
  have hb : c.labelBelow o ↔ c.labelBelow (v n) := ho ▸ before n le_rfl
  rcases R.finite_side c hroot with h | h
  · have hout : ¬ c.labelBelow (v (n+1)) := fun hh => finite_excludes_tail hi h (n+1)
      (fun k hk => ⟨(R.step_vertices (hs k)).1, (after k hk).mp hh⟩)
    have hin : c.labelBelow o := hb.mpr (by tauto)
    exact h.subset (fun i hr => ⟨(reaches hr).1,(reaches hr).2.mp hin⟩)
  · have hout : c.labelBelow (v (n+1)) := by
      by_contra hh
      exact finite_excludes_tail hi h (n+1) (fun k hk =>
        ⟨(R.step_vertices (hs k)).1, fun h => hh ((after k hk).mpr h)⟩)
    have hin : ¬ c.labelBelow o := fun h => hd ⟨fun _ => hout, fun _ => hb.mp h⟩
    exact h.subset (fun i hr => ⟨(reaches hr).1,fun h => hin ((reaches hr).2.mpr h)⟩)

end BRW.Colonies.SampleForestCoding
