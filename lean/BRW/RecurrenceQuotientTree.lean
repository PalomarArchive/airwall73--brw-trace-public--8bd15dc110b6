module

public import BRW.RecurrenceFreeTree

@[expose] public section

/-! A labelled coding of the two contractions gives a spanning tree of
bridges. Its finite root-side cuts determine its unique rooted ray. -/

noncomputable section
open LatticeProb
open scoped Classical

namespace BRW.Colonies

variable {Ω : Type*} {d : ℕ} [NeZero d]

/-- A coding of the candidate multigraph and the fixed equivalence classes.
It is independent of the later choice of a ray. -/
structure SampleForestCoding (ω : SpatialSample d) (m : BudMarking)
    (tail head : ℕ → ℕ) (o : ℕ) extends CandidateRealization 0 ω m tail head o where
  fixed : FixedIncidences ω m
  components_iff : ∀ C C', component C = component C' ↔
    Relation.ReflTransGen (FrozenStep fixed) C C'
  decode : ∀ e, tail e ≠ head e → ∃ C C',
    originalPair e = some s(C,C') ∧
    (lattice d).Adj (colonySite 0 ω m C) (colonySite 0 ω m C') ∧
    component C = tail e ∧ component C' = head e
  unused : ∀ e, tail e = head e → originalPair e = none
  duplicate_free : Set.InjOn originalPair {e | tail e ≠ head e}

namespace SampleForestCoding

variable {ω : SpatialSample d} {m : BudMarking} {tail head : ℕ → ℕ} {o : ℕ}
  (R : SampleForestCoding ω m tail head o)

abbrev vertex (u : Particle ω.1) := R.component (colonyOf 0 ω m u)

theorem free_step_of_child {u v : Particle ω.1} {j : ℕ}
    (hj : v.val = u.val ++ [j]) (ha : R.vertex u ≠ R.vertex v) :
    FreeStep R.toCandidateRealization R.fixed Set.univ (R.vertex u) (R.vertex v) := by
  have hd : colonyOf 0 ω m u ≠ colonyOf 0 ω m v := fun h => ha (congrArg R.component h)
  let b : ColonyTreeBond ω m := ⟨u, v, Or.inl ⟨j, hj⟩, hd⟩
  have hf : ¬ b.frozen R.fixed := fun h => ha ((R.components_iff ..).mpr (.single ⟨b,h,rfl⟩))
  have h₁ : IsCore 0 ω m u := fun h => hd (Quot.sound ⟨b.adjacent, Or.inl h⟩)
  have h₂ : IsCore 0 ω m v := fun h => hd (Quot.sound ⟨b.adjacent, Or.inr h⟩)
  have hadj : (lattice d).Adj (colonySite 0 ω m (colonyOf 0 ω m u))
      (colonySite 0 ω m (colonyOf 0 ω m v)) := by
    rw [colonySite_core 0 ω m h₁, colonySite_core 0 ω m h₂, hj]
    exact position_child_adj _ _ _ _
  obtain ⟨e, he, hh⟩ := R.candidate _ _ hadj ha
  exact ⟨e, Set.mem_univ _, ⟨b, hf, he⟩, hh⟩

theorem spanning (C : Colony 0 ω m) :
    Relation.ReflTransGen (FreeStep R.toCandidateRealization R.fixed Set.univ)
      (o) (R.component C) := by
  obtain ⟨u, hcore, rfl⟩ := exists_core_in_colony 0 ω m C
  clear hcore
  obtain ⟨w, hw⟩ := u
  induction w using List.reverseRecOn with
  | nil =>
    change Relation.ReflTransGen _ o (R.vertex (root ω.1))
    rw [show R.vertex (root ω.1) = o from R.root_component]
  | append_singleton w j ih =>
    let u : Particle ω.1 := ⟨w, Descriptive.Tree.mem_of_append hw⟩
    let v : Particle ω.1 := ⟨w ++ [j], hw⟩
    have hr := ih u.property
    change Relation.ReflTransGen _ _ (R.vertex v)
    by_cases h : R.vertex u = R.vertex v
    · exact h ▸ hr
    · exact hr.tail (R.free_step_of_child (u := u) (v := v) rfl h)

private theorem prefix_step {p w : List ℕ} {j : ℕ} (h : w ++ [j] ≠ p) :
    (p <+: w) ↔ (p <+: w ++ [j]) := by
  refine ⟨fun hh => hh.trans (List.prefix_append _ _), fun hh => ?_⟩
  have hl : p.length ≤ w.length := by
    by_contra! hn
    exact h (hh.eq_of_length_le (by simp; omega)).symm
  rw [List.prefix_iff_eq_take] at hh ⊢
  simpa only [List.take_append_of_le_length hl] using hh

/-- Removing a noncontracted physical bond partitions the genealogy by
descendance from its child. -/
structure BondCut where
  parent : Particle ω.1
  child : Particle ω.1
  isChild : ∃ j : ℕ, child.val = parent.val ++ [j]
  apart : R.vertex parent ≠ R.vertex child

namespace BondCut

variable {R} (c : BondCut R)

abbrev cp := colonyOf 0 ω m c.parent
abbrev cc := colonyOf 0 ω m c.child

private theorem same_parent {u v : Particle ω.1} {i : ℕ} (hi : v.val = u.val ++ [i])
    (he : v.val = c.child.val) : u = c.parent ∧ v = c.child := by
  obtain ⟨j, hj⟩ := c.isChild
  exact ⟨Subtype.ext (List.append_singleton_inj.mp (hi.symm.trans (he.trans hj))).1, Subtype.ext he⟩

theorem prefix_of_adj {u v : Particle ω.1} (ha : ParticleAdj u v)
    (hne : s(colonyOf 0 ω m u, colonyOf 0 ω m v) ≠ s(c.cp,c.cc)) :
    (c.child.val <+: u.val) ↔ (c.child.val <+: v.val) := by
  rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩
  · have hv : v.val ≠ c.child.val := by
      intro he
      obtain ⟨rfl,rfl⟩ := c.same_parent hi he
      exact hne rfl
    rw [hi] at hv ⊢
    exact prefix_step hv
  · have hu : u.val ≠ c.child.val := by
      intro he
      obtain ⟨rfl,rfl⟩ := c.same_parent hi he
      exact hne Sym2.eq_swap
    rw [hi] at hu ⊢
    exact (prefix_step hu).symm

theorem pair_ne_of_eq {C E : Colony 0 ω m} (he : R.component C = R.component E) :
    s(C,E) ≠ s(c.cp,c.cc) := by
  intro hh
  rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact c.apart he
  · exact c.apart he.symm

def below : Colony 0 ω m → Prop :=
  Quot.lift (fun u => c.child.val <+: u.val) fun _ _ h =>
    propext (c.prefix_of_adj h.1 (c.pair_ne_of_eq (congrArg R.component (Quot.sound h))))

private theorem frozen_agrees {C E : Colony 0 ω m} (he : FrozenStep R.fixed C E) :
    c.below C ↔ c.below E := by
  obtain ⟨b, hf, hp⟩ := he
  have heq := (R.components_iff ..).mpr (.single (show FrozenStep R.fixed _ _ from ⟨b,hf,rfl⟩))
  have h : c.below (colonyOf 0 ω m b.near) ↔ c.below (colonyOf 0 ω m b.far) :=
    c.prefix_of_adj b.adjacent (c.pair_ne_of_eq heq)
  rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact h.symm

def labelBelow (v : ℕ) := ∃ C, R.component C = v ∧ c.below C

theorem label_iff (C : Colony 0 ω m) : c.labelBelow (R.component C) ↔ c.below C := by
  refine ⟨?_, fun h => ⟨C,rfl,h⟩⟩
  rintro ⟨E, he, h⟩
  have hr := (R.components_iff ..).mp he
  clear he
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact (c.frozen_agrees hs).mp ih

theorem separates : ¬ (c.labelBelow (R.vertex c.parent) ↔ c.labelBelow (R.vertex c.child)) := by
  rw [c.label_iff, c.label_iff]
  intro he
  have h : c.child.val <+: c.parent.val := he.mpr (List.prefix_refl _)
  obtain ⟨j, hj⟩ := c.isChild
  have hl := h.length_le
  simp [hj] at hl

end BondCut

theorem bond_ends {e : ℕ} {b : ColonyTreeBond ω m} (h : R.originalPair e = some b.pair) :
    tail e ≠ head e ∧ s(tail e,head e) = s(R.vertex b.near,R.vertex b.far) := by
  have hne : tail e ≠ head e := fun he => by simp [R.unused _ he] at h
  obtain ⟨C,E,hp,_,ht,hh⟩ := R.decode _ hne
  have eq := Sym2.eq_iff.mp (Option.some.inj (hp.symm.trans h))
  refine ⟨hne, ?_⟩
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [← ht, ← hh]
  · rw [← ht, ← hh]
    exact Sym2.eq_swap

theorem bridge_cut (c : BondCut R) {e : ℕ} (hp : R.originalPair e = some s(c.cp,c.cc))
    (hne : tail e ≠ head e) {a b : ℕ}
    (h : FreeStep R.toCandidateRealization R.fixed {j | j ≠ e} a b) :
    c.labelBelow a ↔ c.labelBelow b := by
  obtain ⟨f, hf, ⟨b', _, hpair⟩, hab⟩ := h
  obtain ⟨hne', hend⟩ := R.bond_ends hpair
  have hdiff : b'.pair ≠ s(c.cp,c.cc) := fun he =>
    hf (R.duplicate_free hne' hne (hpair.trans ((congrArg some he).trans hp.symm)))
  have ha : c.labelBelow (R.vertex b'.near) ↔ c.labelBelow (R.vertex b'.far) := by
    rw [c.label_iff, c.label_iff]
    exact c.prefix_of_adj b'.adjacent hdiff
  rcases Sym2.eq_iff.mp (hend.symm.trans hab) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ha
  · exact ha.symm

theorem cut_of_free {e : ℕ} (hf : IsFreeLabel R.toCandidateRealization R.fixed e) :
    ∃ c : BondCut R, R.originalPair e = some s(c.cp,c.cc) ∧ tail e ≠ head e ∧
      s(tail e,head e) = s(R.vertex c.parent,R.vertex c.child) := by
  obtain ⟨b,_,hp⟩ := hf
  obtain ⟨hne,hend⟩ := R.bond_ends hp
  have ha : R.vertex b.near ≠ R.vertex b.far := by
    intro he
    rcases Sym2.eq_iff.mp hend with h | h <;> exact hne (by rw [h.1,h.2,he])
  rcases b.adjacent with h | h
  · exact ⟨⟨b.near,b.far,h,ha⟩, hp,hne,hend⟩
  · exact ⟨⟨b.far,b.near,h,ha.symm⟩, hp.trans (congrArg some Sym2.eq_swap), hne, hend.trans Sym2.eq_swap⟩


theorem bridges (e : ℕ) (hf : IsFreeLabel R.toCandidateRealization R.fixed e) :
    ¬ Relation.ReflTransGen (FreeStep R.toCandidateRealization R.fixed {j | j ≠ e})
      (tail e) (head e) := by
  obtain ⟨c,hpc,hne,hendc⟩ := R.cut_of_free hf
  intro hr
  have same {i j : ℕ} (h : Relation.ReflTransGen
      (FreeStep R.toCandidateRealization R.fixed {j | j ≠ e}) i j) : c.labelBelow i ↔ c.labelBelow j := by
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (R.bridge_cut c hpc hne hs)
  have he := same hr
  rcases Sym2.eq_iff.mp hendc with h | h
  · exact c.separates (by simpa only [h.1, h.2] using he)
  · exact c.separates (by simpa only [h.1, h.2] using he.symm)

end SampleForestCoding

/-- A sample forest together with a specified free ray and its root-side cuts. -/
structure FreeTreeCoding (D : RecurrenceRayData Ω) (z : Ω)
    (ω : SpatialSample d) (m : BudMarking) extends
    SampleForestCoding ω m (D.tail z) (D.head z) (D.root z) where
  ray_free : ∀ n, IsFreeLabel toCandidateRealization fixed (D.rayEdge z n)
  side_iff_reachable : ∀ n v, v ∈ D.side z n ↔ Relation.ReflTransGen
    (FreeStep toCandidateRealization fixed {j | j ≠ D.rayEdge z n}) (D.root z) v

namespace FreeTreeCoding

variable {ω : SpatialSample d} {m : BudMarking} {D : RecurrenceRayData Ω} {z : Ω}
  (R : FreeTreeCoding D z ω m)

theorem unique_ray (v : ℕ → ℕ) (ho : v 0 = D.root z) (hi : Function.Injective v)
    (hs : ∀ n, FreeStep R.toCandidateRealization R.fixed Set.univ (v n) (v (n+1))) :
    v = D.rayVertex z := by
  funext n
  induction n with
  | zero => exact ho.trans (D.ray_start z).symm
  | succ n ih =>
    by_contra hdiff
    have keeps {k : ℕ} (hk : n ≤ k) :
        FreeStep R.toCandidateRealization R.fixed {j | j ≠ D.rayEdge z n} (v k) (v (k+1)) := by
      obtain ⟨e,_,hf,he⟩ := hs k
      refine ⟨e, ?_, hf, he⟩
      intro het
      subst e
      have hend : s(D.tail z (D.rayEdge z n),D.head z (D.rayEdge z n)) =
          s(v n,D.rayVertex z (n+1)) := by
        rcases D.ray_endpoints z n with hh | hh
        · rw [hh.1,hh.2,ih]
        · rw [hh.1,hh.2,ih]
          exact Sym2.eq_swap
      rcases Sym2.eq_iff.mp (he.symm.trans hend) with h | h
      · obtain rfl := hi h.1
        exact hdiff h.2
      · have := hi h.2
        omega
    have stays {k : ℕ} (hk : n ≤ k) : v k ∈ D.side z n := by
      induction hk with
      | refl => rw [ih]; exact D.ray_inside z n
      | step hk iht =>
        exact (R.side_iff_reachable ..).mpr (((R.side_iff_reachable ..).mp iht).tail (keeps hk))
    have hfin := (D.side z n).finite_toSet.preimage (f := v) hi.injOn
    obtain ⟨M,hM⟩ := hfin.toFinset.exists_nat_subset_range
    have hb := Finset.mem_range.mp (hM (hfin.mem_toFinset.mpr (stays (Nat.le_max_left n M))))
    omega

/-- Exact samplewise coding implies all spanning, bridge and rooted-ray
uniqueness assertions of the geometric realization. -/
def toFreeTreeRealization : FreeTreeRealization D z ω m :=
  { R with
    spanning := R.toSampleForestCoding.spanning
    bridges := R.toSampleForestCoding.bridges
    unique_ray := R.unique_ray }

end FreeTreeCoding

end BRW.Colonies
