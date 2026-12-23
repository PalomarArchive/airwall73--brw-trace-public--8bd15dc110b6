module

public import BRW.RecurrenceFreeTree
public import BRW.Bush

@[expose] public section

/-! Identifying a free ray edge with an original spine bond determines its
entire cut. Descendance below the far spine endpoint is constant on every
colony because the only genealogical edge changing it is that spine bond. -/

noncomputable section

open LatticeProb

namespace BRW.Colonies

variable {d : ℕ} [NeZero d] {Ω : Type*}

def spineParticle (t : KestenSample) (n : ℕ) : Particle t :=
  ⟨spine t n, spine_mem_kestenTree t n⟩

def spineColony (ω : SpatialSample d) (m : BudMarking) (n : ℕ) : Colony 0 ω m :=
  colonyOf 0 ω m (spineParticle ω.1 n)

variable {ω : SpatialSample d} {m : BudMarking} {n : ℕ}

private theorem prefix_unchanged {p w : List ℕ} {j : ℕ} (h : w ++ [j] ≠ p) :
    (p <+: w ++ [j]) ↔ (p <+: w) := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw.trans (List.prefix_append ..)⟩
  have hl : p.length ≤ w.length := by
    by_contra! hlt
    exact h (hw.eq_of_length_le (by simp; omega)).symm
  rw [List.prefix_iff_eq_take] at hw ⊢
  simpa only [List.take_append_of_le_length hl] using hw

omit [NeZero d] in
private theorem spine_parent_of_child {u v : Particle ω.1} {j : ℕ}
    (h : v.val = u.val ++ [j]) (hs : v.val = spine ω.1 (n+1)) :
    u = spineParticle ω.1 n ∧ v = spineParticle ω.1 (n+1) :=
  ⟨Subtype.ext (List.append_singleton_inj.mp (h.symm.trans hs)).1, Subtype.ext hs⟩

theorem contracted_prefix_agrees (hd : spineColony ω m n ≠ spineColony ω m (n+1))
    {u v : Particle ω.1} (he : ContractedEdge 0 ω m u v) :
    (spine ω.1 (n+1) <+: u.val) ↔ (spine ω.1 (n+1) <+: v.val) := by
  have eqC : colonyOf 0 ω m u = colonyOf 0 ω m v := Quot.sound he
  rcases he.1 with ⟨j, hj⟩ | ⟨j, hj⟩
  · by_cases hv : v.val = spine ω.1 (n+1)
    · obtain ⟨rfl, rfl⟩ := spine_parent_of_child (ω := ω) hj hv
      exact (hd eqC).elim
    · rw [hj] at hv ⊢
      exact (prefix_unchanged hv).symm
  · by_cases hu : u.val = spine ω.1 (n+1)
    · obtain ⟨rfl, rfl⟩ := spine_parent_of_child (ω := ω) hj hu
      exact (hd eqC.symm).elim
    · rw [hj] at hu ⊢
      exact prefix_unchanged hu

def belowColony (hd : spineColony ω m n ≠ spineColony ω m (n+1)) :
    Colony 0 ω m → Prop :=
  Quot.lift (fun u ↦ spine ω.1 (n+1) <+: u.val)
    (fun _ _ he ↦ propext (contracted_prefix_agrees hd he))

private theorem near_not_below (t : KestenSample) (n : ℕ) :
    ¬ (spine t (n+1) <+: spine t n) := by
  intro h
  simpa using h.length_le

private theorem other_pair {u v : Particle ω.1} {j : ℕ} (hj : v.val = u.val ++ [j])
    (hv : v.val ≠ spine ω.1 (n+1)) (hd : spineColony ω m n ≠ spineColony ω m (n+1)) :
    s(colonyOf 0 ω m u, colonyOf 0 ω m v) ≠ s(spineColony ω m n, spineColony ω m (n+1)) := by
  have same : belowColony hd (colonyOf 0 ω m u) ↔ belowColony hd (colonyOf 0 ω m v) := by
    change (_ <+: u.val) ↔ (_ <+: v.val)
    rw [hj] at hv ⊢
    exact (prefix_unchanged hv).symm
  have hne : ¬ belowColony hd (spineColony ω m n) := near_not_below ω.1 n
  have hyes : belowColony hd (spineColony ω m (n+1)) := List.prefix_refl _
  intro he
  rcases Sym2.eq_iff.mp he with h | h
  · rw [h.1, h.2] at same
    exact hne (same.mpr hyes)
  · rw [h.1, h.2] at same
    exact hne (same.mp hyes)

namespace FreeTreeRealization

variable {D : RecurrenceRayData Ω} {z : Ω} (R : FreeTreeRealization D z ω m) {i : ℕ}

private theorem ray_boundary_ends :
    (D.tail z (D.rayEdge z i) ∈ D.side z i ∧ D.head z (D.rayEdge z i) ∉ D.side z i) ∨
    (D.head z (D.rayEdge z i) ∈ D.side z i ∧ D.tail z (D.rayEdge z i) ∉ D.side z i) := by
  rcases D.ray_endpoints z i with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · exact Or.inl ⟨ht ▸ D.ray_inside z i, hh ▸ D.ray_outside z i⟩
  · exact Or.inr ⟨hh ▸ D.ray_inside z i, ht ▸ D.ray_outside z i⟩

private theorem spine_crossing
    (hp : R.originalPair (D.rayEdge z i) = some s(spineColony ω m n, spineColony ω m (n+1))) :
    (R.component (spineColony ω m n) ∈ D.side z i ∧
      R.component (spineColony ω m (n+1)) ∉ D.side z i) ∨
    (R.component (spineColony ω m (n+1)) ∈ D.side z i ∧
      R.component (spineColony ω m n) ∉ D.side z i) := by
  have hx := ray_boundary_ends (D := D) (z := z) (i := i)
  have hdiff : D.tail z (D.rayEdge z i) ≠ D.head z (D.rayEdge z i) := by
    intro h
    rw [h] at hx
    rcases hx with h | h <;> exact h.2 h.1
  obtain ⟨C, C', hpair, _, ht, hh⟩ := R.decode _ hdiff
  have heq := Sym2.eq_iff.mp (Option.some.inj (hpair.symm.trans hp))
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [ht, hh] using hx
  · simpa only [ht, hh] using hx.symm

/-- Every genealogical step except the distinguished bond induces equal
membership in the root component after deleting that free-ray edge. -/
private theorem same_side_of_other_edge
    (hp : R.originalPair (D.rayEdge z i) = some s(spineColony ω m n, spineColony ω m (n+1)))
    (hd : spineColony ω m n ≠ spineColony ω m (n+1))
    {u v : Particle ω.1} {j : ℕ} (hj : v.val = u.val ++ [j]) (hv : v.val ≠ spine ω.1 (n+1)) :
    R.component (colonyOf 0 ω m u) ∈ D.side z i ↔ R.component (colonyOf 0 ω m v) ∈ D.side z i := by
  by_cases h : R.component (colonyOf 0 ω m u) = R.component (colonyOf 0 ω m v)
  · rw [h]
  have hc : colonyOf 0 ω m u ≠ colonyOf 0 ω m v := fun he ↦ h (congrArg R.component he)
  let b : ColonyTreeBond ω m := ⟨u, v, Or.inl ⟨j, hj⟩, hc⟩
  have hfree : ¬ b.frozen R.fixed := by
    intro hf
    exact h ((R.components_iff ..).2 (.single ⟨b, hf, rfl⟩))
  have hu : IsCore 0 ω m u := fun hb ↦ hc (Quot.sound ⟨b.adjacent, Or.inl hb⟩)
  have hv' : IsCore 0 ω m v := fun hb ↦ hc (Quot.sound ⟨b.adjacent, Or.inr hb⟩)
  have ha : (lattice d).Adj (colonySite 0 ω m (colonyOf 0 ω m u))
      (colonySite 0 ω m (colonyOf 0 ω m v)) := by
    rw [colonySite_core 0 ω m hu, colonySite_core 0 ω m hv', hj]
    exact position_child_adj _ _ _ _
  obtain ⟨e, he, hh⟩ := R.candidate _ _ ha h
  have hne : e ≠ D.rayEdge z i := by
    rintro rfl
    exact other_pair hj hv hd (Option.some.inj (he.symm.trans hp))
  have hf : IsFreeLabel R.toCandidateRealization R.fixed e := ⟨b, hfree, he⟩
  rw [R.side_iff_reachable, R.side_iff_reachable]
  exact ⟨fun hr ↦ hr.tail ⟨e, hne, hf, hh⟩,
    fun hr ↦ hr.tail ⟨e, hne, hf, hh.trans Sym2.eq_swap⟩⟩

/-- On identifying `rayEdge i` with the `n`th physical spine bond, the root
side contains exactly the particles outside the continuing child's subtree. -/
theorem side_iff_of_spinePair
    (hp : R.originalPair (D.rayEdge z i) = some s(spineColony ω m n, spineColony ω m (n+1)))
    (u : Particle ω.1) :
    R.component (colonyOf 0 ω m u) ∈ D.side z i ↔ ¬ (spine ω.1 (n+1) <+: u.val) := by
  have hx := R.spine_crossing hp
  have hd : spineColony ω m n ≠ spineColony ω m (n+1) := by
    intro h
    rw [h] at hx
    rcases hx with h | h <;> exact h.2 h.1
  obtain ⟨w, hw⟩ := u
  induction w using List.reverseRecOn with
  | nil =>
    have hr : R.component (colonyOf 0 ω m (⟨[], hw⟩ : Particle ω.1)) ∈ D.side z i := by
      rw [show (⟨[], hw⟩ : Particle ω.1) = root ω.1 from rfl, R.root_component]
      exact D.root_inside z i
    exact ⟨fun _ h ↦ by simpa using h.length_le, fun _ ↦ hr⟩
  | append_singleton w j ih =>
    have hpar := Descriptive.Tree.mem_of_append hw
    let u : Particle ω.1 := ⟨w, hpar⟩
    let v : Particle ω.1 := ⟨w ++ [j], hw⟩
    have ih' : R.component (colonyOf 0 ω m u) ∈ D.side z i ↔ ¬ (spine ω.1 (n+1) <+: w) :=
      ih hpar
    by_cases h : v.val = spine ω.1 (n+1)
    · obtain ⟨hup, hvp⟩ := spine_parent_of_child (ω := ω) (u := u) (v := v) (j := j) rfl h
      have hnear : R.component (spineColony ω m n) ∈ D.side z i := by
        rw [← show colonyOf 0 ω m u = spineColony ω m n from congrArg (colonyOf 0 ω m) hup]
        apply ih'.2
        change ¬ (_ <+: u.val)
        rw [hup]
        exact near_not_below ω.1 n
      have hfar : R.component (spineColony ω m (n+1)) ∉ D.side z i :=
        hx.elim (fun h ↦ h.2) (fun h ↦ (h.2 hnear).elim)
      change (R.component (colonyOf 0 ω m v) ∈ D.side z i) ↔ ¬ (_ <+: v.val)
      rw [hvp]
      exact ⟨fun hv ↦ (hfar hv).elim, fun hn ↦ (hn (List.prefix_refl _)).elim⟩
    · exact (R.same_side_of_other_edge hp hd (u := u) (v := v) (j := j) rfl h).symm.trans
        (ih'.trans (prefix_unchanged h).not.symm)

theorem successfulCut_of_spinePair (n i : ℕ)
    (hp : R.originalPair (D.rayEdge z i) = some s(spineColony ω m n, spineColony ω m (n+1))) :
    SuccessfulCut R.toCandidateRealization n (D.side z i) (D.boundary z (D.side z i)) :=
  R.successfulCut n i (R.side_iff_of_spinePair hp)

/-- A single free-ray edge cannot represent two distinct physical spine cuts. -/
theorem spineTime_eq {k l i : ℕ}
    (hk : R.originalPair (D.rayEdge z i) = some s(spineColony ω m k, spineColony ω m (k+1)))
    (hl : R.originalPair (D.rayEdge z i) = some s(spineColony ω m l, spineColony ω m (l+1))) :
    k = l := by
  have hp (a b : ℕ) : (spine ω.1 a <+: spine ω.1 b) ↔ a ≤ b :=
    ⟨fun h ↦ by simpa using h.length_le, spine_prefix ω.1⟩
  have hu (t : ℕ) := (R.side_iff_of_spinePair hk (spineParticle ω.1 t)).symm.trans
    (R.side_iff_of_spinePair hl (spineParticle ω.1 t))
  have hh (t : ℕ) : t ≤ k ↔ t ≤ l := by
    simpa [spineParticle, hp] using hu t
  exact le_antisymm ((hh k).1 le_rfl) ((hh l).2 le_rfl)

variable (S : ℕ → Set Ω)

/-- Local identification in a successful three-step experiment. -/
def IdentifiesSuccesses : Prop :=
  ∀ b, z ∈ S b → ∃ i, R.originalPair (D.rayEdge z i) =
    some s(spineColony ω m (3*b+1), spineColony ω m ((3*b+1)+1))

variable (h : R.IdentifiesSuccesses S)

def successfulEmbedding : {b : ℕ // z ∈ S b} ↪ ℕ where
  toFun b := (h b.val b.property).choose
  inj' := by
    intro b c he
    have hb := (h b.val b.property).choose_spec
    have hc := (h c.val c.property).choose_spec
    change (h b.val b.property).choose = (h c.val c.property).choose at he
    rw [he] at hb
    have ht := R.spineTime_eq hb hc
    apply Subtype.ext
    omega

theorem successful_size_le (b : {b : ℕ // z ∈ S b}) :
    (D.cutSize z (R.successfulEmbedding S h b) : ENNReal) ≤
      Recurrence.contactCount (3*b.val+1) ω :=
  (R.successfulCut_of_spinePair _ _ (h b.val b.property).choose_spec).size_le_contactCount

/-- The physical spine after sending each colony to its fixed component. -/
def projectedSpine (n : ℕ) : ℕ := R.component (spineColony ω m n)

private theorem below_agrees_on_frozen_step {J : FixedIncidences ω m}
    (hd : spineColony ω m n ≠ spineColony ω m (n+1))
    (hf : ¬ FrozenStep J (spineColony ω m n) (spineColony ω m (n+1)))
    {C C' : Colony 0 ω m} (step : FrozenStep J C C') :
    belowColony hd C ↔ belowColony hd C' := by
  obtain ⟨b, hb, hp⟩ := step
  have hpair : b.pair ≠ s(spineColony ω m n, spineColony ω m (n+1)) := fun he ↦ hf ⟨b, hb, he⟩
  have agrees : belowColony hd (colonyOf 0 ω m b.near) ↔ belowColony hd (colonyOf 0 ω m b.far) := by
    change (_ <+: b.near.val) ↔ (_ <+: b.far.val)
    rcases b.adjacent with ⟨j, hj⟩ | ⟨j, hj⟩
    · by_cases hc : b.far.val = spine ω.1 (n+1)
      · obtain ⟨hn, he⟩ := spine_parent_of_child (ω := ω) hj hc
        exact (hpair (by simp only [ColonyTreeBond.pair, hn, he, spineColony])).elim
      · rw [hj] at hc ⊢
        exact (prefix_unchanged hc).symm
    · by_cases hc : b.near.val = spine ω.1 (n+1)
      · obtain ⟨hn, he⟩ := spine_parent_of_child (ω := ω) hj hc
        exact (hpair (by simpa only [ColonyTreeBond.pair, hn, he, spineColony] using
          (Sym2.eq_swap (a := spineColony ω m (n+1)) (b := spineColony ω m n)))).elim
      · rw [hj] at hc ⊢
        exact prefix_unchanged hc
  rcases Sym2.eq_iff.mp hp with h | h
  · rwa [h.1, h.2] at agrees
  · rw [h.1, h.2] at agrees
    exact agrees.symm

theorem below_agrees_on_frozen_reach {J : FixedIncidences ω m}
    (hd : spineColony ω m n ≠ spineColony ω m (n+1))
    (hf : ¬ FrozenStep J (spineColony ω m n) (spineColony ω m (n+1)))
    {C C' : Colony 0 ω m} (h : Relation.ReflTransGen (FrozenStep J) C C') :
    belowColony hd C ↔ belowColony hd C' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (below_agrees_on_frozen_step hd hf hstep)

private theorem below_agrees_on_component
    (hd : spineColony ω m n ≠ spineColony ω m (n+1))
    (hf : ¬ FrozenStep R.fixed (spineColony ω m n) (spineColony ω m (n+1)))
    {C C' : Colony 0 ω m} (h : R.component C = R.component C') :
    belowColony hd C ↔ belowColony hd C' :=
  below_agrees_on_frozen_reach hd hf ((R.components_iff C C').mp h)

theorem not_frozenStep_of_empty {J : FixedIncidences ω m} {C₁ C₂ : Colony 0 ω m}
    (hx : J C₁ = ∅) (hy : J C₂ = ∅) : ¬ FrozenStep J C₁ C₂ := by
    rintro ⟨b, hb, hp⟩
    have hempty (C : Colony 0 ω m) (hc : C = C₁ ∨ C = C₂)
        (i : Incidence 0 ω m C) : i ∉ J C := by
      rcases hc with rfl | rfl
      · simp [hx]
      · simp [hy]
    rcases Sym2.eq_iff.mp hp with h | h
    · exact hb.elim (hempty _ (Or.inl h.1) _) (hempty _ (Or.inr h.2) _)
    · exact hb.elim (hempty _ (Or.inr h.1) _) (hempty _ (Or.inl h.2) _)

/-- If both incidence sets are empty and the spine colonies differ, the
spine edge survives the fixed-forest contraction. -/
theorem projectedSpine_change_of_empty (hd : spineColony ω m n ≠ spineColony ω m (n+1))
    (hx : R.fixed (spineColony ω m n) = ∅) (hy : R.fixed (spineColony ω m (n+1)) = ∅) :
    R.projectedSpine n ≠ R.projectedSpine (n+1) := by
  intro he
  have ha := R.below_agrees_on_component hd (not_frozenStep_of_empty hx hy)
    (show R.component (spineColony ω m n) = R.component (spineColony ω m (n+1)) from he)
  exact near_not_below ω.1 n (ha.mpr (List.prefix_refl _))

/-- A change at time `n` separates all earlier projected spine vertices from
all later ones. In particular the projected spine cannot revisit a component
after leaving it. -/
theorem projectedSpine_separates (h : R.projectedSpine n ≠ R.projectedSpine (n+1))
    {a b : ℕ} (ha : a ≤ n) (hb : n < b) : R.projectedSpine a ≠ R.projectedSpine b := by
  intro he
  have hd : spineColony ω m n ≠ spineColony ω m (n+1) := fun hc ↦ h (congrArg R.component hc)
  have hf : ¬ FrozenStep R.fixed (spineColony ω m n) (spineColony ω m (n+1)) :=
    fun hf ↦ h ((R.components_iff ..).mpr (.single hf))
  have hs := R.below_agrees_on_component hd hf
    (show R.component (spineColony ω m a) = R.component (spineColony ω m b) from he)
  have hp : spine ω.1 (n+1) <+: spine ω.1 a := hs.mpr (spine_prefix ω.1 hb)
  have := hp.length_le
  simp only [length_spine] at this
  omega

/-- A changing step carries an actual free tree label between these two
components, with its original spine colony pair retained. -/
theorem freeLabel_of_projectedSpine_change
    (h : R.projectedSpine n ≠ R.projectedSpine (n+1)) :
    ∃ e, IsFreeLabel R.toCandidateRealization R.fixed e ∧
      R.originalPair e = some s(spineColony ω m n, spineColony ω m (n+1)) ∧
      s(D.tail z e, D.head z e) = s(R.projectedSpine n, R.projectedSpine (n+1)) := by
  have hd : spineColony ω m n ≠ spineColony ω m (n+1) := fun hc ↦ h (congrArg R.component hc)
  let b : ColonyTreeBond ω m := ⟨spineParticle ω.1 n, spineParticle ω.1 (n+1),
    Or.inl ⟨_, rfl⟩, hd⟩
  have hfree : ¬ b.frozen R.fixed :=
    fun hf ↦ h ((R.components_iff ..).mpr (.single ⟨b, hf, rfl⟩))
  have hcore : IsCore 0 ω m b.near := fun hb ↦ hd (Quot.sound ⟨b.adjacent, Or.inl hb⟩)
  have hcore' : IsCore 0 ω m b.far := fun hb ↦ hd (Quot.sound ⟨b.adjacent, Or.inr hb⟩)
  have ha : (lattice d).Adj (colonySite 0 ω m (spineColony ω m n))
      (colonySite 0 ω m (spineColony ω m (n+1))) := by
    change (lattice d).Adj (colonySite 0 ω m (colonyOf 0 ω m b.near))
      (colonySite 0 ω m (colonyOf 0 ω m b.far))
    rw [colonySite_core 0 ω m hcore, colonySite_core 0 ω m hcore']
    exact position_child_adj _ _ _ _
  obtain ⟨e, he, hh⟩ := R.candidate _ _ ha h
  exact ⟨e, ⟨b, hfree, he⟩, he, hh⟩

end FreeTreeRealization

end BRW.Colonies
