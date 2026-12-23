module

public import BRW.RecurrenceColonies

@[expose] public section

/-! The geometric comparison at the end of §5. A trace vertex occupied only
by buds is mapped to its unique neighbour. One colony represents each remaining
site, with the root colony representing the initial site. -/

noncomputable section

namespace BRW.Colonies

open LatticeProb

variable {d : ℕ} [NeZero d]
variable (y : Site d) (ω : SpatialSample d) (m : BudMarking)

def coreSites : Set (Site d) :=
  {x | ∃ u : Particle ω.1, IsCore y ω m u ∧ position y ω.2 u.val = x}

theorem colonySite_mem_coreSites (C : Colony y ω m) : colonySite y ω m C ∈ coreSites y ω m := by
  obtain ⟨u, hu, rfl⟩ := exists_core_in_colony y ω m C
  exact ⟨u, hu, (colonySite_core y ω m hu).symm⟩

omit [NeZero d] in
theorem particles_of_trace_adj {x z : visitedSites y ω} (h : (spatialTrace y ω).Adj x z) :
    ∃ u v : Particle ω.1, ParticleAdj u v ∧
      position y ω.2 u.val = x.val ∧ position y ω.2 v.val = z.val := by
  obtain ⟨w, hn, hw, hp, hs⟩ := h.2
  let u : Particle ω.1 := ⟨w.dropLast, hp⟩
  let v : Particle ω.1 := ⟨w, hw⟩
  have he : ParticleAdj u v := Or.inl ⟨w.getLast hn, (List.dropLast_append_getLast hn).symm⟩
  obtain hs | hs := hs
  · exact ⟨u, v, he, hs⟩
  · exact ⟨v, u, he.symm, hs.2, hs.1⟩

/-- Every trace neighbour of a bud-only site is its west neighbour, and
that neighbour carries a core particle. -/
theorem bud_only_neighbor {x z : visitedSites y ω} (h : (spatialTrace y ω).Adj x z)
    (hx : x.val ∉ coreSites y ω m) :
    z.val = x.val - unit (0 : Fin d) ∧ z.val ∈ coreSites y ω m := by
  obtain ⟨u, v, he, hu, hv⟩ := particles_of_trace_adj y ω h
  have hb : IsBud y ω m u := by
    by_contra hc
    exact hx ⟨u, hc, hu⟩
  exact ⟨hv.symm.trans ((hb.2.2.2 v he).trans (congrArg (· - unit (0 : Fin d)) hu)),
    v, adjacent_not_both_buds y ω m he hb, hv⟩

/-- Collapse each bud-only leaf to its neighbouring core site. -/
def coreSiteOf (x : visitedSites y ω) : coreSites y ω m := by
  classical
  exact if hx : x.val ∈ coreSites y ω m then ⟨x.val, hx⟩ else
    ⟨x.val - unit (0 : Fin d), by
      obtain ⟨w, hw, hs⟩ := x.property
      let u : Particle ω.1 := ⟨w, hw⟩
      have hb : IsBud y ω m u := by
        by_contra hc
        exact hx ⟨u, hc, hs⟩
      have hm := colonySite_mem_coreSites y ω m (colonyOf y ω m u)
      simpa only [colonySite_bud y ω m hb, show position y ω.2 u.val = x.val from hs] using hm⟩

theorem coreSiteOf_val {x : visitedSites y ω} (hx : x.val ∈ coreSites y ω m) :
    (coreSiteOf y ω m x).val = x.val := by simp [coreSiteOf, hx]

theorem coreSiteOf_val_of_bud_only {x : visitedSites y ω} (hx : x.val ∉ coreSites y ω m) :
    (coreSiteOf y ω m x).val = x.val - unit (0 : Fin d) := by simp [coreSiteOf, hx]

theorem coreSiteOf_eq_of_bud_only {x z : visitedSites y ω} (h : (spatialTrace y ω).Adj x z)
    (hx : x.val ∉ coreSites y ω m) : coreSiteOf y ω m x = coreSiteOf y ω m z := by
  obtain ⟨hz, hcore⟩ := bud_only_neighbor y ω m h hx
  exact Subtype.ext ((coreSiteOf_val_of_bud_only y ω m hx).trans
    (hz.symm.trans (coreSiteOf_val y ω m hcore).symm))

theorem finite_coreSiteOf_fiber (t : coreSites y ω m) :
    {x : visitedSites y ω | coreSiteOf y ω m x = t}.Finite := by
  have hf : ({t.val, t.val + unit (0 : Fin d)} : Set (Site d)).Finite :=
    (Set.finite_singleton _).insert _
  apply (hf.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
  intro x hx
  change coreSiteOf y ω m x = t at hx
  have he := congrArg Subtype.val hx
  by_cases hc : x.val ∈ coreSites y ω m
  · exact Or.inl ((coreSiteOf_val y ω m hc).symm.trans he)
  · right
    change x.val = t.val + unit (0 : Fin d)
    rw [← he, coreSiteOf_val_of_bud_only y ω m hc, sub_add_cancel]

def coreAt (t : coreSites y ω m) : Particle ω.1 := t.property.choose

def representative (t : coreSites y ω m) : Colony y ω m := by
  classical
  exact if t.val = y then colonyOf y ω m (root ω.1) else colonyOf y ω m (coreAt y ω m t)

theorem representative_site (t : coreSites y ω m) :
    colonySite y ω m (representative y ω m t) = t.val := by
  classical
  by_cases ht : t.val = y
  · rw [representative, ite_eq_left ht]
    exact (colonySite_core y ω m (root_isCore y ω m)).trans ((position_nil _ _).trans ht.symm)
  · have hs := t.property.choose_spec
    rw [representative, ite_eq_right ht]
    exact (colonySite_core y ω m (show IsCore y ω m (coreAt y ω m t) from hs.1)).trans hs.2

theorem representative_injective : Function.Injective (representative y ω m) := by
  intro t s h
  apply Subtype.ext
  simpa only [representative_site] using congrArg (colonySite y ω m) h

/-- The part of the construction of the labelled multigraph used in the comparison.
After contracting the fixed forest, an uncollapsed pair of colonies at neighbouring
sites has a unit edge. The original pair can still be read from the edge label. -/
structure CandidateRealization (tail head : ℕ → ℕ) (o : ℕ) where
  component : Colony y ω m → ℕ
  root_component : component (colonyOf y ω m (root ω.1)) = o
  finite_components : ∀ v, {C | component C = v}.Finite
  originalPair : ℕ → Option (Sym2 (Colony y ω m))
  candidate : ∀ C D, (lattice d).Adj (colonySite y ω m C) (colonySite y ω m D) →
    component C ≠ component D → ∃ e, originalPair e = some s(C,D) ∧
      s(tail e, head e) = s(component C, component D)

variable {tail head : ℕ → ℕ} {o : ℕ}

/-- Ordered trace edges whose endpoints have different images. -/
abbrev ActiveArc (vertex : visitedSites y ω → ℕ) :=
  {a : visitedSites y ω × visitedSites y ω //
    (spatialTrace y ω).Adj a.1 a.2 ∧ vertex a.1 ≠ vertex a.2}

/-- Data for pulling a test voltage from the labelled multigraph back to the trace. -/
structure TraceProjection (y : Site d) (ω : SpatialSample d) (tail head : ℕ → ℕ) (o : ℕ) where
  vertex : visitedSites y ω → ℕ
  root_eq : vertex (traceRoot y ω) = o
  finite_fiber : ∀ v, {x | vertex x = v}.Finite
  edge : ActiveArc y ω vertex ↪ ℕ × Bool
  ends : ∀ a, (vertex a.val.1, vertex a.val.2) =
    if (edge a).2 then (tail (edge a).1, head (edge a).1) else (head (edge a).1, tail (edge a).1)

namespace CandidateRealization

variable {y ω m}
variable (H : CandidateRealization y ω m tail head o)

def vertex (x : visitedSites y ω) : ℕ := H.component (representative y ω m (coreSiteOf y ω m x))

theorem vertex_root : H.vertex (traceRoot y ω) = o := by
  have h : (traceRoot y ω).val ∈ coreSites y ω m :=
    ⟨root ω.1, root_isCore y ω m, position_nil _ _⟩
  have hs : (coreSiteOf y ω m (traceRoot y ω)).val = y := coreSiteOf_val y ω m h
  simpa only [vertex, representative, ite_eq_left hs] using H.root_component

theorem vertex_finite_fiber (v : ℕ) : {x | H.vertex x = v}.Finite := by
  have hr := (H.finite_components v).preimage (representative_injective y ω m).injOn
  exact hr.preimage' (fun t _ ↦ finite_coreSiteOf_fiber y ω m t)

abbrev Active := ActiveArc y ω H.vertex

private theorem core_ends (a : H.Active) : a.val.1.val ∈ coreSites y ω m ∧
    a.val.2.val ∈ coreSites y ω m := by
  constructor
  · by_contra h
    exact a.property.2 (congrArg (fun t ↦ H.component (representative y ω m t))
      (coreSiteOf_eq_of_bud_only y ω m a.property.1 h))
  · by_contra h
    exact a.property.2 (congrArg (fun t ↦ H.component (representative y ω m t))
      (coreSiteOf_eq_of_bud_only y ω m a.property.1.symm h).symm)

def rep (x : visitedSites y ω) := representative y ω m (coreSiteOf y ω m x)

private theorem rep_site_of_core {x : visitedSites y ω} (h : x.val ∈ coreSites y ω m) :
    colonySite y ω m (rep (m := m) x) = x.val :=
  (representative_site y ω m _).trans (coreSiteOf_val y ω m h)

theorem edge_exists (a : H.Active) :
    ∃ e, H.originalPair e = some s(rep (m := m) a.val.1, rep (m := m) a.val.2) ∧
      s(tail e, head e) = s(H.vertex a.val.1, H.vertex a.val.2) := by
  apply H.candidate _ _ _ a.property.2
  change (lattice d).Adj (colonySite y ω m (rep (m := m) a.val.1))
    (colonySite y ω m (rep (m := m) a.val.2))
  rw [rep_site_of_core (H.core_ends a).1, rep_site_of_core (H.core_ends a).2]
  exact a.property.1.1

def directedLabel (a : H.Active) : ℕ × Bool :=
  let e := (H.edge_exists a).choose
  (e, decide (H.vertex a.val.1 = tail e))

theorem directedLabel_ends (a : H.Active) :
    (H.vertex a.val.1, H.vertex a.val.2) =
      if (H.directedLabel a).2 then (tail (H.directedLabel a).1, head (H.directedLabel a).1)
      else (head (H.directedLabel a).1, tail (H.directedLabel a).1) := by
  let e := (H.edge_exists a).choose
  change _ = if decide (H.vertex a.val.1 = tail e) then (tail e, head e) else (head e, tail e)
  have hs : s(tail e, head e) = s(H.vertex a.val.1, H.vertex a.val.2) :=
    (H.edge_exists a).choose_spec.2
  obtain ht | ht := Sym2.eq_iff.mp hs
  · rw [ite_eq_left (decide_eq_true ht.1.symm), ht.1, ht.2]
  · have hne : H.vertex a.val.1 ≠ tail e :=
      fun h ↦ a.property.2 (h.trans ht.1)
    rw [ite_eq_right (fun hb ↦ hne (of_decide_eq_true hb)), ht.1, ht.2]

theorem directedLabel_injective : Function.Injective H.directedLabel := by
  intro a b h
  have he := congrArg Prod.fst h
  change (H.edge_exists a).choose = (H.edge_exists b).choose at he
  have hpair := Option.some.inj (((H.edge_exists a).choose_spec.1.symm.trans
    (congrArg H.originalPair he)).trans (H.edge_exists b).choose_spec.1)
  have hv : (H.vertex a.val.1, H.vertex a.val.2) = (H.vertex b.val.1, H.vertex b.val.2) := by
    rw [H.directedLabel_ends a, h, ← H.directedLabel_ends b]
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rcases Sym2.eq_iff.mp hpair with hp | hp
    · simpa only [rep_site_of_core (H.core_ends a).1, rep_site_of_core (H.core_ends b).1]
        using congrArg (colonySite y ω m) hp.1
    · have hc := congrArg H.component hp.1
      exact (b.property.2 ((congrArg Prod.fst hv).symm.trans hc)).elim
  · apply Subtype.ext
    rcases Sym2.eq_iff.mp hpair with hp | hp
    · simpa only [rep_site_of_core (H.core_ends a).2, rep_site_of_core (H.core_ends b).2]
        using congrArg (colonySite y ω m) hp.2
    · have hc := congrArg H.component hp.1
      exact (b.property.2 ((congrArg Prod.fst hv).symm.trans hc)).elim

def traceProjection : TraceProjection y ω tail head o where
  vertex := H.vertex
  root_eq := H.vertex_root
  finite_fiber := H.vertex_finite_fiber
  edge := ⟨H.directedLabel, H.directedLabel_injective⟩
  ends := H.directedLabel_ends

end CandidateRealization

end BRW.Colonies
