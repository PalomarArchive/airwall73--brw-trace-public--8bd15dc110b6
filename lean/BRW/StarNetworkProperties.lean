module

public import BRW.ObservedNetwork

@[expose] public section

/-! Endpoints, positive weights, and local finiteness of the observed
multigraph of §3.1. Different terminal pairs can have the same two stars. -/

noncomputable section
open LatticeProb

namespace BRW

variable {d : ℕ} {T : Set (List ℕ)}

def StarNetwork.incident (G : StarNetwork d) (v : Name × Site d) : Set (NamedEdge d) :=
  {e ∈ G.edges | v ∈ G.endpoints e}

variable {S : List ℕ → Site d} {hr : [] ∈ T} {f : TreeNames T} {M : BondDraw T S}

private theorem candidate_terminals {e : NamedEdge d} (he : e ∈ (observeDraw S hr f M).pairs) :
    ∃ t u : Terminal T, Opposite S t u ∧ e = (namedTerminal S f t, namedTerminal S f u) := by
  obtain ⟨⟨t,u⟩, hp, rfl⟩ := he
  exact ⟨t,u,drawPairs_opposite M hp,rfl⟩

theorem candidate_endpoints_mem {e : NamedEdge d}
    (he : e ∈ (observeDraw S hr f M).network.edges) {v : Name × Site d}
    (hv : v ∈ (observeDraw S hr f M).network.endpoints e) :
    v ∈ (observeDraw S hr f M).network.vertices := by
  obtain ⟨t,u,_,rfl⟩ := candidate_terminals (hr := hr) he
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨t.carrier, rfl⟩
  · exact ⟨u.carrier, rfl⟩

theorem candidate_conductance_pos (hfin : ∀ b, (bondTerminals T S b).Finite) {e : NamedEdge d}
    (he : e ∈ (observeDraw S hr f M).network.edges) :
    0 < (observeDraw S hr f M).network.conductance e := by
  obtain ⟨t,u,_,rfl⟩ := candidate_terminals (hr := hr) he
  let b := (namedTerminal S f t).bond
  change 0 < 4 * ((observeDraw S hr f M).terminalsOn b).ncard
  have hset := observeTree_terminalsOn S hr f (drawPairs M) b
  have hfn : ((observeDraw S hr f M).terminalsOn b).Finite :=
    hset.symm ▸ (hfin b).image (namedTerminal S f)
  have hn : 0 < ((observeDraw S hr f M).terminalsOn b).ncard :=
    (Set.ncard_pos hfn).mpr ⟨namedTerminal S f t, ⟨⟨t,rfl⟩,rfl⟩⟩
  omega

private theorem candidate_project_eq {e : NamedEdge d} (he : e ∈ (observeDraw S hr f M).pairs) :
    e.1.bond = s(e.1.site, e.2.site) := by
  obtain ⟨t,u,ho,rfl⟩ := candidate_terminals (hr := hr) he
  change s(t.site S, t.toward S) = s(t.site S, u.site S)
  rw [ho.2.2]

variable {y : Site d} {δ : StepField d} {M : BondDraw T (position y δ)}

theorem candidate_sites_adj {e : NamedEdge d} (he : e ∈ (observeDraw (position y δ) hr f M).pairs) :
    (lattice d).Adj e.1.site e.2.site := by
  obtain ⟨t,u,ho,rfl⟩ := candidate_terminals (hr := hr) he
  change (lattice d).Adj (t.site (position y δ)) (u.site (position y δ))
  rw [← ho.2.2]
  exact t.site_adj_toward y δ

theorem candidate_loopless {e : NamedEdge d}
    (he : e ∈ (observeDraw (position y δ) hr f M).network.edges) :
    ¬((observeDraw (position y δ) hr f M).network.endpoints e).IsDiag := by
  intro h
  have hp : (e.1.carrier, e.1.site) = (e.2.carrier, e.2.site) := Sym2.mk_isDiag_iff.mp h
  exact (candidate_sites_adj (hr := hr) he).ne (congrArg Prod.snd hp)

private theorem adjacent_mem_nbrFinset {x z : Site d} (h : (lattice d).Adj x z) : z ∈ nbrFinset x := by
  obtain ⟨i, hi | hi⟩ := h
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩

/-- At a named star every candidate projects to one of the finitely many
nearest-neighbor bonds at its site. Each such bond contributes a finite draw. -/
theorem finite_incident_candidates (v : Name × Site d) :
    ((observeDraw (position y δ) hr f M).network.incident v).Finite := by
  let D := observeDraw (position y δ) hr f M
  have hb (b : Sym2 (Site d)) : (D.edgesOn b).Finite := by
    rw [show D.edgesOn b = _ from observeDraw_edgesOn (position y δ) hr f M b]
    exact Finset.finite_toSet _
  apply ((nbrFinset v.2).finite_toSet.biUnion (fun z _ ↦ hb s(v.2,z))).subset
  rintro e ⟨he,hv⟩
  have ha := candidate_sites_adj (hr := hr) he
  have hproj := candidate_project_eq (hr := hr) he
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact Set.mem_biUnion (Finset.mem_coe.mpr (adjacent_mem_nbrFinset ha)) ⟨he,hproj⟩
  · exact Set.mem_biUnion (Finset.mem_coe.mpr (adjacent_mem_nbrFinset ha.symm))
      ⟨he,hproj.trans Sym2.eq_swap⟩

end BRW
