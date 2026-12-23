module

public import BRW.FiveDimensionalEstimates
public import BRW.StarNetworkProperties
public import BRW.TreeCompletion

@[expose] public section

/-! Transfer the positive conductances, unit steps and pair-mass bound from
the randomized star network of §3.1 to the finite sums used in §4. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped BigOperators Classical

namespace BRW.Five

variable {T : Set (List ℕ)} {y : Site 5} {δ : StepField 5}

private theorem dist_le_one_of_lattice_adj {x z : Site 5} (hx : (lattice 5).Adj x z) :
    dist x z ≤ 1 := by
  obtain ⟨i, hi | hi⟩ := hx
  · rw [hi, dist_self_add_right, unit, Pi.norm_single]
    norm_num
  · rw [hi, dist_self_add_left, unit, Pi.norm_single]
    norm_num

theorem observeDraw_candidateGeometry (hr : [] ∈ T)
    (hf : ∀ b, (bondTerminals T (position y δ) b).Finite)
    (f : TreeNames T) (M : BondDraw T (position y δ)) :
    CandidateGeometry (observeDraw (position y δ) hr f M) := by
  intro e
  constructor
  · have hp : 0 < (observeDraw (position y δ) hr f M).conductance e.val :=
      candidate_conductance_pos (hr := hr) (f := f) (M := M) hf e.property
    change (0 : ℝ) < ((observeDraw (position y δ) hr f M).conductance e.val : ℝ)
    exact_mod_cast hp
  · have ha : (lattice 5).Adj e.val.1.site e.val.1.toward := by
      obtain ⟨p, _, hp⟩ := e.property
      rw [← hp]
      exact p.1.site_adj_toward y δ
    have he : s((bondEnds (project e)).1, (bondEnds (project e)).2) =
        s(e.val.1.site, e.val.1.toward) := bondEnds_mk (project e)
    rcases Sym2.eq_iff.mp he with ⟨hx,hz⟩ | ⟨hx,hz⟩
    · rw [hx,hz]
      exact dist_le_one_of_lattice_adj ha
    · rw [hx,hz]
      exact dist_le_one_of_lattice_adj ha.symm

theorem observeDraw_pairMass (S : List ℕ → Site 5) (hr : [] ∈ T)
    (hf : ∀ b, (bondTerminals T S b).Finite)
    (f : TreeNames T) (hi : Function.Injective f) (M : BondDraw T S)
    (hm : ∀ b, Shearer.IsMatching (M b)) :
    PairMass (observeDraw S hr f M) := by
  let D := observeDraw S hr f M
  intro b F hF
  let U := F.image (fun e : Candidate D ↦ e.val)
  have hsub : U ⊆ observedEdgesOn S f M b := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    have hmem : v.val ∈ D.edgesOn b := ⟨v.property, hF v hv⟩
    rwa [show D.edgesOn b = _ from observeDraw_edgesOn S hr f M b] at hmem
  have hcount : (D.terminalsOn b).ncard = bondTerminalNumber T S b :=
    observed_terminal_count S hr f hi (drawPairs M) b
  have hsum : ∑ e ∈ F, D.conductance e.val ≤ 2 * (D.terminalsOn b).ncard ^ 2 := by
    rw [hcount]
    calc
      _ = ∑ e ∈ U, D.conductance e := (Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)).symm
      _ ≤ ∑ e ∈ observedEdgesOn S f M b, D.conductance e := Finset.sum_le_sum_of_subset hsub
      _ ≤ _ := observeDraw_mass_le S hr f hi M b (hf b) (hm b).1 (hm b).2
  change ∑ e ∈ F, (D.conductance e.val : ℝ) ≤ 2 * ((D.terminalsOn b).ncard : ℝ) ^ 2
  exact_mod_cast hsum

theorem treeRandomization_geometry (hr : [] ∈ T)
    (hf : ∀ b, (bondTerminals T (position y δ) b).Finite) :
    ∀ᵐ z ∂treeRandomization T (position y δ) hf,
      CandidateGeometry (observeDraw (position y δ) hr z.1 z.2) ∧
      PairMass (observeDraw (position y δ) hr z.1 z.2) := by
  filter_upwards [treeRandomization_good T (position y δ) hf] with z hz
  exact ⟨observeDraw_candidateGeometry hr hf z.1 z.2,
    observeDraw_pairMass _ hr hf z.1 hz.1 z.2 (fun b ↦ (hz.2 b).1)⟩

end BRW.Five
