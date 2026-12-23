module

public import BRW.MergedStarWindows

@[expose] public section

/-! Locality of the crossing sum in §4.4. The matching at a physical
bond only matters through the set of pairs there. All its terminals
matter for conductance. The larger radius includes unpaired tips too. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Cut BRW.Merged.Star
variable [ambientStar : StarDimension]
abbrev Region := Finset (Site starDim)

def Internal (Q : Region) (b : Sym2 (Site starDim)) := ∀ x ∈ b, x ∈ Q

def Valid (D : Observations starDim) := ∀ e ∈ D.pairs,
  e.1 ∈ D.terminals ∧ e.2 ∈ D.terminals ∧ e.1.bond = e.2.bond

structure Agree (Q : Region) (D E : Observations starDim) : Prop where
  root : D.root = E.root
  stars : ∀ v : Name × Site starDim, v.2 ∈ Q → (v ∈ D.stars ↔ v ∈ E.stars)
  terminals : ∀ b, Internal Q b → D.terminalsOn b = E.terminalsOn b
  pairs : ∀ b, Internal Q b → D.edgesOn b = E.edgesOn b

variable {Q : Region} {D E : Observations starDim} {A : Set Name} {t : ℝ}

theorem Valid.internal (hd : Valid D) (ht : 0 ≤ t)
    (hQ : latticeCube 0 t ⊆ Q) (ha : ¬ beyond D A t)
    (e : NamedEdge starDim) (he : e ∈ Cut.crossing D A) : Internal Q e.1.bond := by
  have hu (u : NamedTerminal starDim) (hm : u ∈ D.terminals) (hh : u.carrier ∈ A) :
      Internal Q u.bond := by
    intro x hx
    apply hQ
    rw [mem_latticeCube_iff_dist_le _ _ ht,dist_comm]
    apply le_of_not_gt
    intro hg
    refine ha (Or.inr ⟨u,hm,hh,?_⟩)
    rcases Sym2.mem_iff.mp hx with h|h
    · exact Or.inl (h ▸ hg)
    · exact Or.inr (h ▸ hg)
  obtain ⟨hf,hg,hb⟩ := hd e he.1
  rcases he.2 with h|h
  · exact hu _ hf h.1
  · rw [hb]
    exact hu _ hg h.1

theorem Agree.reverse (h : Agree Q D E) : Agree Q E D :=
  ⟨h.root.symm,fun v hv ↦ (h.stars v hv).symm,
    fun b hb ↦ (h.terminals b hb).symm,fun b hb ↦ (h.pairs b hb).symm⟩

theorem Agree.subset (h : Agree Q D E) (hd : Valid D) (ht : 0 ≤ t)
    (hQ : latticeCube 0 t ⊆ Q) (ha : ¬ beyond D A t) :
    Cut.crossing D A ⊆ Cut.crossing E A := by
  intro e he
  have hp : e ∈ E.edgesOn e.1.bond := by
    rw [← h.pairs _ (hd.internal ht hQ ha e he)]
    exact ⟨he.1,rfl⟩
  exact ⟨hp.1,he.2⟩

structure Compare (D E : Observations starDim) (A : Set Name) : Prop where
  edges : Cut.crossing D A = Cut.crossing E A
  c : ∀ e ∈ Cut.crossing D A, D.conductance e = E.conductance e

theorem Agree.compare (h : Agree Q D E) (hd : Valid D) (he : Valid E) (ht : 0 ≤ t)
    (hQ : latticeCube 0 t ⊆ Q) (ha : ¬ beyond D A t) (ha' : ¬ beyond E A t) :
    Compare D E A := by
  refine ⟨Set.Subset.antisymm (h.subset hd ht hQ ha) (h.reverse.subset he ht hQ ha'),?_⟩
  intro e hu
  rw [Observations.conductance,Observations.conductance,h.terminals _ (hd.internal ht hQ ha e hu)]

theorem Compare.kappa (h : Compare D E A) : cutConductance D A = cutConductance E A := by
  let e : Cut.crossing D A ≃ Cut.crossing E A :=
    Equiv.subtypeEquivRight fun _ ↦ Set.ext_iff.mp h.edges _
  rw [cutConductance,cutConductance,← e.tsum_eq]
  exact tsum_congr fun q ↦ congrArg Nat.cast (h.c q.val q.property)

theorem Compare.sum (h : Compare D E A) (Φ : TestInput → ℝ≥0∞)
    (hp : ∀ e ∈ Cut.crossing D A, Φ ⟨D,A,e⟩ = Φ ⟨E,A,e⟩) :
    crossingSum Φ D A = crossingSum Φ E A := by
  let e : Cut.crossing D A ≃ Cut.crossing E A :=
    Equiv.subtypeEquivRight fun _ ↦ Set.ext_iff.mp h.edges _
  rw [crossingSum,crossingSum,← e.tsum_eq]
  exact tsum_congr fun q ↦ congrArg₂ (· * ·) (congrArg Nat.cast (h.c q.val q.property))
    (hp q.val q.property)

end BRW.Merged.Ports
