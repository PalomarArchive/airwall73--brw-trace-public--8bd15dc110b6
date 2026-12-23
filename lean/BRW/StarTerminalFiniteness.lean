module

public import BRW.StarTerminals
public import BRW.MeanOccupation

@[expose] public section

/-! Bond finiteness, spine terminals, and the root side of a spine cut in the
spatial Kesten tree. -/

noncomputable section

namespace BRW

open LatticeProb MeasureTheory
open scoped ENNReal

/-- On one event of probability one, every unordered bond carries finitely
many actual terminals. The conclusion holds in every dimension above four. -/
theorem finite_bondTerminals_ae {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 4 < d)
    (y : Site d) :
    ∀ᵐ ω ∂spatialLaw p d, ∀ b : Sym2 (Site d),
      (bondTerminals (kestenTree ω.1 : Set (List ℕ)) (position y ω.2) b).Finite := by
  apply ((meanOccupation p d hd).2.2 y).mono
  intro ω h b
  induction b using Sym2.ind with
  | _ u v => exact finite_bondTerminals_of_localTime _ (h u) (h v)

variable (ω : KestenSample) (n : ℕ)

theorem spine_isStar : IsStar (kestenTree ω : Set (List ℕ)) (spine ω n) :=
  Or.inr ⟨(ω.1 n).2.val, spine_mem_kestenTree ω (n+1)⟩

theorem spine_isTreeEdge : IsTreeEdge (kestenTree ω : Set (List ℕ)) (spine ω (n+1)) :=
  ⟨by simp [spine], spine_mem_kestenTree ω (n+1),
    by
      change (spine ω (n+1)).dropLast ∈ kestenTree ω
      rw [spine, List.dropLast_concat]
      exact spine_mem_kestenTree ω n⟩

def spineParentTerminal : Terminal (kestenTree ω : Set (List ℕ)) :=
  parentTerminal (spine_isTreeEdge ω n)

def spineChildTerminal : Terminal (kestenTree ω : Set (List ℕ)) :=
  childTerminal (spine_isTreeEdge ω n) (spine_isStar ω (n+1))

theorem spineTerminals_truePair : TruePair (spineParentTerminal ω n) (spineChildTerminal ω n) :=
  truePair_parent_child _ _

@[simp] theorem spineParentTerminal_carrier :
    (spineParentTerminal ω n).carrier.val = spine ω n := by
  simp [spineParentTerminal, parentTerminal, Terminal.carrier, spine]

@[simp] theorem spineChildTerminal_carrier :
    (spineChildTerminal ω n).carrier.val = spine ω (n+1) := rfl

/-- A star stays on the root side of the cut from spine level n to n+1 iff its
genealogical address does not descend from the upper endpoint. -/
def rootSideStars : Set (Star (kestenTree ω : Set (List ℕ))) :=
  {s | ¬ spine ω (n+1) <+: s.val}

theorem rootStar_mem_rootSideStars : rootStar (root_mem_ordinaryTree (kestenDegree ω)) ∈
    rootSideStars ω n := by
  intro h
  have hl := h.length_le
  simp [rootStar] at hl

theorem spineParent_mem_rootSideStars : (spineParentTerminal ω n).carrier ∈ rootSideStars ω n := by
  intro h
  simpa using h.length_le

theorem spineChild_notMem_rootSideStars : (spineChildTerminal ω n).carrier ∉ rootSideStars ω n :=
  fun h ↦ h (List.prefix_refl _)

end BRW
