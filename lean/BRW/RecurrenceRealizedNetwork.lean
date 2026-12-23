module

public import BRW.RecurrenceHiddenNetwork
public import BRW.RecurrenceQuotientEnds

@[expose] public section

/-! A graph with the physical free-bond indicators realizes the marked tree.
Its measurable ray selects only free edges, and the finite root component
found by deleting each selected edge is exactly its measurable cut. -/

noncomputable section
open LatticeProb
open scoped Classical

namespace BRW.Recurrence.SampledGraph
open Colonies

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {ω : SpatialSample d} {m : BudMarking}
    (G : SampledGraph Ω) (z : Ω)
    (R : SampleForestCoding ω m (fun e ↦ (G.ends z e).1) (fun e ↦ (G.ends z e).2) (G.root z))

private theorem joins_iff (E : ℕ × ℕ) (v w : ℕ) : Joins E v w ↔ s(E.1,E.2) = s(v,w) := by
  rw [Sym2.eq_iff]
  exact or_congr Prod.ext_iff Prod.ext_iff

private theorem reverse_reach {r : ℕ → ℕ → Prop} (hs : ∀ a b, r a b → r b a) {a b : ℕ}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.head (hs _ _ h)

theorem realizes
    (hk : ∀ e, G.keep z e ↔ IsFreeLabel R.toCandidateRealization R.fixed e)
    (hcol : ∀ C, {u : Particle ω.1 | colonyOf 0 ω m u = C}.Finite)
    (hroot : ∀ n : ℕ, {w : List ℕ | w ∈ kestenTree ω.1 ∧ ¬ (spine ω.1 (n+1) <+: w)}.Finite) :
    ∃ R' : FreeTreeRealization G.rayData z ω m, R'.fixed = R.fixed := by
  have congrStep (K : ℕ → Prop) (A : Set ℕ)
      (h : ∀ e, K e ↔ e ∈ A ∧ IsFreeLabel R.toCandidateRealization R.fixed e) :
      LabelStep (G.ends z) K = FreeStep R.toCandidateRealization R.fixed A := by
    funext a b
    apply propext
    constructor
    · rintro ⟨e,he,hab⟩
      exact ⟨e,(h e).mp he |>.1,(h e).mp he |>.2,(joins_iff _ _ _).mp hab⟩
    · rintro ⟨e,ha,hf,hab⟩
      exact ⟨e,(h e).mpr ⟨ha,hf⟩,(joins_iff _ _ _).mpr hab⟩
  have hkeep := congrStep (G.keep z) Set.univ (fun e ↦ by simp [hk e])
  have hhas : G.hasFreeRay z := by
    change LongPaths (G.root z) (LabelStep (G.ends z) (G.keep z))
    rw [hkeep]
    exact R.arbitrarily_long_free_paths hcol
  have huse (e : ℕ) : G.usable z e ↔ IsFreeLabel R.toCandidateRealization R.fixed e :=
    (imp_iff_right hhas).trans (hk e)
  have hall := congrStep (G.usable z) Set.univ (fun e ↦ by simp [huse e])
  have hwithout (n : ℕ) : G.without z n =
      FreeStep R.toCandidateRealization R.fixed {e | e ≠ G.edge z n} :=
    congrStep _ _ (fun e ↦ by simp only [huse e, Set.mem_ofPred_eq, and_comm])
  have hray (n : ℕ) : IsFreeLabel R.toCandidateRealization R.fixed (G.edge z n) :=
    (huse _).mp (G.edge_spec z n).1
  have hends (n : ℕ) := (joins_iff _ _ _).mp (G.edge_spec z n).2
  have hstep (n : ℕ) : FreeStep R.toCandidateRealization R.fixed Set.univ
      (G.vertex z n) (G.vertex z (n+1)) := hall ▸ (G.vertex_spec z).2.2 n
  have side (n : ℕ) : ∀ v, v ∈ G.side z n ↔ Relation.ReflTransGen
      (FreeStep R.toCandidateRealization R.fixed {e | e ≠ G.edge z n}) (G.root z) v := by
    have hs : G.rootSide z n = {v | Relation.ReflTransGen
        (FreeStep R.toCandidateRealization R.fixed {e | e ≠ G.edge z n}) (G.root z) v} := by
      unfold rootSide
      rw [hwithout]
    have hfin := R.finite_root_side_of_ray hroot _ (G.vertex_spec z).1 (G.vertex_spec z).2.1 hstep
      n (G.edge z n) (hray n) (hends n)
    have hsymm (a b : ℕ) (h : G.without z n a b) : G.without z n b a := by
      obtain ⟨e,he,hab⟩ := h
      exact ⟨e,he,hab.symm⟩
    have hout : G.vertex z (n+1) ∉ G.rootSide z n := by
      intro hnext
      have hcur := G.vertex_in_rootSide z n
      have hp := (reverse_reach hsymm hcur).trans hnext
      have hp' := reverse_reach hsymm hp
      rw [hwithout] at hp hp'
      apply R.bridges _ (hray n)
      rcases Sym2.eq_iff.mp (hends n) with hh | hh
      · exact hh.1 ▸ hh.2 ▸ hp
      · exact hh.1 ▸ hh.2 ▸ hp'
    intro v
    exact (G.side_exact z n (hs ▸ hfin) hout v).trans (hs ▸ Iff.rfl)
  let F : FreeTreeCoding G.rayData z ω m := {R with ray_free := hray, side_iff_reachable := side}
  exact ⟨F.toFreeTreeRealization,rfl⟩

end BRW.Recurrence.SampledGraph