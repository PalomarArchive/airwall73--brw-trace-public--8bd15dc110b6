module

public import BRW.MergedColonyRay
public import BRW.MergedConnected

@[expose] public section

/-! Section 7.1. The edges of the spanning tree yield walks in the
physical network, and the compressed spine supplies infinitely many
different vertices. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Merged
open Contracted Simplified.Dimer
variable {d : ℕ} [NeZero d] (ω : SpatialSample d) (hl : LocFin ω)

theorem gamma_contains : (graph ω).Adj ≤ (gammaNet ω hl).Adj := by
  intro a b h
  rw [Network.adj_iff]
  obtain ⟨e,h⟩ := h
  refine ⟨e.gamma,?_⟩
  change e.gamma.val.1 = (a,b) ∨ e.gamma.val.1 = (b,a)
  have he : e.gamma.val.1 = (e.src,e.dst) ∨ e.gamma.val.1 = (e.dst,e.src) :=
    (Sym2.eq_iff.mp e.gamma_ends).imp (fun h' ↦ Prod.ext h'.1 h'.2) (fun h' ↦ Prod.ext h'.1 h'.2)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he
  · exact he.symm

theorem gamma_connected : (gammaNet ω hl).Connected := by
  intro x y
  apply Relation.ReflTransGen.mono (gamma_contains ω hl) x y
  rw [← SimpleGraph.reachable_eq_reflTransGen]
  exact ((from_root ω x).symm.trans (from_root ω y))

theorem gamma_network (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∀ᵐ ω ∂spatialLaw p d, Infinite (Colon ω) ∧ Countable (Colon ω) ∧
      ∃ hl : LocFin ω, (gammaNet ω hl).Connected := by
  filter_upwards [unique_ray p hd,locallyFinite_ae p hd 0] with ω h hl
  obtain ⟨r,hr,_⟩ := h
  have hc := gamma_connected ω hl
  exact ⟨Infinite.of_injective r hr.2.1,
    (gammaNet ω hl).countable_of_connected hc (gammaRoot ω),hl,hc⟩

end BRW.Merged
