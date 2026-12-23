module

public import BRW.RecurrenceFiniteReconnection
public import BRW.RecurrencePrefixEnumeration
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! Comparing an actual plane-prefix probability with the product of the
local plane-code weights of a named tree. The two exterior incidences are
the formal entrance at the root and the distinguished outgoing bond.
The comparison requires a finite bijection preserving offspring counts.
The separate problem of enumerating all physical realizations of a fixed
public record is not assumed by the main exchange equivalence. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Recurrence
open Colonies

variable {d k n : ℕ} [NeZero d] (p : CriticalOffspring)

private theorem inventory_sum (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (r z : Fin n) (I : Fin n → Finset ℕ)
    (h : ∀ v, (I v).card = T.degree v + (if v = r then 1 else 0) + (if v = z then 1 else 0)) :
    ∑ v, (I v).card = 2 * n := by
  classical
  simp_rw [h,sum_add_distrib]
  have he := hT.card_edgeFinset
  simp only [Fintype.card_fin] at he
  simp [T.sum_degrees_eq_twice_card_edges]
  omega

/-- This uses only finite data about a glued plane assignment. No
distributional assumption about a named block enters the calculation. -/
theorem prefix_mass_eq_product (P : DecoratedPrefix d) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (r z : Fin n) (I : Fin n → Finset ℕ) (dir : Fin n → ℕ → Dir d)
    (a : Fin n → ℕ)
    (inventory : ∀ v, (I v).card = T.degree v + (if v = r then 1 else 0) + (if v = z then 1 else 0))
    (c : ∀ v, {c : PlaneColonyCode // c.Valid k (I v) (dir v) (a v)})
    (part : ((v : Fin n) × (c v).val.1) ≃ P.tree.parents)
    (degrees : ∀ v u, P.tree.degree (part ⟨v,u⟩).val = ((c v).val.2 u).2.length) :
    markedLaw p d P.event = ∏ v, PlaneColonyCode.weight d p (I v) (c v).val := by
  have count : (∑ v, (c v).val.1.card) = P.tree.parents.card := by
    simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_congr part
  have counts v : (c v).val.1.card + (I v).card - 2 + 2 = (c v).val.1.card + (I v).card := by
    have hc := card_pos.mpr ⟨_,(c v).property.root_mem⟩
    have hi := card_pos.mpr ⟨_,(c v).property.entrance_mem⟩
    omega
  have steps : (∑ v, ((c v).val.1.card + (I v).card - 2)) = P.tree.parents.card := by
    have aux := Finset.sum_congr (s₁ := univ) rfl (fun v _ ↦ counts v)
    simp only [sum_add_distrib,count,inventory_sum T hT r z I inventory,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul] at aux
    omega
  have families : (∏ v, ∏ u : (c v).val.1, p.μ ((c v).val.2 u).2.length) =
      ∏ u ∈ P.tree.parents, p.μ (P.tree.degree u) := by
    calc
      _ = ∏ x : (v : Fin n) × (c v).val.1, p.μ (P.tree.degree (part x).val) := by
        rw [Fintype.prod_sigma]
        simp_rw [degrees]
      _ = ∏ u : P.tree.parents, p.μ (P.tree.degree u.val) :=
        part.prod_comp (fun u ↦ p.μ (P.tree.degree u.val))
      _ = _ := prod_attach P.tree.parents (fun u ↦ p.μ (P.tree.degree u))
  rw [DecoratedPrefix.event,P.tree.decoratedEvent_mass]
  simp only [PlaneColonyCode.weight,prod_mul_distrib,prod_pow_eq_pow_sum,count,steps,families]

/-- Relative mass after summing *assignments* of all local plane codes.
The family `prefix` specifies a particle realization with the given
inventory and degrees for each assignment. Any identification of this
sum with a physical event must justify its multiplicities separately. -/
theorem sum_prefix_mass_mul_colours (W : WeightExpansion p k d)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) (r z : Fin n)
    (I : Fin n → Finset ℕ) (dir : Fin n → ℕ → Dir d) (a : Fin n → ℕ) (ha : ∀ v, a v ∈ I v)
    (J : ∀ v, (I v).powerset)
    (inventory : ∀ v, (I v).card = T.degree v + (if v = r then 1 else 0) + (if v = z then 1 else 0))
    (prefixOf : (∀ v, {c : PlaneColonyCode // c.Valid k (I v) (dir v) (a v)}) → DecoratedPrefix d)
    (part : ∀ c, ((v : Fin n) × (c v).val.1) ≃ (prefixOf c).tree.parents)
    (degrees : ∀ c v u, (prefixOf c).tree.degree (part c ⟨v,u⟩).val = ((c v).val.2 u).2.length) :
    (∑' c, markedLaw p d (prefixOf c).event * ∏ v, W.fixedSubsetLaw (I v) (dir v) (J v)) =
      ∏ v, coloringMass W.ε W.B (I v) (dir v) (J v) := by
  rw [← W.sum_coloured_plane_codes I dir a ha J]
  apply tsum_congr
  intro c
  rw [prefix_mass_eq_product p (prefixOf c) T hT r z I dir a inventory c (part c) (degrees c),
    prod_mul_distrib]

end BRW.Recurrence

#print axioms BRW.Recurrence.prefix_mass_eq_product
#print axioms BRW.Recurrence.sum_prefix_mass_mul_colours
