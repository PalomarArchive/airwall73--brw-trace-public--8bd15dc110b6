module

public import BRW.SimplifiedDimerJoinProbability
public import BRW.SimplifiedDimerPublicLaw

@[expose] public section

/-! Finite unit-conductance exchange at a specified marked configuration
forest. Its boundary includes every physical lattice bond between the two
parts. All choices have the same public data and the same configuration
mass. The input here is the finite named list and its two components. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
variable {d n : ℕ} [NeZero d]

/-- An edge of a finite named colony genealogy, with the actual sites and its two distinct local incidence keys. -/
structure ListedBond (d n : ℕ) where
  left : Fin n
  right : Fin n
  sites : Site d × Site d
  leftKey : ℕ
  rightKey : ℕ

/-- Reverse the listing of an edge, interchanging both physical and labelled ends. -/
def ListedBond.flip (u : ListedBond d n) : ListedBond d n :=
  ⟨u.right,u.left,u.sites.swap,u.rightKey,u.leftKey⟩

/-- Named oriented fixed-bond record with separate mark bits at the two ends. -/
def ListedBond.record (u : ListedBond d n) (names : Fin n → Name) (J : Fin n → Finset ℕ) :=
  (names u.left,names u.right,u.sites.1,u.sites.2,decide (u.leftKey∈J u.left),decide (u.rightKey∈J u.right))

/-- Actual public observation of a finite named edge list, including marks at the formal root but hiding all unmarked connections. -/
def listObservation (T : Fin n → Table d) (names : Fin n → Name) (J : Fin n → Finset ℕ)
    (root : Fin n) (rootKey : ℕ) (E : Set (ListedBond d n)) : MarkedObservation d where
  dimers := Set.range fun i ↦ (names i,(T i).1)
  rootName := names root
  rootMarked := decide (rootKey∈J root)
  fixed := {t | ∃ e∈E, (e.leftKey∈J e.left ∨ e.rightKey∈J e.right) ∧ (e.record names J=t ∨ e.flip.record names J=t)}

/-- The edge row corresponding to a particular boundary bond and its two new incidence labels. -/
def joinRow {T : Fin n → Table d} {A : Finset (Fin n)} (q : BoundaryJoin T A) : ListedBond d n :=
  ⟨q.1.val,q.2.1.val,q.2.2.val,newLabel (T q.1.val),newLabel (T q.2.1.val)⟩

/-- Reattaching with two fresh unmarked ends preserves the complete public finite observation, for every possible joining bond. -/
theorem free_join_observation (T : Fin n → Table d) (hT : ∀ i, base (T i).1=(T i).1)
    (names : Fin n → Name) (J : Fin n → Finset ℕ) (hJ : ∀ i, J i⊆(T i).2.1) (root : Fin n) (rootKey : ℕ)
    (E : Set (ListedBond d n)) {A : Finset (Fin n)} (q : BoundaryJoin T A) :
    listObservation (rejoinedTable T hT q) names J root rootKey (insert (joinRow q) E) =
      listObservation T names J root rootKey E := by
  have hb (i : Fin n) : (rejoinedTable T hT q i).1=(T i).1 := by
    by_cases hl : i=q.1.val
    · subst i; simp [rejoinedTable,addPort]
    · by_cases hr : i=q.2.1.val
      · subst i; simp [rejoinedTable,hl,addPort]
      · simp [rejoinedTable,hl,hr]
  have hn (i : Fin n) : newLabel (T i)∉J i := fun h ↦ newLabel_notMem _ (hJ _ h)
  change MarkedObservation.mk _ _ _ _ = MarkedObservation.mk _ _ _ _
  rw [MarkedObservation.mk.injEq]
  refine ⟨by simp only [hb],rfl,rfl,Set.ext fun t ↦ ?_⟩
  constructor
  · rintro ⟨e,he,hm,hr⟩
    rcases he with rfl | he
    · rcases hm with h | h <;> exact (hn _ h).elim
    · exact ⟨e,he,hm,hr⟩
  · rintro ⟨e,he,hm,hr⟩; exact ⟨e,.inr he,hm,hr⟩

/-- For distinct names the physical candidate edges of the finite public observation are exactly the dimer boundary bonds. -/
theorem listObservation_hasBond (T : Fin n → Table d) (names : Fin n → Name) (hi : Function.Injective names)
    (J : Fin n → Finset ℕ) (root : Fin n) (rootKey : ℕ) (E : Set (ListedBond d n)) (l r : Fin n) (xy : Site d × Site d) :
    (listObservation T names J root rootKey E).hasBond (names l) (names r) xy ↔ xy∈bonds (T l).1 (T r).1 := by
  constructor
  · rintro ⟨a,b,⟨i,hi'⟩,⟨j,hj'⟩,h⟩
    obtain ⟨hh,rfl⟩ := Prod.mk.inj hi'
    obtain ⟨hk,rfl⟩ := Prod.mk.inj hj'
    simpa only [hi hh,hi hk] using h
  · intro h; exact ⟨_,_,⟨l,rfl⟩,⟨r,rfl⟩,h⟩

/-- Replacement of the selected edge by its uniform boundary average preserves the summed weights for every test of the full finite public records and selected physical edge. -/
theorem finite_inventory_exchange (p : CriticalOffspring) (hd : 2≤d) (T : Fin n → Table d)
    (hT : ∀ i, base (T i).1=(T i).1) (names : Fin n → Name) (J : Fin n → Finset ℕ) (hJ : ∀ i, J i⊆(T i).2.1)
    (root : Fin n) (rootKey : ℕ) (E : Set (ListedBond d n)) (A : Finset (Fin n))
    (Φ : MarkedObservation d → Set Name → ListedBond d n → ℝ≥0∞) :
    let D := fun q : BoundaryJoin T A ↦ listObservation (rejoinedTable T hT q) names J root rootKey (insert (joinRow q) E)
    let side := names '' (A : Set (Fin n))
    (∑ q : BoundaryJoin T A, rejoinedMass p hd T hT J q * Φ (D q) side (joinRow q)) =
      ∑ q : BoundaryJoin T A, rejoinedMass p hd T hT J q * ((Fintype.card (BoundaryJoin T A) : ℝ≥0∞)⁻¹ *
        ∑ e : BoundaryJoin T A, Φ (D q) side (joinRow e)) := by
  dsimp only
  simp_rw [free_join_observation T hT names J hJ root rootKey E,rejoinedMass_eq p hd T hT J hJ]
  rcases isEmpty_or_nonempty (BoundaryJoin T A) with h | h
  · let _ := h; simp
  · let _ := h
    let N : ℝ≥0∞ := Fintype.card (BoundaryJoin T A)
    have hN : N≠0 := by dsimp [N]; exact_mod_cast (Fintype.card_ne_zero (α := BoundaryJoin T A))
    have hfin : N≠⊤ := ENNReal.natCast_ne_top _
    rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change _=N*(_*(N⁻¹*_))
    rw [mul_left_comm N,← mul_assoc N,ENNReal.mul_inv_cancel hN hfin,one_mul]

end BRW.Simplified.Dimer
