module

public import BRW.MergedInducedNetwork
public import BRW.CubeSum

@[expose] public section

/-! The induced network on a lattice box uses every nearest-neighbour
bond once, oriented in the positive direction. -/

noncomputable section
open Finset LatticeProb
open scoped Classical
namespace BRW.Merged.UST
variable {d : ℕ}

abbrev Label (d : ℕ) := Site d × Fin d

def lattice (d : ℕ) : Network (Site d) (Label d) where
  ends e := (e.1,e.1 + unit e.2)
  inc x := (univ.image fun i ↦ (x,i)) ∪ (univ.image fun i ↦ (x - unit i,i))
  mem_inc := by
    rintro x ⟨y,i⟩
    simp [eq_sub_iff_add_eq,eq_comm]
  c _ := 1
  pos _ := one_pos

theorem next {l u x : Site d} (hx : x ∈ Icc l u) (hne : x ≠ u) :
    ∃ i : Fin d, x + unit i ∈ Icc l u ∧ x < x + unit i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ u i := by
    by_contra! h
    exact hne (funext h)
  have hle : x ≤ x + unit i := by
    intro j
    by_cases h : j = i
    · subst j
      simp [unit]
    · simp [unit,Pi.single_eq_of_ne h]
  refine ⟨i,mem_Icc.mpr ⟨hl.trans hle,?_⟩,hle.lt_of_ne ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simp only [Pi.add_apply,unit,Pi.single_eq_same]
      have hxi : x i ≤ u i := hu i
      omega
    · simpa [unit,Pi.single_eq_of_ne h] using hu j
  · intro he
    simpa [unit] using congrFun he i

theorem rectangle_connected (l u : Site d) :
    ((lattice d).induced (Icc l u)).Connected := by
  intro a b
  let A := Icc l u
  let t : A := ⟨u,mem_Icc.mpr ⟨(mem_Icc.mp a.property).1.trans
    (mem_Icc.mp a.property).2,le_rfl⟩⟩
  let R := ((lattice d).induced A).Adj
  have h (x : A) : Relation.ReflTransGen R x t ∧ Relation.ReflTransGen R t x := by
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      by_cases hx : x.val = u
      · rw [show x = t from Subtype.ext hx]
        exact ⟨.refl,.refl⟩
      obtain ⟨i,hi,hgt⟩ := next x.property hx
      let y : A := ⟨x.val + unit i,hi⟩
      obtain ⟨h₁,h₂⟩ := ih y (show x.val < y.val from hgt)
      have hf : R x y := ((lattice d).induced_adj A x y).mpr
        (((lattice d).adj_iff ..).mpr ⟨(x.val,i),Or.inl rfl⟩)
      have hb : R y x := ((lattice d).induced_adj A y x).mpr
        (((lattice d).adj_iff ..).mpr ⟨(x.val,i),Or.inr rfl⟩)
      exact ⟨h₁.head hf,h₂.tail hb⟩
  exact (h a).1.trans (h b).2

theorem cube_connected (z : Site d) (r : ℝ) :
    ((lattice d).induced (latticeCube z r)).Connected :=
  rectangle_connected _ _

end BRW.Merged.UST
