module

public import BRW.Model

@[expose] public section

/-! Dimensions in Sections 3–4. The enumeration, observation and rooting
constructions carry a common ambient dimension. The previous five-dimensional
applications have an explicit default. In the general proofs a local instance
supplies the dimension, including in types with no site argument. -/

noncomputable section
open LatticeProb
open scoped ENNReal

namespace BRW

class StarDimension where
  n : ℕ
  ge : 5 ≤ n

abbrev starDim [c : StarDimension] := c.n

abbrev fiveStarDimension : StarDimension := ⟨5,le_rfl⟩
attribute [instance low] fiveStarDimension

variable [c : StarDimension]

instance starDim_neZero : NeZero starDim :=
  ⟨fun h ↦ (show 0 < starDim from lt_of_lt_of_le (by decide : 0 < 5) c.ge).ne' h⟩

theorem starDim_gt : 4 < starDim := c.ge

theorem starDegree_ne_zero : (2 * (starDim : ℝ≥0∞)) ≠ 0 :=
  mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne _))

theorem starDegree_ne_top : (2 * (starDim : ℝ≥0∞)) ≠ ⊤ :=
  ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)

theorem star_dir_unique : Function.Injective (@dirVec starDim) := by
  rintro ⟨i,b⟩ ⟨j,e⟩ h
  have he := congrFun h i
  by_cases hij : i = j
  · subst j
    cases b <;> cases e <;> first | rfl | simp [dirVec] at he
  · exact False.elim (by cases b <;> cases e <;> simp [dirVec,hij] at he)

end BRW
