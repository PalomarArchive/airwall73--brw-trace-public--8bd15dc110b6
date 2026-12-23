module

public import BRW.MergedExteriorCorrection

@[expose] public section

/-! The correction solves the inhomogeneous walk equation.
The summation in the source variable is absolutely convergent. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

private theorem mean_sum (hd : 5 ≤ d) (z x : Site d) :
    HasSum (fun u ↦ P (fun y ↦ g y u) x * g u z * g 0 u) (P (correction z) x) := by
  have h := hasSum_sum (s := univ) (fun i : Fin d ↦ fun _ ↦
    (kernel_sum hd z (x+unit i)).add (kernel_sum hd z (x-unit i)))
  refine (h.div_const (2*(d:ℝ))).congr_fun fun u ↦ ?_
  simp only [P,kernel,add_mul,← mul_div_right_comm,sum_add_distrib,← sum_mul]

theorem equation (hd : 5 ≤ d) (z x : Site d) :
    correction z x - P (correction z) x = g z x * g x 0 := by
  refine ((kernel_sum hd z x).sub (mean_sum hd z x)).unique ?_
  have h : HasSum (fun u ↦ if u = x then g z x * g x 0 else 0) (g z x * g x 0) :=
    hasSum_ite_eq _ _
  refine h.congr_fun fun u ↦ ?_
  rw [kernel,← sub_mul,← sub_mul,P_green hd]
  by_cases he : u = x
  · subst u; simp [g_symm z x,g_symm x 0]
  · simp [he,Ne.symm he]

end BRW.Merged.Capacity.Exterior
