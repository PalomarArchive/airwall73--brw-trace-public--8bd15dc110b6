module

public import BRW.MergedExteriorMean

@[expose] public section

/-! The potential of the product of two Green kernels. The three-point
estimate reduces summability to two convergent convolutions. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

def kernel (z x u : Site d) := g x u * g u z * g 0 u
def correction (z x : Site d) := ∑' u, kernel z x u

theorem kernel_nonneg (z x u : Site d) : 0 ≤ kernel z x u :=
  mul_nonneg (mul_nonneg (g_nonneg ..) (g_nonneg ..)) (g_nonneg ..)

theorem correction_nonneg (z x : Site d) : 0 ≤ correction z x :=
  tsum_nonneg (kernel_nonneg z x)

private theorem majorant (hd : 5 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ z x : Site d,
      Summable (kernel z x) ∧
      correction z x ≤ A * g z x *
        (1/(1+dist x 0)^(d-4) + 1/(1+dist z 0)^(d-4)) := by
  obtain ⟨C,hC,h⟩ := three (d := d) hd
  obtain ⟨K,hK,hk⟩ := g_convolution (d := d) hd
  refine ⟨C*K,by positivity,fun z x ↦ ?_⟩
  let f (v u : Site d) := g v u * g 0 u
  have hu (u : Site d) : kernel z x u ≤ C*g z x*(f x u+f z u) := by
    unfold kernel f
    rw [← add_mul,← mul_assoc (C*g z x),g_symm z x]
    exact mul_le_mul_of_nonneg_right (h x z u) (g_nonneg _ _)
  have hs := ((hk x 0).1.add (hk z 0).1).mul_left (C*g z x)
  have hw := Summable.of_nonneg_of_le (kernel_nonneg z x) hu hs
  have hz := g_nonneg z x
  refine ⟨hw,(hw.tsum_le_tsum hu hs).trans ?_⟩
  simp only [f,tsum_mul_left,Summable.tsum_add (hk x 0).1 (hk z 0).1]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hk x 0).2 (hk z 0).2)
    (by positivity : 0 ≤ C*g z x)).trans_eq ?_
  ring

theorem kernel_sum (hd : 5 ≤ d) (z x : Site d) :
    HasSum (kernel z x) (correction z x) := by
  obtain ⟨_,_,h⟩ := majorant (d := d) hd
  exact (h z x).1.hasSum

theorem scaled_correction (hd : 5 ≤ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 1 ≤ R → ∀ z x : Site d,
      R/2 ≤ dist x 0 → R/2 ≤ dist z 0 →
      R^(d-4) * correction z x ≤ M * g z x := by
  obtain ⟨A,hA,h⟩ := majorant (d := d) hd
  refine ⟨A*(2^(d-4)+2^(d-4)),by positivity,fun R hR z x hx hz ↦ ?_⟩
  have hp := zero_lt_one.trans_le hR
  have hv := g_nonneg z x
  have ha (y : Site d) (hy : R/2 ≤ dist y 0) :
      R^(d-4)*(1/(1+dist y 0)^(d-4)) ≤ (2:ℝ)^(d-4) := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← mul_pow]
    exact pow_le_pow_left₀ hp.le (by linarith) _
  refine (mul_le_mul_of_nonneg_left (h z x).2 (by positivity : 0 ≤ R^(d-4))).trans ?_
  have he := mul_le_mul_of_nonneg_left (add_le_add (ha x hx) (ha z hz))
    (by positivity : 0 ≤ A*g z x)
  linarith only [he]

end BRW.Merged.Capacity.Exterior
