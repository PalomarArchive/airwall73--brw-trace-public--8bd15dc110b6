module

public import BRW.MergedExteriorDefect
public import BRW.MergedExteriorInner
public import BRW.MergedExteriorCorrection

@[expose] public section

/-! Choose one correction coefficient large enough to control the
branching error everywhere outside twice the inner cube, and small
enough to preserve the lower test on the annulus. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

theorem coefficient (hd : 5 ≤ d) (p : CriticalOffspring) :
    ∃ K c : ℝ, 2 ≤ K ∧ 0 < c ∧ ∀ r R : ℝ, 1 ≤ r → K*r ≤ R →
    ∀ Q : Finset (Site d), Q ⊆ latticeCube 0 r →
    ∀ z : Site d, 6*R ≤ dist z 0 →
    ∃ b : ℝ, 0 ≤ b ∧
      (∀ x : Site d, 2*r < dist x 0 → |charge Q p x| ≤ b/2*g x 0*hit Q p x) ∧
      (∀ x ∈ band d R, b*correction z x ≤ g z x/4 ∧
        c*g z 0/R^2 ≤ b/2*g x 0*g z x) := by
  obtain ⟨M,hM,hcorr⟩ := scaled_correction (d := d) hd
  obtain ⟨A,hA,he⟩ := abs_defect (d := d) hd p
  obtain ⟨l,_,hl,_,hgreen⟩ := uniform_ratio (d := d) hd
  obtain ⟨L,_,hL,_,hzero⟩ := radial (d := d) hd
  let δ := 1/(4*M)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hk⟩ := scale (A := A) (by positivity : 0 < δ/2) (show 1 ≤ d-4 by omega)
  refine ⟨K,δ/2*L*l,hK,by positivity,fun r R hr hR Q hQ z hz ↦ ?_⟩
  have h₁ : 2*r ≤ R := (mul_le_mul_of_nonneg_right hK (by linarith)).trans hR
  have h₂ : 1 ≤ R := by linarith
  have h₃ := zero_lt_one.trans_le h₂
  let b := δ * R^(d-4)
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨b,hb,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · apply (he r hr Q hQ x hx).trans
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (g_nonneg _ _)) (hit_nonneg Q p x)
    exact (hk r R hr hR).trans_eq (by unfold b; ring)
  obtain ⟨hx₁,hx₂⟩ := (mem_band h₃.le x).mp hx
  constructor
  · unfold b
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hcorr R h₂ z x hx₁ (by linarith)) hδ.le).trans_eq ?_
    unfold δ
    field_simp
  · have hg := g_pos hd z 0
    have h₀ := (hzero R h₂ x).1 hx₂
    have hx := (hgreen R h₂ z x hz hx₂).1
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ b/2)) hx
      (by positivity) (mul_nonneg (by positivity) (g_nonneg _ _)))
    rw [show d-2 = d-4+2 by omega,pow_add]
    unfold b
    exact le_of_eq (by field_simp)

end BRW.Merged.Capacity.Exterior
