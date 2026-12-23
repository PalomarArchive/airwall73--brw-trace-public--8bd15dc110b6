module

public import BRW.MergedExteriorGreen
public import BRW.MergedExteriorBand

@[expose] public section

/-! A multiple of the Green kernel at the origin removes the inner
cube while costing at most one quarter of the pole kernel on the annulus. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

theorem scale {A B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ r R : ℝ, 1 ≤ r → K*r ≤ R → A*r^k ≤ B*R^k := by
  let K := max 2 (A/B)
  have hh : 2 ≤ K := le_max_left ..
  have hp : 1 ≤ K := by linarith
  refine ⟨K,hh,fun r R hr hR ↦ ?_⟩
  have hA : A ≤ B*K := by
    rw [mul_comm B]
    exact (div_le_iff₀ hB).mp (le_max_right ..)
  have hr' := zero_lt_one.trans_le hr
  have hb := pow_le_pow_right₀ hp hk
  rw [pow_one] at hb
  exact (mul_le_mul_of_nonneg_right (hA.trans (mul_le_mul_of_nonneg_left hb hB.le))
    (by positivity : 0 ≤ r^k)).trans (by
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by linarith) hr'.le) hR _) hB.le)

theorem suppress (hd : 5 ≤ d) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ r R : ℝ, 1 ≤ r → K*r ≤ R → ∀ z : Site d, 6*R ≤ dist z 0 →
      ∃ a : ℝ, 0 ≤ a ∧
        (∀ x : Site d, dist x 0 ≤ 2*r → g z x ≤ a*g x 0) ∧
        (∀ x ∈ band d R, a*g x 0 ≤ g z x/4) := by
  obtain ⟨b,B,hb,hB,hratio⟩ := uniform_ratio (d := d) hd
  obtain ⟨c,C,hc,hC,hrad⟩ := radial (d := d) hd
  obtain ⟨K,hK,hs⟩ := scale (A := B/c*C) (by positivity : 0 < b/4) (show 1 ≤ d-2 by omega)
  refine ⟨K,hK,fun r R hr hR z hz ↦ ?_⟩
  have h₁ : 2*r ≤ R := (mul_le_mul_of_nonneg_right hK (by linarith)).trans hR
  have h₂ : 1 ≤ R := by linarith
  have h₃ := zero_lt_one.trans_le h₂
  have hr' := zero_lt_one.trans_le hr
  have hg := g_pos hd z 0
  let a := B/c*r^(d-2)*g z 0
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨a,ha,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · refine (hratio R h₂ z x hz (by linarith)).2.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hrad r hr x).1 (by linarith)) ha)
    unfold a
    exact le_of_eq (by field_simp)
  · obtain ⟨hl,hu⟩ := (mem_band h₃.le x).mp hx
    refine (mul_le_mul_of_nonneg_left ((hrad R h₂ x).2 hl) ha).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (hratio R h₂ z x hz hu).1 (by norm_num))
    have he := (div_le_iff₀ (show 0 < R^(d-2) by positivity)).mpr (hs r R hr hR)
    unfold a
    convert! mul_le_mul_of_nonneg_right he hg.le using 1 <;> ring

end BRW.Merged.Capacity.Exterior
