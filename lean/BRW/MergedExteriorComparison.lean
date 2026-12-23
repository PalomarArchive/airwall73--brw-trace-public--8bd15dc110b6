module

public import BRW.MergedExteriorUpper
public import BRW.MergedExteriorLower

@[expose] public section

/-! Uniform two-sided bounds for every finite target contained in a
given ball. The constants and distance multiplier are chosen before the
radius and the set. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
open Filter
variable {d : ℕ} [NeZero d]

theorem compare (hd : 5 ≤ d) (p : CriticalOffspring) :
    ∃ L c C : ℝ, 1 ≤ L ∧ 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ Q : Finset (Site d), Q ⊆ latticeCube 0 r → ∀ z : Site d, L*r ≤ dist z 0 →
      c * branchingCapacity Q p * g z 0 ≤ hit Q p z ∧
      hit Q p z ≤ C * branchingCapacity Q p * g z 0 := by
  obtain ⟨K,c,hK,hc,hl⟩ := lower (d := d) hd p
  obtain ⟨C,hC,hu⟩ := upper (d := d) hd
  refine ⟨6*K,c/C,C/c,by linarith,by positivity,by positivity,fun r hr Q hQ ↦ ?_⟩
  let R := K*r
  let m := volume Q p R / R^2
  have hr' := zero_lt_one.trans_le hr
  have hs : 2*r ≤ R := mul_le_mul_of_nonneg_right hK hr'.le
  have h₂ : 2 ≤ R := by linarith
  have hsub : Q ⊆ latticeCube 0 R := by
    intro x hx
    exact (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ R)).mpr
      (((mem_latticeCube_iff_dist_le _ _ hr'.le).mp (hQ hx)).trans (by linarith))
  have h (z : Site d) (hz : 6*R ≤ dist z 0) :
      c*m ≤ hit Q p z / g z 0 ∧ hit Q p z / g z 0 ≤ C*m := by
    rw [le_div_iff₀ (g_pos hd z 0),div_le_iff₀ (g_pos hd z 0)]
    unfold m
    constructor
    · convert! hl r R hr le_rfl Q hQ z hz using 1
      ring
    · convert! hu R h₂ p Q hsub z hz using 1
      ring
  have hc' : c*m ≤ branchingCapacity Q p :=
    ge_of_tendsto (capacity_limit Q p hd) ((beyond (6*R)).mono fun z hz ↦ (h z hz.le).1)
  have hc'' : branchingCapacity Q p ≤ C*m :=
    le_of_tendsto (capacity_limit Q p hd) ((beyond (6*R)).mono fun z hz ↦ (h z hz.le).2)
  intro z hz
  rw [mul_assoc] at hz
  rw [← le_div_iff₀ (g_pos hd z 0),← div_le_iff₀ (g_pos hd z 0)]
  refine ⟨le_trans ?_ (h z hz).1,(h z hz).2.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left hc'' (by positivity : 0 ≤ c/C)).trans_eq (by field_simp)
  · exact le_trans (le_of_eq (by field_simp))
      (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ C/c))

end BRW.Merged.Capacity.Exterior
