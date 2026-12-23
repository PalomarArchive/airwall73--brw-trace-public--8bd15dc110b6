module

public import BRW.SimplifiedShellSum
public import BRW.ProofEmptyBondOccupation
import all BRW.ProofEmptyBondOccupation
import all BRW.OrdinaryPoint

@[expose] public section

/-! The Green-function and multiplicity estimates for the large-displacement
part of the shell calculation, before the factor from the shift kernel. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified
open BRW.Five (green5 greenPotential)
open private green5_nonneg potential_uniform_upper from BRW.ProofEmptyBondOccupation
open private green_real from BRW.OrdinaryPoint

/-- Uniform Green mass of a translated five-dimensional cube for the spatial spine. -/
theorem cube_spine_green_bound : ∃ C : ℝ, 0 < C ∧ ∀ (z x : Site 5) (r : ℝ), 1 ≤ r →
    ∑ w ∈ latticeCube z r, srwGreen x w ≤ ENNReal.ofReal (C*r^2) := by
  obtain ⟨C,hC,h⟩ := potential_uniform_upper
  refine ⟨C,hC,fun z x r hr ↦ ?_⟩
  have he (w : Site 5) : srwGreen x w = ENNReal.ofReal (green5 x w) := green_real (by decide) x w
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ green5_nonneg x w)]
  exact ENNReal.ofReal_le_ofReal (by simpa [greenPotential] using h z x r hr)

/-- Counting possible cube centres bounds the number of times each visit is counted
when summing over a shell. The right-hand cube contains all such visits. -/
theorem sum_shell_cube_visits (R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (g : Site 5 → ℝ≥0∞) :
    (∑ z ∈ shellSites R, ∑ x ∈ latticeCube z r, g x) ≤
      ENNReal.ofReal ((2*r+1)^5) * ∑ x ∈ latticeCube 0 (2*R+r), g x := by
  let Q := latticeCube (0 : Site 5) (2*R+r)
  let S := shellSites R
  have hsub {z} (hz : z ∈ S) : latticeCube z r ⊆ Q := by
    intro x hx
    apply (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
    exact (dist_triangle (0 : Site 5) z x).trans (add_le_add
      ((mem_latticeCube_iff_dist_le _ _ (by positivity)).mp (mem_filter.mp hz).1)
      ((mem_latticeCube_iff_dist_le _ _ hr).mp hx))
  have hcnt (x : Site 5) : (S.filter (fun z ↦ x ∈ latticeCube z r)).card ≤ (latticeCube x r).card := by
    apply card_le_card
    intro z hz
    apply (mem_latticeCube_iff_dist_le _ _ hr).mpr
    rw [dist_comm]; exact (mem_latticeCube_iff_dist_le _ _ hr).mp (mem_filter.mp hz).2
  calc
    _ = ∑ z ∈ S, ∑ x ∈ Q, if x ∈ latticeCube z r then g x else 0 := by
      apply sum_congr rfl
      intro z hz
      rw [← sum_filter]
      congr 1
      ext x
      exact ⟨fun hx ↦ mem_filter.mpr ⟨hsub hz hx,hx⟩, fun hx ↦ (mem_filter.mp hx).2⟩
    _ = ∑ x ∈ Q, ∑ z ∈ S, if x ∈ latticeCube z r then g x else 0 := sum_comm
    _ ≤ ∑ x ∈ Q, ENNReal.ofReal ((2*r+1)^5) * g x := by
      apply sum_le_sum; intro x _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_left
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr (hcnt x)).trans (card_latticeCube_le x hr))
    _ = _ := (mul_sum _ _ _).symm

/-- The sum of the actual second moments of the Q(15m,z) spine visits over the
shell is O(m⁷ R²), uniformly for 1 ≤ m ≤ 2R. -/
theorem shell_visits_square_bound : ∃ C : ℝ, 0 < C ∧ ∀ (p : CriticalOffspring) (R m : ℝ),
    1 ≤ R → 1 ≤ m → m ≤ 2*R →
    (∑ z ∈ shellSites R, ∫⁻ ω, spineBoxVisits (latticeCube z (15*m)) ω ^ 2 ∂spatialLaw p 5) ≤
      ENNReal.ofReal (C * m^7 * R^2) := by
  obtain ⟨B,hB,hgreen⟩ := cube_spine_green_bound
  refine ⟨2*(B*15^2)*31^5*(B*32^2), by positivity, ?_⟩
  intro p R m hR hm hmr
  let r := 15*m
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hbig : 1 ≤ 2*R+r := by linarith
  have h1 (z : Site 5) : (∫⁻ ω, spineBoxVisits (latticeCube z r) ω ^ 2 ∂spatialLaw p 5) ≤
      (2 * ENNReal.ofReal (B*r^2)) * ∑ x ∈ latticeCube z r, srwGreen 0 x := by
    apply (spineBoxVisits_square_mean p _).trans
    rw [mul_assoc]
    apply mul_le_mul_right
    rw [mul_sum]
    apply sum_le_sum; intro x _
    rw [← mul_sum,mul_comm (ENNReal.ofReal _)]
    exact mul_le_mul_right (hgreen z x r hr) _
  calc
    _ ≤ ∑ z ∈ shellSites R, (2 * ENNReal.ofReal (B*r^2)) * ∑ x ∈ latticeCube z r, srwGreen 0 x :=
      sum_le_sum fun z _ ↦ h1 z
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (2*ENNReal.ofReal (B*r^2)) * (ENNReal.ofReal ((2*r+1)^5) * ENNReal.ofReal (B*(2*R+r)^2)) := by
      apply mul_le_mul_right
      exact (sum_shell_cube_visits R r (by linarith) (by linarith) _).trans (mul_le_mul_right (hgreen 0 0 _ hbig) _)
    _ ≤ _ := by
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h₂ : (2*r+1)^5 ≤ (31*m)^5 := pow_le_pow_left₀ (by positivity) (by dsimp [r]; linarith) _
      have h₃ : (2*R+r)^2 ≤ (32*R)^2 := pow_le_pow_left₀ (by positivity) (by dsimp [r]; linarith) _
      calc
        _ ≤ (2*(B*r^2))*((31*m)^5*(B*(32*R)^2)) := by gcongr
        _ = _ := by dsimp [r]; ring

end BRW.Simplified
