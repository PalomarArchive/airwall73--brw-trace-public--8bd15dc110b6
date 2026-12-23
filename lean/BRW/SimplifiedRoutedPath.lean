module

public import BRW.SimplifiedDisplacement
public import BRW.ProofShellEstimate
public import BRW.ProofOutsideEstimate
import all BRW.ProofTelescopeEstimate
import all BRW.ProofShellEstimate
import all BRW.SimplifiedDisplacement
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! Support and local finiteness of the routes in §5.3 on the actual simple trace. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five
open BRW.Five (observedBond)
open private observedBond_iff from BRW.ProofTelescopeEstimate
open private projected_present bondEnds_forward bondEnds_dist_le_one from BRW.ProofShellEstimate
open BRW.Simplified (coordLaw)
open private height_le_cap from BRW.SimplifiedDisplacement
open BRW.Cut (ExteriorGeometry candidatesAt)
open private exteriorGeometry_observed candidatesAt_finite from BRW.ProofOutsideEstimate

/-- Coordinates of a bond traversed by the ordered route are between the
corresponding endpoint coordinates. -/
theorem routedCrossing_between {u v z : Site 5} {i : Fin 5} (h : routedCrossing u v z i ≠ 0)
    (j : Fin 5) : u j ≤ z j ∧ z j ≤ v j ∨ v j ≤ z j ∧ z j ≤ u j := by
  unfold routedCrossing at h
  split at h
  next hg =>
    rcases lt_trichotomy j i with hj | rfl | hj
    · rw [hg.1 j hj]; rcases le_total (u j) (v j) with hu | hu <;> simp [*]
    · split at h
      next hz => exact Or.inl ⟨hz.1,hz.2.le⟩
      next => split at h
              next hz => exact Or.inr ⟨hz.1,hz.2.le⟩
              next => exact (h rfl).elim
    · rw [hg.2 j hj]; rcases le_total (u j) (v j) with hu | hu <;> simp [*]
  next => exact (h rfl).elim

/-- The entire coordinate-ordered route stays in any closed sup-norm ball
containing its two endpoints. -/
theorem routedCrossing_dist {u v z x : Site 5} {i : Fin 5} (h : routedCrossing u v z i ≠ 0)
    {a : ℝ} (hu : dist x u ≤ a) (hv : dist x v ≤ a) : dist x z ≤ a := by
  apply (dist_pi_le_iff (dist_nonneg.trans hu)).mpr
  intro j
  have h₁ := (dist_le_pi_dist x u j).trans hu
  have h₂ := (dist_le_pi_dist x v j).trans hv
  simp only [Int.dist_eq', Int.cast_abs, Int.cast_sub, abs_le] at h₁ h₂ ⊢
  rcases routedCrossing_between h j with ⟨hl,hr⟩ | ⟨hl,hr⟩
  all_goals
    have h₃ := Int.cast_le (R := ℝ) |>.mpr hl
    have h₄ := Int.cast_le (R := ℝ) |>.mpr hr
    constructor <;> linarith

/-- All used bonds start within 1+(h(x)+1)/4 of the initial unshifted site. -/
theorem routedCrossing_near (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ i, Z i ∈ Set.Ico 0 1)
    {x y z : Site 5} {i : Fin 5} (hxy : dist x y ≤ 1)
    (h : routedCrossing (shiftedSite D Z x) (shiftedSite D Z y) z i ≠ 0) :
    dist x z ≤ 1 + ((shiftHeight D x : ℝ)+1)/4 := by
  have hx := dist_shiftedSite_le D hZ x
  have hy := dist_shiftedSite_le D hZ y
  rw [dist_comm] at hx hy
  have hh : (shiftHeight D y : ℝ) ≤ (shiftHeight D x : ℝ)+1 := by
    exact_mod_cast height_le_add_one D (x := y) (y := x) (by rwa [dist_comm])
  exact routedCrossing_dist h (by linarith) (by linarith [dist_triangle x y (shiftedSite D Z y)])

/-- At height at most four the half-open range of each coordinate gives zero offset. -/
theorem shiftedSite_of_height_le_four (D : Observations 5) {Z : Fin 5 → ℝ}
    (hZ : ∀ i, Z i ∈ Set.Ico 0 1) (x : Site 5) (hx : shiftHeight D x ≤ 4) :
    shiftedSite D Z x = x := by
  ext i
  have h₁ : (shiftHeight D x : ℝ) ≤ 4 := by exact_mod_cast hx
  have hz := hZ i
  have hl : 0 ≤ (shiftHeight D x : ℝ)*Z i/4 := by have := hz.1; positivity
  have hu : (shiftHeight D x : ℝ)*Z i/4 < 1 := by
    linarith [mul_le_mul_of_nonneg_right h₁ hz.1, hz.2]
  simp [shiftedSite, Int.floor_eq_zero_iff.mpr ⟨hl,hu⟩]

/-- The ordered route along an unshifted positive lattice step uses just that bond. -/
theorem routedCrossing_single_step {x z : Site 5} {i j : Fin 5}
    (h : routedCrossing x (x+unit j) z i ≠ 0) : z = x ∧ i = j := by
  unfold routedCrossing at h
  split at h
  next hg =>
    have hij : i = j := by
      by_contra hn
      simp [unit, Pi.single_eq_of_ne hn, show ¬ (x i ≤ z i ∧ z i < x i) by omega] at h
    subst j
    refine ⟨?_, rfl⟩
    ext k
    rcases lt_trichotomy k i with hk | rfl | hk
    · simpa [unit, Pi.single_eq_of_ne hk.ne] using hg.1 k hk
    · simp only [Pi.add_apply, unit, Pi.single_eq_same] at h
      split at h
      next hh => omega
      next => split at h
              next hh => omega
              next => exact (h rfl).elim
    · exact hg.2 k hk
  next => exact (h rfl).elim

/-- Every output bond used in replacing a trace bond belongs to the same
simple spatial trace, for every draw and every admissible shared vector. -/
theorem routedCrossing_present (ω : SpatialSample 5) (u : Draw ω) {Z : Fin 5 → ℝ}
    (hZ : ∀ i, Z i ∈ Set.Ico 0 1) {b : Bond} {z : Site 5} {i : Fin 5}
    (hb : presentBond 0 ω (bondEnds b).1 (bondEnds b).2)
    (h : routedCrossing (shiftedSite (observed ω u) Z (bondEnds b).1)
      (shiftedSite (observed ω u) Z (bondEnds b).2) z i ≠ 0) : presentBond 0 ω z (z+unit i) := by
  let D := observed ω u
  let x := (bondEnds b).1
  let y := (bondEnds b).2
  have hadj : (lattice 5).Adj x y := hb.1
  have hxy := bondEnds_dist_le_one hadj
  by_cases hh : 2 ≤ shiftHeight D x
  · have hh' : (2:ℝ) ≤ shiftHeight D x := by exact_mod_cast hh
    exact (observedBond_iff ω u _ _).mp (present_inside_height D
      ((routedCrossing_near D hZ hxy h).trans_lt (by linarith) : dist x z < shiftHeight D x)
      ⟨i, Or.inl rfl⟩)
  · have hy := height_le_add_one D (x := y) (y := x) (by rwa [dist_comm])
    change routedCrossing (shiftedSite D Z x) (shiftedSite D Z y) z i ≠ 0 at h
    rw [shiftedSite_of_height_le_four D hZ x (by omega), shiftedSite_of_height_le_four D hZ y (by omega)] at h
    obtain ⟨j, hj⟩ : ∃ j, y = x+unit j := bondEnds_forward hadj
    rw [hj] at h
    obtain ⟨rfl,rfl⟩ := routedCrossing_single_step h
    exact hj ▸ hb

/-- Only a deterministic bounded set of input bonds can reach a fixed output bond. -/
theorem routedCrossing_origin_bound (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ i, Z i ∈ Set.Ico 0 1)
    {x y z : Site 5} {i : Fin 5} (hxy : dist x y ≤ 1)
    (h : routedCrossing (shiftedSite D Z x) (shiftedSite D Z y) z i ≠ 0) :
    dist 0 x ≤ 2*(1+dist 0 z) := by
  by_cases hx : 1 ≤ dist x 0
  · have hcap : (shiftHeight D x : ℝ) ≤ (heightCap x : ℝ) := by exact_mod_cast height_le_cap D x
    have hh := hcap.trans ((Nat.floor_le (Real.rpow_nonneg dist_nonneg _)).trans
      (Real.rpow_le_self_of_one_le hx shiftPower.lt_one.le))
    linarith [routedCrossing_near D hZ hxy h, dist_triangle (0 : Site 5) z x, dist_comm z x, dist_comm x 0,
      dist_nonneg (x := (0 : Site 5)) (y := z)]
  · linarith [dist_comm x 0, dist_nonneg (x := (0 : Site 5)) (y := z)]

/-- The common random vector has all coordinates in the half-open unit interval almost surely. -/
theorem shiftLaw_mem_cube : ∀ᵐ Z ∂shiftLaw, ∀ i, Z i ∈ Set.Ico 0 1 := by
  have h : ∀ᵐ t ∂coordLaw, t ∈ Set.Ico 0 1 := ae_restrict_mem measurableSet_Ico
  exact ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin 5 ↦ coordLaw) i).quasiMeasurePreserving.ae h

/-- A nonzero mean signed crossing requires a crossing by at least one
admissible value of the common vector. -/
theorem exists_shift_of_mean_ne_zero (D : Observations 5) {b : Bond} {z : Site 5} {i : Fin 5}
    (h : meanRoutedCrossing D b z i ≠ 0) : ∃ Z, (∀ j, Z j ∈ Set.Ico 0 1) ∧
    routedCrossing (shiftedSite D Z (bondEnds b).1) (shiftedSite D Z (bondEnds b).2) z i ≠ 0 := by
  by_contra! hn
  apply h
  calc
    _ = ∫ _Z : Fin 5 → ℝ, (0:ℝ) ∂shiftLaw :=
      integral_congr_ae (shiftLaw_mem_cube.mono fun Z hZ ↦ hn Z hZ)
    _ = 0 := by simp

/-- For almost every original tree, every randomization and every output bond,
only finitely many candidate edges can use that bond, even when the vector
is allowed to vary separately in this support test. -/
theorem routedCandidates_finite (p : CriticalOffspring) : ∀ᵐ ω ∂spatialLaw p 5,
    ∀ (u : Draw ω) (z : Site 5) (i : Fin 5),
      {e : Candidate (observed ω u) | ∃ Z, (∀ j, Z j ∈ Set.Ico 0 1) ∧
        routedCrossing (shiftedSite (observed ω u) Z (bondEnds (project e)).1)
          (shiftedSite (observed ω u) Z (bondEnds (project e)).2) z i ≠ 0}.Finite := by
  filter_upwards [finite_particles_at_all_sites p (by decide : 4 < 5) (0 : Site 5)] with ω hω
  intro u z i
  let D := observed ω u
  have hD := exteriorGeometry_observed ω u hω
  let B := 2*(1+dist (0 : Site 5) z)
  let S := latticeCube (0 : Site 5) (B+1)
  apply (S.finite_toSet.biUnion (fun x _ ↦ candidatesAt_finite hD x)).subset
  rintro e ⟨Z,hZ,he⟩
  let b := project e
  have ha := (projected_present ω u (show b ∈ Set.range (@project D) from ⟨e,rfl⟩)).1
  have hxy := bondEnds_dist_le_one ha
  have hx : dist 0 (bondEnds b).1 ≤ B := routedCrossing_origin_bound D hZ hxy he
  have hy : dist 0 (bondEnds b).2 ≤ B+1 := by linarith [dist_triangle (0 : Site 5) (bondEnds b).1 (bondEnds b).2]
  have hends : s((bondEnds b).1, (bondEnds b).2) = s(e.val.1.site, e.val.1.toward) := bondEnds_mk b
  have hsite : dist 0 e.val.1.site ≤ B+1 := by
    rcases Sym2.eq_iff.mp hends with ⟨h₁,_⟩ | ⟨_,h₂⟩
    · rw [← h₁]; linarith
    · rwa [← h₂]
  exact Set.mem_biUnion (x := e.val.1.site)
    ((mem_latticeCube_iff_dist_le _ _ (by dsimp [B]; positivity)).mpr hsite) (Or.inl rfl)

/-- The §5.3 series for each output bond is absolutely summable on the
actual tree, simultaneously for all candidate currents. -/
theorem displacedCurrent_summable (p : CriticalOffspring) : ∀ᵐ ω ∂spatialLaw p 5,
    ∀ (u : Draw ω) (J : Candidate (observed ω u) → ℝ) (z : Site 5) (i : Fin 5),
      Summable (fun e ↦ J e * meanRoutedCrossing (observed ω u) (project e) z i) := by
  filter_upwards [routedCandidates_finite p] with ω hω
  intro u J z i
  apply summable_of_hasFiniteSupport
  apply (hω u z i).subset
  intro e he
  exact exists_shift_of_mean_ne_zero _ (right_ne_zero_of_mul (Function.mem_support.mp he))

/-- Whatever the candidate current, its projection is zero on every bond
absent from the original simple spatial trace. -/
theorem displacedCurrent_zero_of_missing (ω : SpatialSample 5) (u : Draw ω)
    (J : Candidate (observed ω u) → ℝ) {z : Site 5} {i : Fin 5}
    (hm : ¬ presentBond 0 ω z (z+unit i)) : displacedCurrent (observed ω u) J z i = 0 := by
  have hz (e : Candidate (observed ω u)) : meanRoutedCrossing (observed ω u) (project e) z i = 0 := by
    by_contra he
    obtain ⟨Z,hZ,huse⟩ := exists_shift_of_mean_ne_zero _ he
    exact hm (routedCrossing_present ω u hZ (projected_present ω u ⟨e,rfl⟩) huse)
  simp [displacedCurrent, hz]

end BRW.Simplified
