module

public import BRW.MergedRouteGeometry
public import BRW.SimplifiedSmallDisplacement
import all BRW.SimplifiedDisplacement

@[expose] public section

/-! Dec23 §§6.1, 6.2 and 6.4. Deterministic input boxes and the
strict cutoff hold even for a positive probability of use, whether
or not opposite signs cancel in the mean. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Merged.Route
open Cut Five Simplified
open private height_le_cap from BRW.SimplifiedDisplacement
theorem discrete (x y : Site 5) : (⌊dist x y⌋₊ : ℝ) = dist x y := by
  refine le_antisymm (Nat.floor_le dist_nonneg) ?_
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have h := Nat.floor_mono (dist_le_pi_dist x y i)
  rw [Int.dist_eq',Int.abs_eq_natAbs,Int.cast_natCast,Nat.floor_natCast] at h
  rw [Int.dist_eq',Int.abs_eq_natAbs,Int.cast_natCast]
  exact_mod_cast h

variable [shiftPower : ShiftExponent]

theorem radial_cap (D : Observations 5) (x : Site 5) : (shiftHeight D x : ℝ) ≤ dist x 0 := by
  rcases le_or_gt 1 (dist x 0) with h|h
  · exact (Nat.cast_le.mpr (height_le_cap D x)).trans
      ((Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le h shiftPower.lt_one.le))
  have hz : ⌊dist x 0⌋₊ = 0 := Nat.floor_eq_zero.mpr h
  have he : x = 0 := dist_eq_zero.mp ((discrete x 0).symm.trans (by rw [hz,Nat.cast_zero]))
  have hb := height_le_cap D x
  simp [heightCap,he,Real.zero_rpow shiftPower.pos.ne'] at hb
  simp [he,hb]

theorem scale_box (D : Observations 5) {b : Bond} {z : Site 5} {i : Fin 5}
    (ha : dist (bondEnds b).1 (bondEnds b).2 ≤ 1) (hp : routeUse D b z i ≠ 0) :
    let x := (bondEnds b).1
    let y := (bondEnds b).2
    dist x z ≤ 1 + ((shiftHeight D x : ℝ)+1)/4 ∧
    shiftScale D x ≤ 3*shiftScale D z ∧ shiftScale D z ≤ 3*shiftScale D x ∧
    ∀ w ∈ ({x,y} : Finset _), w ∈ latticeCube z (5*shiftScale D z) ∧
      w ∈ latticeCube z (5*(1+dist z 0)) := by
  obtain ⟨Z,hZ,h⟩ := exists_shift_of_use D _ _ _ hp
  obtain ⟨h₁,h₂⟩ := height_comparable D hZ ha h
  obtain ⟨_,hx,hy⟩ := routed_scales D hZ ha h
  refine ⟨routedCrossing_near D hZ ha h,h₁,h₂,?_⟩
  intro w hw
  have hs : 0 ≤ shiftScale D z := by unfold shiftScale; positivity
  have hd : dist z w ≤ 5*shiftScale D z := by
    rcases mem_insert.mp hw with rfl|hh
    · linarith
    · rwa [mem_singleton.mp hh]
  exact ⟨(mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr hd,
    (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
      (hd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (radial_cap D z)) (by norm_num)))⟩

theorem beyond_third (D : Observations 5) {b : Bond} {z : Site 5} {i : Fin 5}
    (ha : dist (bondEnds b).1 (bondEnds b).2 ≤ 1) (hp : routeUse D b z i ≠ 0)
    {R : ℝ} (hR : 4 ≤ R) (hz : R ≤ dist z 0) : R/3 < maxRadius b := by
  let x := (bondEnds b).1
  have hd := (scale_box D ha hp).1
  apply lt_of_lt_of_le _ (le_max_left _ _)
  change R/3 < dist x 0
  change dist x z ≤ 1+((shiftHeight D x : ℝ)+1)/4 at hd
  linarith [dist_triangle z x (0 : Site 5),dist_comm x z,radial_cap D x]

theorem nearest (ω : SpatialSample 5) (u : Draw ω) {R : ℝ} (hR : 1 ≤ R)
    {z : Site 5} (hz : z ∈ smallShiftSites (observed ω u) R) :
    let D := observed ω u
    shiftHeight D z < heightCap z ∧
    ∃ x y, (lattice 5).Adj x y ∧ ¬ presentBond 0 ω x y ∧
      dist z x = shiftHeight D z ∧ ∀ w ∈ missingEndpoints D, dist z x ≤ dist z w := by
  let D := observed ω u
  obtain ⟨hsite,hsm⟩ := mem_filter.mp hz
  have hc : shiftHeight D z < heightCap z := by
    have hnat : shiftHeight D z + 1 < ⌈R^(shiftPower.value)⌉₊ := by
      change 1+(shiftHeight D z : ℝ) < (⌈R^(shiftPower.value)⌉₊ : ℝ) at hsm
      rw [add_comm] at hsm
      exact_mod_cast hsm
    exact Nat.le_floor ((Nat.lt_ceil.mp hnat).le.trans
      (Real.rpow_le_rpow (by linarith) (mem_filter.mp hsite).2.1 shiftPower.pos.le))
  refine ⟨hc,?_⟩
  have hm := Nat.sInf_mem (Set.insert_nonempty (heightCap z)
    ((fun x : Site 5 ↦ ⌊dist z x⌋₊) '' missingEndpoints D))
  change shiftHeight D z ∈ _ at hm
  rcases hm with h|⟨x,hx,he⟩
  · exact (hc.ne h).elim
  obtain ⟨y,ha,hn⟩ := (missingEndpoints_observed ω u x).mp hx
  have hd : dist z x = shiftHeight D z := by
    rw [← discrete z x,show ⌊dist z x⌋₊ = shiftHeight D z from he]
  refine ⟨x,y,ha,hn,hd,fun w hw ↦ ?_⟩
  have hb : shiftHeight D z ≤ ⌊dist z w⌋₊ :=
    Nat.sInf_le (Set.mem_insert_of_mem _ ⟨w,hw,rfl⟩)
  rw [hd,← discrete z w]
  exact_mod_cast hb

end BRW.Merged.Route
