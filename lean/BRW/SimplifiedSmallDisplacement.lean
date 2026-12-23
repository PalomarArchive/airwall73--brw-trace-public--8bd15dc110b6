module

public import BRW.SimplifiedLargeDisplacement
public import BRW.SimplifiedStarEstimates
import all BRW.SimplifiedDisplacement
import all BRW.ProofShellEstimate
import all BRW.ObservedGeometryFive

@[expose] public section

/-! The row and column argument for small displacements in §5.3.
The occupation condition in the good-event estimate is on the original tree. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Cut Five
open private height_le_cap from BRW.SimplifiedDisplacement
open private projected_present from BRW.ProofShellEstimate
open private dist_le_one_of_lattice_adj from BRW.ObservedGeometryFive

/-- Every input with a nonzero signed contribution to a distant shell lies
outside the paper's strict maximum-endpoint cutoff. -/
theorem mean_input_outside (D : Observations 5) {b : Bond} {z : Site 5} {i : Fin 5}
    (ha : dist (bondEnds b).1 (bondEnds b).2 ≤ 1) {R : ℝ} (hR : 4 ≤ R) (hz : R ≤ dist z 0)
    (hc : meanRoutedCrossing D b z i ≠ 0) : R/3 < maxRadius b := by
  obtain ⟨Z,hZ,h⟩ := exists_shift_of_mean_ne_zero D hc
  let x := (bondEnds b).1
  have hd := routedCrossing_near D hZ ha h
  have hcap : (shiftHeight D x : ℝ) ≤ dist x 0 ^ (shiftPower.value) :=
    (Nat.cast_le.mpr (height_le_cap D x)).trans (Nat.floor_le (by positivity))
  have hx : (shiftHeight D x : ℝ) ≤ 1 + dist x 0 := by
    rcases le_total 1 (dist x 0) with hl | hl
    · linarith [Real.rpow_le_self_of_one_le hl shiftPower.lt_one.le]
    · linarith [Real.rpow_le_one dist_nonneg hl shiftPower.pos.le,dist_nonneg (x := x) (y := 0)]
  apply lt_of_lt_of_le _ (le_max_left _ _)
  change R/3 < dist x 0
  change dist x z ≤ 1+((shiftHeight D x : ℝ)+1)/4 at hd
  have ht := dist_triangle z x (0 : Site 5)
  rw [dist_comm z x] at ht
  linarith

/-- Summing the use probabilities over any finite output region costs at most
six for one input, with the real-valued weights used in Cauchy--Schwarz. -/
theorem routeUse_finite_row (D : Observations 5) (b : Bond)
    (hb : (lattice 5).Adj (bondEnds b).1 (bondEnds b).2) (S : Finset (Site 5)) :
    (∑ i : Fin 5, ∑ z ∈ S, (routeUse D b z i).toReal) ≤ 6 := by
  have h : (∑ i : Fin 5, ∑ z ∈ S, routeUse D b z i) ≤ 6 :=
    (sum_le_sum (fun i _ ↦ ENNReal.sum_le_tsum S)).trans (routeUse_row D b hb)
  have hf i z : routeUse D b z i ≠ ⊤ := measure_ne_top shiftLaw _
  have hr := ENNReal.toReal_mono (by norm_num : (6:ℝ≥0∞) ≠ ⊤) h
  simpa only [ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.mpr fun z _ ↦ hf i z),
    ENNReal.toReal_sum (fun z _ ↦ hf _ z),ENNReal.toReal_ofNat] using hr

/-- On any finite region with bounded conductance columns, the sum of squared
displaced currents costs at most six times the column bound times the exterior
energy. The finite input set is built from whole physical-bond fibres. -/
theorem displaced_energy_of_columns (D : Observations 5) (J : Candidate D → ℝ)
    (hg : CandidateGeometry D) (ha : ∀ e : Candidate D, (lattice 5).Adj (bondEnds (project e)).1 (bondEnds (project e)).2)
    (fib : Bond → Finset (Candidate D)) (hF : ∀ b e, e ∈ fib b ↔ project e = b)
    {R B : ℝ} (hR : 4 ≤ R) (hB : 0 ≤ B) (S : Finset (Site 5)) (hs : ∀ z ∈ S, R ≤ dist z 0)
    (hc : ∀ z ∈ S, ∀ i (F : Finset (Candidate D)),
      (∑ e ∈ F, conductance D e * (routeUse D (project e) z i).toReal) ≤ B) :
    energyAt S (displacedCurrent D J) ≤ ENNReal.ofReal (6*B) * maxOutsideEnergy D J (R/3) := by
  let F := ((S.biUnion routeInputs).biUnion fib).filter (fun e ↦ R/3 < maxRadius (project e))
  let E (e : Candidate D) := J e ^ 2 / conductance D e
  let T (e : Candidate D) (z : Site 5) (i : Fin 5) := (routeUse D (project e) z i).toReal
  have hE e : 0 ≤ E e := div_nonneg (sq_nonneg _) (hg e).1.le
  have hcross z (hz : z ∈ S) i : displacedCurrent D J z i =
      ∑ e ∈ F, J e * meanRoutedCrossing D (project e) z i := by
    apply tsum_eq_sum; intro e he
    apply mul_eq_zero_of_right
    apply not_ne_iff.mp; intro h
    exact he (mem_filter.mpr ⟨mem_biUnion.mpr ⟨project e,mem_biUnion.mpr
      ⟨z,hz,mean_mem_routeInputs D (hg e).2 h⟩,(hF _ _).mpr rfl⟩,mean_input_outside D (hg e).2 hR (hs z hz) h⟩)
  have hcauchy z (hz : z ∈ S) i : (displacedCurrent D J z i)^2 ≤ B * ∑ e ∈ F, E e * T e z i := by
    rw [hcross z hz i]
    apply (routedCurrent_cauchy D hg J z i F).trans
    simp_rw [show ∀ e : Candidate D, (routeUse D (project e) z i).toReal * J e ^ 2 / conductance D e =
      E e * T e z i from fun e ↦ by dsimp [E,T]; ring]
    exact mul_le_mul_of_nonneg_right (hc z hz i F) (sum_nonneg fun e _ ↦ mul_nonneg (hE e) ENNReal.toReal_nonneg)
  have hrow : (∑ i : Fin 5, ∑ z ∈ S, ∑ e ∈ F, E e * T e z i) ≤ 6 * ∑ e ∈ F, E e := by
    calc
      _ = ∑ e ∈ F, E e * ∑ i : Fin 5, ∑ z ∈ S, T e z i := by
        simp_rw [mul_sum]
        calc
          _ = ∑ i : Fin 5, ∑ e ∈ F, ∑ z ∈ S, E e * T e z i := sum_congr rfl fun i _ ↦ sum_comm
          _ = _ := sum_comm
      _ ≤ ∑ e ∈ F, E e * 6 := sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (routeUse_finite_row D _ (ha e) S) (hE e)
      _ = _ := by rw [← sum_mul,mul_comm]
  have hext : (∑ e ∈ F, ENNReal.ofReal (E e)) ≤ maxOutsideEnergy D J (R/3) := by
    calc
      _ = ∑ e ∈ F, if R/3 < maxRadius (project e) then ENNReal.ofReal (E e) else 0 :=
        sum_congr rfl fun e he ↦ (ite_eq_left (mem_filter.mp he).2).symm
      _ ≤ _ := ENNReal.sum_le_tsum _
  have hreal : (∑ i : Fin 5, ∑ z ∈ S, (displacedCurrent D J z i)^2) ≤ (6*B) * ∑ e ∈ F, E e := by
    apply (sum_le_sum (fun i _ ↦ sum_le_sum fun z hz ↦ hcauchy z hz i)).trans
    calc
      _ = B * ∑ i : Fin 5, ∑ z ∈ S, ∑ e ∈ F, E e * T e z i := by simp_rw [mul_sum]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hrow hB]
  unfold energyAt
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun z (_ : z ∈ S) ↦ sq_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun i (_ : i ∈ univ) ↦ sum_nonneg fun z (_ : z ∈ S) ↦ sq_nonneg _)]
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hE e)]
  exact mul_le_mul_right hext _

/-- Shell sites in the small-displacement part of the split. -/
def smallShiftSites (D : Observations 5) (R : ℝ) : Finset (Site 5) :=
  (shellSites R).filter (fun z ↦ shiftScale D z < shellShiftScale R)

/-- At every small site there is an actual missing lattice bond with both
endpoints in the column cube. This includes the rounding in the height cap. -/
theorem smallSite_missing (ω : SpatialSample 5) (u : Draw ω) {R : ℝ} (hR : 1 ≤ R)
    {z : Site 5} (hz : z ∈ smallShiftSites (observed ω u) R) :
    let s := shiftScale (observed ω u) z
    ∃ x ∈ latticeCube z (5*s), ∃ y ∈ latticeCube z (5*s), (lattice 5).Adj x y ∧ ¬ presentBond 0 ω x y := by
  let D := observed ω u
  let s := shiftScale D z
  have hs : 1 ≤ s := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨hsite,hsm⟩ := mem_filter.mp hz
  have hdist := (mem_filter.mp hsite).2.1
  have hc : shiftHeight D z < heightCap z := by
    have hnat : shiftHeight D z + 1 < ⌈R^(shiftPower.value)⌉₊ := by
      change 1+(shiftHeight D z : ℝ) < (⌈R^(shiftPower.value)⌉₊ : ℝ) at hsm
      rw [add_comm] at hsm; exact_mod_cast hsm
    exact Nat.le_floor ((Nat.lt_ceil.mp hnat).le.trans
      (Real.rpow_le_rpow (by linarith) hdist shiftPower.pos.le))
  have hmem := Nat.sInf_mem (Set.insert_nonempty (heightCap z) ((fun x : Site 5 ↦ ⌊dist z x⌋₊) '' missingEndpoints D))
  change shiftHeight D z ∈ _ at hmem
  rcases hmem with h | ⟨x,hx,hval⟩
  · exact (hc.ne h).elim
  obtain ⟨y,hxy,hm⟩ := (missingEndpoints_observed ω u x).mp hx
  have hzx : dist z x < s := by
    have := Nat.lt_floor_add_one (dist z x)
    change ⌊dist z x⌋₊ = shiftHeight D z at hval
    rw [hval] at this
    change dist z x < 1+(shiftHeight D z : ℝ)
    linarith
  have hadj := dist_le_one_of_lattice_adj hxy
  exact ⟨x,(mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by linarith),y,
    (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by linarith [dist_triangle z x y]),hxy,hm⟩

/-- Off the large-occupation event the small part of the actual conditional
flow costs O(m log² R) times the strict exterior candidate energy. The
occupation threshold is expressed with a separate coefficient H. -/
theorem smallShell_good_energy (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∀ᵐ t ∂shiftExperiment p, ∀ (R H : ℝ), 4 ≤ R → 0 ≤ H →
      (∀ z ∈ smallShiftSites (shiftObservation t) R, let s := shiftScale (shiftObservation t) z
        (∑ w ∈ latticeCube z (5*s), ((particleLocalTime 0 t.1.1 w).toReal)^2) ≤ H*s^6) →
      energyAt (smallShiftSites (shiftObservation t) R) (conditionalSpineFlow p t) ≤
        ENNReal.ofReal (6*320*(5^5*32^5)*H*shellShiftScale R) *
          maxOutsideEnergy (shiftObservation t) (current K (shiftObservation t)) (R/3) := by
  filter_upwards [conditionalSpineFlow_eq_displacedCurrent p hK hn,projected_bond_current p hK hn,
    shiftExperiment_column p,shiftObservation_good_draw p,(shiftExperiment_tree p).quasiMeasurePreserving.ae
    (finite_bondTerminals_ae p (by decide : 4 < 5) (0 : Site 5))] with t he hf hcol hu hfinite
  intro R H hr hH hocc
  let D := shiftObservation t
  let m := shellShiftScale R
  have hm : 1 ≤ m := (shellShiftScale_bounds (by linarith : 1 ≤ R)).1
  have hg : CandidateGeometry D := by
    obtain ⟨u,_,_,hd⟩ := hu
    dsimp only [D]; rw [hd]; exact observeDraw_candidateGeometry (root_mem_ordinaryTree _) hfinite u.1 u.2
  have ha : ∀ e : Candidate D, (lattice 5).Adj (bondEnds (project e)).1 (bondEnds (project e)).2 := by
    obtain ⟨u,_,_,hd⟩ := hu
    dsimp only [D]; rw [hd]; exact fun e ↦ (projected_present _ u ⟨e,rfl⟩).1
  choose fib hF _ using hf
  have hflow : conditionalSpineFlow p t = displacedCurrent D (current K D) := funext fun z ↦ funext (he z)
  rw [hflow]
  let B : ℝ := 320*(5^5*32^5)*H*m
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [show 6*320*(5^5*32^5)*H*shellShiftScale R = 6*B by dsimp [B,m]; ring]
  apply displaced_energy_of_columns D _ hg ha fib hF hr hB _ (fun z hz ↦ (mem_filter.mp (mem_filter.mp hz).1).2.1)
  intro z hz i F
  let s := shiftScale D z
  have hs : 0 < s := by dsimp [s,shiftScale]; positivity
  have hsm : s < m := (mem_filter.mp hz).2
  apply (hcol z i F).trans
  calc
    _ ≤ 320*(5^5*(32/s)^5)*(H*s^6) := mul_le_mul_of_nonneg_left (hocc z hz) (by positivity)
    _ = 320*(5^5*32^5)*H*s := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsm.le (by positivity)

end BRW.Simplified
