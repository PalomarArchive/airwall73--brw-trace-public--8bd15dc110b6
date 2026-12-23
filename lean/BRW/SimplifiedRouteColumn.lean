module

public import BRW.SimplifiedRouteLaw
import all BRW.FiveDimensionalEstimates
import all BRW.ProofShellEstimate

@[expose] public section

/-! The conductance-weighted column and the Cauchy--Schwarz inequality for
the candidate projection in §5.3. Column estimates hold for all finite partial
sums of the actual sampled network on a single full-measure event. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five
open private pairmass_group from BRW.FiveDimensionalEstimates
open BRW.Five (localTimeReal)
open private sum_terminals_sq_le terminals_sq_le projected_present bondEnds_dist_le_one
  from BRW.ProofShellEstimate

/-- The conductance-weighted sum of the transition probabilities into a single
output is controlled by the local square occupation in Q(5s(z),z). -/
theorem routeUse_column_of_draw (ω : SpatialSample 5) (hf : FiniteFibers ω)
    (hω : ∀ w, particleLocalTime 0 ω w < ⊤) (u : Draw ω) (hname : Function.Injective u.1)
    (hmatch : ∀ b, Shearer.IsMatching (u.2 b)) (z : Site 5) (i : Fin 5) (F : Finset (Candidate (observed ω u))) :
      let D := observed ω u
      let s := shiftScale D z
      (∑ e ∈ F, conductance D e * (routeUse D (project e) z i).toReal) ≤
        320 * (5^5 * (32/s)^5) * ∑ w ∈ latticeCube z (5*s), ((particleLocalTime 0 ω w).toReal)^2 := by
  let D := observed ω u
  have hmass : PairMass D := observeDraw_pairMass _ (root_mem_ordinaryTree _) hf u.1 hname u.2 hmatch
  let s := shiftScale D z
  let c : ℝ := 5^5*(32/s)^5
  let T (b : Bond) := (routeUse D b z i).toReal
  let Q := latticeCube z (5*s)
  let B := (F.image project).filter (fun b ↦ routeUse D b z i ≠ 0)
  have hsp : 0 < s := by dsimp [s,shiftScale]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hT b : 0 ≤ T b := ENNReal.toReal_nonneg
  have hadj b (hb : b ∈ F.image project) : (lattice 5).Adj (bondEnds b).1 (bondEnds b).2 := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hb
    exact (projected_present ω u ⟨e,rfl⟩).1
  have hends b (hb : b ∈ B) : (bondEnds b).1 ∈ Q ∧ (bondEnds b).2 ∈ Q := by
    obtain ⟨Z,hZ,h⟩ := exists_shift_of_use D b z i (mem_filter.mp hb).2
    have hdist := (routed_scales D hZ (bondEnds_dist_le_one (hadj b (mem_filter.mp hb).1)) h).2
    exact ⟨(mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by linarith [hdist.1]),
      (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr hdist.2⟩
  have hpoint b (hb : b ∈ B) : T b ≤ c := (ENNReal.toReal_le_of_le_ofReal hc
    (routeUse_le_scale D b z i (bondEnds_dist_le_one (hadj b (mem_filter.mp hb).1))))
  have hsum := sum_terminals_sq_le D (localTimeReal ω) B Q hends
    (fun b hb ↦ hadj b (mem_filter.mp hb).1) (terminals_sq_le ω u hf hω hname)
  calc
    _ ≤ ∑ b ∈ F.image project, 2 * terminals D b ^ 2 * T b := pairmass_group D hmass F T hT
    _ = ∑ b ∈ B, 2 * terminals D b ^ 2 * T b := by
      apply (sum_subset (filter_subset _ _) _).symm
      intro b hb he
      have hz : routeUse D b z i = 0 := not_ne_iff.mp fun h ↦ he (mem_filter.mpr ⟨hb,h⟩)
      simp [T,hz]
    _ ≤ ∑ b ∈ B, (2*c) * terminals D b ^ 2 := sum_le_sum fun b hb ↦ by
      nlinarith [mul_le_mul_of_nonneg_left (hpoint b hb) (sq_nonneg (terminals D b))]
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (2*c) * (160 * ∑ w ∈ Q, (localTimeReal ω w)^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by change _ = 320*c*∑ w ∈ Q, (localTimeReal ω w)^2; ring

/-- The column estimate holds for all partial sums on one event of full
probability for the original Kesten draw of the names and matching. -/
theorem routeUse_column (p : CriticalOffspring) : ∀ᵐ ω ∂spatialLaw p 5, ∀ hf : FiniteFibers ω,
    ∀ᵐ u ∂drawLaw ω hf, ∀ (z : Site 5) (i : Fin 5) (F : Finset (Candidate (observed ω u))),
      let D := observed ω u
      let s := shiftScale D z
      (∑ e ∈ F, conductance D e * (routeUse D (project e) z i).toReal) ≤
        320 * (5^5 * (32/s)^5) * ∑ w ∈ latticeCube z (5*s), ((particleLocalTime 0 ω w).toReal)^2 := by
  filter_upwards [(meanOccupation p 5 (by decide)).2.2 (0 : Site 5)] with ω hω hf
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf] with u hu
  exact routeUse_column_of_draw ω hf hω u hu.1 (fun b ↦ (hu.2 b).1)

/-- Cauchy--Schwarz with the unsigned shared-vector uses as weights,
on any finite set of candidate inputs. -/
theorem routedCurrent_cauchy (D : Observations 5) (hg : CandidateGeometry D) (J : Candidate D → ℝ)
    (z : Site 5) (i : Fin 5) (F : Finset (Candidate D)) :
    (∑ e ∈ F, J e * meanRoutedCrossing D (project e) z i)^2 ≤
      (∑ e ∈ F, conductance D e * (routeUse D (project e) z i).toReal) *
        ∑ e ∈ F, (routeUse D (project e) z i).toReal * (J e)^2 / conductance D e := by
  let T (e : Candidate D) := (routeUse D (project e) z i).toReal
  have hT e : 0 ≤ T e := ENNReal.toReal_nonneg
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul F
    (fun e _ ↦ mul_nonneg (hg e).1.le (hT e))
    (fun e _ ↦ div_nonneg (mul_nonneg (hT e) (sq_nonneg _)) (hg e).1.le)
  intro e _
  have h := ENNReal.toReal_mono (measure_ne_top shiftLaw _) (meanRoutedCrossing_le_use D (project e) z i)
  have hab : |meanRoutedCrossing D (project e) z i| ≤ T e := by simpa [Real.enorm_eq_ofReal_abs,T,routeUse] using h
  have hs := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs] at hs
  calc
    _ = J e ^ 2 * meanRoutedCrossing D (project e) z i ^ 2 := mul_pow _ _ _
    _ ≤ J e ^ 2 * (T e)^2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by change _ = (conductance D e*T e)*(T e*(J e)^2/conductance D e); field_simp [(hg e).1.ne']

end BRW.Simplified
